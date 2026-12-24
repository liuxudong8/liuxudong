# -*- coding: utf-8 -*-
"""M6d-39c 两顶点振幅：系数缓存 + 按 k5 切片（子进程并行，不用 pickle 传函数）
===============================================================================
子命令
    prep    j                     算系数 C 与 k 范围 K，缓存到 output\\_c\\C_j{j}.pkl
    partial j kstep kphase outfile 只算 K[4][kphase::kstep]，落 (j,k5,w,wh)
    launch  jmin jmax nsplit      逐 j：prep（父进程内一次）→ 并行 partial → 合并
合并（与 M6d-22 同一式）
    v(k5)=c5(k5) w(k5),  A1=sum v,  A2=sum v^2,  nn=sum|v|^2
    vh(k5)=c5(k5) wh(k5)（wh 已乘 prod_{a<=4}(2k_a+1)）
合并前若有缺 k5，由父进程就地补齐（不依赖子进程存活）。
结果追加 output\\M6d-39_two_vertex.jsonl，已存在的 j 跳过。
"""
import json, os, sys, time, pickle, itertools, subprocess, importlib.util

HERE = r"H:\lean\work\bh_entropy_benchmark"
OUT = os.path.join(HERE, "output")
JSONL = os.path.join(OUT, "M6d-39_two_vertex.jsonl")
PART = os.path.join(OUT, "_partial")
CACHE = os.path.join(OUT, "_c")
SELF = os.path.abspath(__file__)


def load(name, rel):
    s = importlib.util.spec_from_file_location(name, os.path.join(HERE, rel))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def cpath(j):
    return os.path.join(CACHE, "C_j%s.pkl" % ("%g" % j).replace(".", "p"))


def prep(j, force=False):
    p = cpath(j)
    if os.path.exists(p) and not force:
        with open(p, "rb") as f:
            return pickle.load(f)
    t0 = time.time()
    m22 = load("m22", os.path.join("c_ext", "M6d-22_two_vertex.py"))
    C, K = m22.build(j)
    os.makedirs(CACHE, exist_ok=True)
    with open(p, "wb") as f:
        pickle.dump((C, K), f, protocol=4)
    print("[prep] j=%g  %d blocks  nk5=%d  %.1fs" % (j, len(C), len(K[4]), time.time() - t0), flush=True)
    with open(p, "rb") as f:
        return pickle.load(f)


_ENG = [None, None]


def eng(j):
    """15j 引擎与边字典，每个进程只初始化一次。"""
    if _ENG[0] is None:
        we = load("we", "wigxjpf_engine.py")
        _ENG[0] = we
        _ENG[1] = {k: float(j) for k in we.EDGES}
    return _ENG[0], _ENG[1]


def one(C, K, j, k5):
    we, e = eng(j)
    f15 = we.fast_15j_raw
    c0, c1, c2, c3, c4 = C[0], C[1], C[2], C[3], C[4]
    s1 = 0.0 + 0.0j
    s2 = 0.0 + 0.0j
    for k1, k2, k3, k4 in itertools.product(K[0], K[1], K[2], K[3]):
        r = f15(e, {1: k1, 2: k2, 3: k3, 4: k4, 5: k5})
        if r == 0.0:
            continue
        p = c0[k1] * c1[k2] * c2[k3] * c3[k4] * r
        s1 += p
        s2 += p * (2 * k1 + 1) * (2 * k2 + 1) * (2 * k3 + 1) * (2 * k4 + 1) * (2 * k5 + 1)
    return s1, s2


def wsum(C, K, j, k5s):
    out = {}
    for k5 in k5s:
        out[k5] = one(C, K, j, k5)
        print("  k5=%g done" % k5, flush=True)
    return out


def cmd_partial(j, kstep, kphase, outp):
    C, K = prep(j)
    ks = list(K[4])[kphase::kstep]
    with open(outp, "w", encoding="utf-8") as f:
        for k5 in ks:
            s1, s2 = one(C, K, j, k5)
            f.write(json.dumps(dict(j=j, k5=k5, w=[s1.real, s1.imag], wh=[s2.real, s2.imag])) + "\n")
            f.flush()


def cmd_launch(jmin, jmax, nsplit):
    os.makedirs(PART, exist_ok=True)
    done = set()
    if os.path.exists(JSONL):
        for line in open(JSONL, encoding="utf-8"):
            line = line.strip()
            if line:
                done.add(float(json.loads(line)["j"]))
    for j in range(jmin, jmax + 1):
        if float(j) in done:
            print("[skip] j=%g" % j, flush=True)
            continue
        t0 = time.time()
        C, K = prep(j)
        nk5 = len(K[4])
        ns = max(1, min(nsplit, nk5))
        files, procs = [], []
        for i in range(ns):
            outp = os.path.join(PART, "j%g_%d.jsonl" % (j, i))
            files.append(outp)
            procs.append(subprocess.Popen([sys.executable, SELF, "partial",
                                           "%g" % j, str(ns), str(i), outp]))
        codes = [p.wait() for p in procs]
        if any(c != 0 for c in codes):
            print("j=%g 有子进程非零退出 %s" % (j, codes), flush=True)
        w, wh = {}, {}
        for fp in files:
            if not os.path.exists(fp):
                continue
            for line in open(fp, encoding="utf-8"):
                line = line.strip()
                if not line:
                    continue
                r = json.loads(line)
                w[r["k5"]] = complex(*r["w"])
                wh[r["k5"]] = complex(*r["wh"])
        miss = [k for k in K[4] if k not in w]
        if miss:
            print("j=%g 缺 %d 个 k5，父进程补齐: %s" % (j, len(miss), miss), flush=True)
            for k5, (s1, s2) in wsum(C, K, j, miss).items():
                w[k5] = s1
                wh[k5] = s2
        assert not [k for k in K[4] if k not in w], "j=%g 仍缺" % j
        v = {k: C[4][k] * w[k] for k in w}
        vh = {k: C[4][k] * wh[k] for k in w}
        A1 = sum(v.values()); A2 = sum(x * x for x in v.values()); nn = sum(abs(x) ** 2 for x in v.values())
        A1h = sum(vh.values()); A2h = sum(x * x for x in vh.values()); nnh = sum(abs(x) ** 2 for x in vh.values())
        rec = dict(j=j, A1=[A1.real, A1.imag], A2=[A2.real, A2.imag], nn=nn,
                   A1h=[A1h.real, A1h.imag], A2h=[A2h.real, A2h.imag], nnh=nnh,
                   k2=[(A2 / A1 ** 2).real, (A2 / A1 ** 2).imag], k2n=nn / abs(A1) ** 2,
                   k2h=[(A2h / A1h ** 2).real, (A2h / A1h ** 2).imag], k2nh=nnh / abs(A1h) ** 2,
                   share=max(abs(x) ** 2 for x in v.values()) / nn,
                   nk5=len(v), nproc=ns, sec=round(time.time() - t0, 1))
        with open(JSONL, "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        for fp in files:
            try:
                os.remove(fp)
            except OSError:
                pass
        print("j=%2g  |A1|=%.6e  k2=%+.6f%+.3fi  k2n=%.6f  k2h=%+.6f%+.3fi  k2nh=%.6f  nk5=%d  %.1fs"
              % (j, abs(A1), rec["k2"][0], rec["k2"][1], rec["k2n"],
                 rec["k2h"][0], rec["k2h"][1], rec["k2nh"], rec["nk5"], rec["sec"]), flush=True)


if __name__ == "__main__":
    a = sys.argv[1]
    if a == "partial":
        cmd_partial(float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
    elif a == "prep":
        for jj in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            prep(float(jj))
    else:
        cmd_launch(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
