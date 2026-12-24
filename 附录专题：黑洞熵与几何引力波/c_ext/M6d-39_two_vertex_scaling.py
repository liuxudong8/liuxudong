# -*- coding: utf-8 -*-
"""M6d-39 两顶点振幅的 j 标度：前因子层有没有一个纯数常数
================================================================================
对象（沿用 M6d-22 的 A 约定，不另立约定）：
    v(k5)   = c5(k5) * sum_{k1..k4} c1 c2 c3 c4 * 15j(j;k)      —— 顶点振幅作为内面态的函数
    A1      = sum_k5 v(k5)                                       —— 单顶点振幅
    A2      = sum_k5 v(k5)^2                                     —— 两顶点（对称粘合）
    A1^, A2^, v^                                                 —— 归一化 intertwiner 基（乘 prod(2k_a+1)）

本脚本要回答的问题（E-08（四）补记（丁）(c) 分支的第一笔）：
    比值 kappa2 = A2/A1^2 、kappa2n = nn/|A1|^2 是否在 j 增大时趋于一个
    **纯数常数**？若趋于，它就是两顶点前因子的第一个读数；若不趋于，
    给出它的 j 标度指数（也是纯数）。

输出
    output\\M6d-39_two_vertex.jsonl   每算完一个 j 就落一行（可中断、可续跑）
    output\\M6d-39_two_vertex.npz     汇总
用法
    python M6d-39_two_vertex_scaling.py [jmin] [jmax]
    jmin > 1 时只算新点；分析阶段总是读 jsonl 的全部点。
"""
import json, os, sys, time, importlib.util
import numpy as np

HERE = r"H:\lean\work\bh_entropy_benchmark"
OUT = os.path.join(HERE, "output")
JSONL = os.path.join(OUT, "M6d-39_two_vertex.jsonl")
NPZ = os.path.join(OUT, "M6d-39_two_vertex.npz")


def load(name, rel):
    s = importlib.util.spec_from_file_location(name, os.path.join(HERE, rel))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def run(jmin, jmax):
    m22 = load("m22", os.path.join("c_ext", "M6d-22_two_vertex.py"))
    done = set()
    if os.path.exists(JSONL):
        for line in open(JSONL, encoding="utf-8"):
            line = line.strip()
            if line:
                done.add(int(json.loads(line)["j"]))
    f = open(JSONL, "a", encoding="utf-8")
    for j in range(jmin, jmax + 1):
        if j in done:
            print(f"[skip] j={j} 已有", flush=True)
            continue
        t0 = time.time()
        r = m22.two_vertex(j, verbose=False)
        A1, A2, nn = r["A1"], r["A2"], r["nn"]
        A1h, A2h, nnh = r["A1h"], r["A2h"], r["nnh"]
        share = max(abs(x) ** 2 for x in r["v"].values()) / nn
        rec = dict(j=j,
                   A1=[A1.real, A1.imag], A2=[A2.real, A2.imag], nn=nn,
                   A1h=[A1h.real, A1h.imag], A2h=[A2h.real, A2h.imag], nnh=nnh,
                   k2=[(A2 / A1 ** 2).real, (A2 / A1 ** 2).imag],
                   k2n=nn / abs(A1) ** 2,
                   k2h=[(A2h / A1h ** 2).real, (A2h / A1h ** 2).imag],
                   k2nh=nnh / abs(A1h) ** 2,
                   share=share, nk5=len(r["v"]), sec=round(time.time() - t0, 2))
        f.write(json.dumps(rec) + "\n")
        f.flush()
        print(f"j={j:2d}  |A1|={abs(A1):.6e}  |A2|={abs(A2):.6e}  "
              f"k2={rec['k2'][0]:+.6f}{rec['k2'][1]:+.3f}i  k2n={rec['k2n']:.6f}  "
              f"k2h={rec['k2h'][0]:+.6f}{rec['k2h'][1]:+.3f}i  k2nh={rec['k2nh']:.6f}  "
              f"nk5={rec['nk5']:3d}  {rec['sec']:.1f}s", flush=True)
    f.close()


def load_rows():
    rows = {}
    for line in open(JSONL, encoding="utf-8"):
        line = line.strip()
        if line:
            r = json.loads(line)
            rows[int(r["j"])] = r
    return [rows[k] for k in sorted(rows)]


def fit(x, y):
    """log-log 斜率 + 局部指数"""
    x = np.asarray(x, float)
    y = np.asarray(y, float)
    keep = y > 0
    s = np.polyfit(np.log(x[keep]), np.log(y[keep]), 1)[0]
    loc = []
    for i in range(1, len(x)):
        if y[i] > 0 and y[i - 1] > 0:
            loc.append(np.log(y[i] / y[i - 1]) / np.log(x[i] / x[i - 1]))
        else:
            loc.append(np.nan)
    return s, np.asarray(loc)


def analyze():
    rows = load_rows()
    if not rows:
        print("no data")
        return
    j = np.array([r["j"] for r in rows], float)
    a1 = np.array([abs(complex(*r["A1"])) for r in rows])
    a2 = np.array([abs(complex(*r["A2"])) for r in rows])
    a1h = np.array([abs(complex(*r["A1h"])) for r in rows])
    a2h = np.array([abs(complex(*r["A2h"])) for r in rows])
    k2n = np.array([r["k2n"] for r in rows])
    k2nh = np.array([r["k2nh"] for r in rows])
    k2 = np.array([abs(complex(*r["k2"])) for r in rows])
    k2h = np.array([abs(complex(*r["k2h"])) for r in rows])

    print("\n" + "=" * 108)
    print(f"{'j':>3} {'|A1|':>12} {'|A2|':>12} {'|A1^|':>12} {'|A2^|':>12} "
          f"{'|k2|':>10} {'k2n':>10} {'|k2h|':>10} {'k2nh':>10} {'share':>7}")
    for i, r in enumerate(rows):
        print(f"{int(j[i]):3d} {a1[i]:12.4e} {a2[i]:12.4e} {a1h[i]:12.4e} {a2h[i]:12.4e} "
              f"{k2[i]:10.6f} {k2n[i]:10.6f} {k2h[i]:10.6f} {k2nh[i]:10.6f} {r['share']:7.4f}")

    print("\n" + "=" * 108)
    print("log-log 斜率（全部点 / 尾窗 j>=max(2,Jmax-4)）与相邻点局部指数")
    for lab, y in (("|A1|", a1), ("|A2|", a2), ("|A1^|", a1h), ("|A2^|", a2h),
                   ("|k2|", k2), ("k2n", k2n), ("|k2h|", k2h), ("k2nh", k2nh)):
        s_all, loc = fit(j, y)
        tail = j >= max(2, j.max() - 4)
        s_tail = np.polyfit(np.log(j[tail]), np.log(y[tail]), 1)[0]
        locs = "  ".join(f"{v:+.3f}" for v in loc[-3:])
        print(f"  {lab:6s}  slope_all={s_all:+.4f}   slope_tail={s_tail:+.4f}   "
              f"last local: {locs}")

    print("\n常数假设检验：k2nh 与 k2n 的尾部")
    tail = j >= max(2, j.max() - 4)
    for lab, y in (("k2nh", k2nh), ("k2n", k2n)):
        v = y[tail]
        print(f"  {lab}: mean={v.mean():.6f}  std={v.std(ddof=1):.6f}  "
              f"rel-spread={v.std(ddof=1)/abs(v.mean()):.3e}  values="
              + " ".join(f"{x:.5f}" for x in v))

    np.savez(NPZ, j=j, A1=a1, A2=a2, A1h=a1h, A2h=a2h, k2=k2, k2n=k2n,
             k2h=k2h, k2nh=k2nh, share=np.array([r["share"] for r in rows]))
    print(f"\nsaved {NPZ}")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "analyze":
        analyze()
    else:
        jmin = int(sys.argv[1]) if len(sys.argv) > 1 else 1
        jmax = int(sys.argv[2]) if len(sys.argv) > 2 else 12
        run(jmin, jmax)
        analyze()
