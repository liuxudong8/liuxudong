# -*- coding: utf-8 -*-
"""M0-16 把可定向性并进枚举器（在 check() 里做定向传播），并与 SnapPy 逐解对账

判据（推导见 M0-16 md §2）：
  每个四面体带一个手性符号 s_t = +-1；面胶合 (t,f)->(t2,f2) 用 4 元置换 sigma
  （sigma(f)=f2, sigma(i)=img[i]），则必须
        s_t * s_{t2} = -sign(sigma)
  其中 sign(sigma) 是 sigma 作为 4 元置换的奇偶。全图能否一致传播 = 可定向。

自检（与 SnapPy 的 is_orientable 逐解对账，不是逐类）：
  T=2 应全部可定向（m003/m004）；T=3 应全部不可定向（m025）；T=4 应全部可定向。

用法：python M0-16_orientation_in_enum.py <T>
"""
import os, sys, time, importlib.util
from collections import defaultdict

os.environ["ROOTMODE"] = "self1"
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output", "M0-16_orientation_in_enum.txt")

_buf = []


def P(s=""):
    _buf.append(s)
    print(s)
    sys.stdout.flush()


def load_enum():
    path = os.path.join(HERE, "M0-14_oddT.py")
    spec = importlib.util.spec_from_file_location("m014", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def parity4(sig):
    inv = 0
    for i in range(4):
        for j in range(i + 1, 4):
            if sig[i] > sig[j]:
                inv += 1
    return -1 if inv % 2 else 1


def orientable(fm, T):
    """四面体手性传播。返回 (可定向?, 传播到的四面体数)"""
    adj = defaultdict(list)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2):
            continue
        sig = {f: f2}
        sig.update(img)
        sig = [sig[k] for k in range(4)]
        r = -parity4(sig)
        adj[t].append((t2, r))
        adj[t2].append((t, r))
    sign = {0: 1}
    stack = [0]
    while stack:
        t = stack.pop()
        for t2, r in adj[t]:
            want = sign[t] * r
            if t2 in sign:
                if sign[t2] != want:
                    return False, len(sign)
            else:
                sign[t2] = want
                stack.append(t2)
    return len(sign) == T, len(sign)


def main():
    import snappy
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    P("=" * 78)
    P("M0-16 可定向性并入枚举器   T = %d 个四面体" % T)
    P("=" * 78)
    P("根口径(ROOTMODE) = %s" % os.environ.get("ROOTMODE"))
    P("")

    m = load_enum()

    # 用子类把定向判据塞进 check()，其余枚举逻辑一字不改
    class EnumO(m.Enum):
        def __init__(self, T, cap=0):
            super().__init__(T, cap)
            self.ori = []

        def check(self, fm, n, vuf, euf, cuf, luf):
            if n != self.T:
                return
            if len({vuf.f(x) for x in range(4 * n)}) != 1:
                return
            if any(len(cuf.mem[cuf.f(x)]) != 6 for x in range(12 * n)):
                return
            if any(len(euf.mem[euf.f(x)]) != 6 for x in range(6 * n)):
                return
            if any(len(luf.mem[luf.f(x)]) != 2 for x in range(12 * n)):
                return
            if not m.link_ok(fm, n):
                return
            ok, _k = orientable(fm, n)
            self.found.append(dict(fm))
            self.ori.append(ok)

    t0 = time.time()
    E = EnumO(T)
    E.run()
    dt = time.time() - t0
    P("[A] 枚举（check() 里已带定向传播）：节点 %d，可容许原始 %d，用时 %.1f s"
      % (E.nodes, len(E.found), dt))
    if not E.found:
        P("    => 本层为空。")
    else:
        n_ori = sum(1 for x in E.ori if x)
        P("    其中可定向 %d 个 / 非可定向 %d 个" % (n_ori, len(E.ori) - n_ori))
        P("")

        # 同构类（按代表报定向；同类内定向应一致，顺带查一遍）
        buckets = {}
        for i, fm in enumerate(E.found):
            buckets.setdefault(m.tetgraph_sig(fm, T), []).append(i)
        reps = []
        for sig, idxs in sorted(buckets.items()):
            loc = []
            for i in idxs:
                if not any(m.isomorphic(E.found[i], E.found[j], T) for j in loc):
                    loc.append(i)
            reps.extend(loc)
        P("[B] 同构类 %d 个（平均每类 %.2f 个原始描述）" % (len(reps), len(E.found) / len(reps)))
        bad = 0
        for i in reps:
            P("    类代表 #%-4d 可定向=%s" % (i, "是" if E.ori[i] else "否"))
        # 同类内定向一致性
        lab = {}
        for sig, idxs in buckets.items():
            for i in idxs:
                lab.setdefault(sig, set()).add(E.ori[i])
        for sig, s in lab.items():
            if len(s) > 1:
                bad += 1
        P("    同类内定向前后不一致的桶数 = %d（应为 0）" % bad)
        P("")

        # 与 SnapPy 逐解对账
        P("[C] 与 SnapPy is_orientable 逐解对账（%d 个解）" % len(E.found))
        mism = []
        for i, fm in enumerate(E.found):
            nb = [[None] * 4 for _ in range(T)]
            pm = [[None] * 4 for _ in range(T)]
            for (t, f), (t2, f2, img) in fm.items():
                sig = {f: f2}
                sig.update(img)
                nb[t][f] = t2
                pm[t][f] = [sig[k] for k in range(4)]
            M = snappy.Triangulation("empty")
            M._from_tetrahedra_gluing_data([(nb[t], pm[t]) for t in range(T)])
            so = bool(M.is_orientable())
            if so != E.ori[i]:
                mism.append((i, E.ori[i], so))
        P("    不一致 %d 个" % len(mism))
        for x in mism[:10]:
            P("      #%d 组合判 %s / SnapPy 判 %s" % (x[0], x[1], x[2]))
        P("")
        P("[D] 结论")
        P("    组合判据 %s SnapPy 逐解一致" % ("与" if not mism else "*不*与"))
        P("    可定向解 %d / 非可定向解 %d（原始描述）" % (n_ori, len(E.ori) - n_ori))
    P("")
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "a", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(_buf) + "\n")
    P("[写出] " + OUT)


if __name__ == "__main__":
    main()
