# -*- coding: utf-8 -*-
"""
M7c-39  认出 T=4 的 2 类
  拿普查（SnapPy OrientableCuspedCensus）里体积 = 4*v_tet 的 1-尖点流形，
  用 36n 的 decode 把它们的胶合数据读成我们的 fm 格式，然后
  (1) 逐条验五格判据（V=1 / 棱价数 6 / 切点类 6 / 链接边类 2 / 链接 chi=0）
  (2) 用 M7c-38 的同构判定两两对撞，看那 2 类是不是被合并出来的
执行：python -u M7c-39_h1_classes.py
"""
import os, sys, importlib.util
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output", "M7c-39_identify.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); _buf.append(s)

FACES = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]
EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
EIDX = {e: i for i, e in enumerate(EDGES)}


def load_mod(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# 36n 的主体没有 __main__ 守卫，只取函数定义段
src = open(os.path.join(HERE, "M7c-36n_trunc_h1.py"), encoding="utf-8").read()
head = src.split('P("="*78)')[0]
import snappy
G = {"__file__": os.path.join(HERE, "M7c-36n_trunc_h1.py"), "__name__": "m36n_head",
     "snappy": snappy}
exec(compile(head, "m36n_head", "exec"), G)


class UF:
    def __init__(s, n):
        s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]
            x = s.p[x]
        return x
    def u(s, a, b):
        ra, rb = s.f(a), s.f(b)
        if ra != rb:
            s.p[rb] = ra
    def classes(s):
        d = {}
        for i in range(len(s.p)):
            d.setdefault(s.f(i), []).append(i)
        return list(d.values())


def stats(fm, T):
    """返回 (顶点类数, 棱类大小表, 切点类大小表, 链接边类大小表)"""
    vuf = UF(4 * T); euf = UF(6 * T)
    cuf = UF(12 * T); luf = UF(12 * T)
    for (t, f), (t2, f2, img) in fm.items():
        if 4 * t + f > 4 * t2 + f2:
            continue
        A = FACES[f]
        for a in A:
            vuf.u(4 * t + a, 4 * t2 + img[a])
        for a in A:
            for b in A:
                if a >= b:
                    continue
                euf.u(6 * t + EIDX[(a, b)], 6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
        o1, o2 = 12 * t, 12 * t2
        for i in A:
            rest = [x for x in range(4) if x != i]
            for j in A:
                if i == j:
                    continue
                k1 = i * 3 + rest.index(j)
                ii, jj = img[i], img[j]
                rest2 = [x for x in range(4) if x != ii]
                k2 = ii * 3 + rest2.index(jj)
                cuf.u(o1 + k1, o2 + k2)
            x = [y for y in A if y != i]
            s1 = i * 3 + 0 if False else None
            a, b = min(x[0], x[1]), max(x[0], x[1])
            k1 = i * 3 + [(0, 1), (0, 2), (1, 2)].index(_pairidx(a, b))
            ia, ib = img[x[0]], img[x[1]]
            a2, b2 = min(ia, ib), max(ia, ib)
            jj = img[i]
            k2 = jj * 3 + [(0, 1), (0, 2), (1, 2)].index(_pairidx(a2, b2))
            luf.u(o1 + k1, o2 + k2)
    return (len(vuf.classes()),
            sorted(len(c) for c in euf.classes()),
            sorted(len(c) for c in cuf.classes()),
            sorted(len(c) for c in luf.classes()))


def _pairidx(a, b):
    tbl = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 0, (1, 3): 1, (2, 3): 0}
    return 0  # 占位，见下（改用手工算）


def stats2(fm, T):
    """干净版：直接用 (t,i,a,b) 元组建 UF，不搞偏移算术"""
    vuf = UF(4 * T); euf = UF(6 * T)
    vlist = []; vdic = {}
    for t in range(T):
        for i in range(4):
            for j in range(4):
                if i != j:
                    vdic[(t, i, j)] = len(vlist); vlist.append((t, i, j))
    cuf = UF(len(vlist))
    llist = []; ldic = {}
    for t in range(T):
        for i in range(4):
            rest = [x for x in range(4) if x != i]
            for u in range(3):
                for w in range(u + 1, 3):
                    a, b = min(rest[u], rest[w]), max(rest[u], rest[w])
                    ldic[(t, i, a, b)] = len(llist); llist.append((t, i, a, b))
    luf = UF(len(llist))
    for (t, f), (t2, f2, img) in fm.items():
        if 4 * t + f > 4 * t2 + f2:
            continue
        A = FACES[f]
        for a in A:
            vuf.u(4 * t + a, 4 * t2 + img[a])
        for a in A:
            for b in A:
                if a >= b:
                    continue
                euf.u(6 * t + EIDX[(a, b)], 6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
        for i in A:
            for j in A:
                if i != j:
                    cuf.u(vdic[(t, i, j)], vdic[(t2, img[i], img[j])])
            rest = [x for x in A if x != i]
            a, b = min(rest[0], rest[1]), max(rest[0], rest[1])
            ia, ib = img[rest[0]], img[rest[1]]
            luf.u(ldic[(t, i, a, b)], ldic[(t2, img[i], min(ia, ib), max(ia, ib))])
    return (len(vuf.classes()),
            sorted(len(c) for c in euf.classes()),
            sorted(len(c) for c in cuf.classes()),
            sorted(len(c) for c in luf.classes()))


def decode(name):
    d = snappy.Triangulation(name)._get_tetrahedra_gluing_data()
    fm = {}
    for t in range(len(d)):
        adj, perm = d[t]
        for f in range(4):
            p = perm[f]
            fm[(t, f)] = (adj[f], p[f], {a: p[a] for a in FACES[f]})
    return fm


def main():
    P("=" * 78)
    P("M7c-39 认出 T=4 的 2 类：直接读普查里的 4-四面体剖分")
    P("=" * 78)
    vt = 1.0149416064096536
    P("v_tet(正则理想) = %.13f    4*v_tet = %.10f" % (vt, 4 * vt))
    P("")

    names = []
    for M in snappy.OrientableCuspedCensus:
        if abs(M.volume() - 4 * vt) < 1e-6:
            names.append(M.name())
    P("[A] 普查里体积 = 4*v_tet 的全部：", ", ".join(names))
    P("")

    P("[B] 逐个：五格判据 + 各四面体的形状/体积")
    ok_list = []
    for nm in names:
        M = snappy.Manifold(nm)
        fm = decode(nm)
        T = len(fm) // 4
        nv, ecl, ccl, lcl = stats2(fm, T)
        vol = M.volume()
        # 每个四面体的体积（Im of Lobachevsky 之和不能直接取，用 manifold 的总量即可）
        good = (nv == 1 and set(ecl) == {6} and set(ccl) == {6} and set(lcl) == {2})
        P("  %-6s ntet=%d vol=%.10f  V=%d 棱%s 切点%s 链接%s  五格:%s  H1=%s"
          % (nm, T, vol, nv, set(ecl), set(ccl), set(lcl),
             "过 ✓" if good else "不过 ✗", M.homology()))
        if good:
            ok_list.append(nm)
    P("")
    P("[C] 五格全过的：", ", ".join(ok_list))
    P("")

    # 用 M7c-38 的同构判定两两对撞
    g38 = load_mod(os.path.join(HERE, "M7c-38_growth.py"), "g38")
    P("[D] 用 M7c-38 的 isomorphic 两两对撞（这些复形全是 T=4）")
    fms = {nm: decode(nm) for nm in ok_list}
    for i in range(len(ok_list)):
        for j in range(i + 1, len(ok_list)):
            a, b = ok_list[i], ok_list[j]
            same = g38.isomorphic(fms[a], fms[b], 4)
            P("  %-6s vs %-6s : %s" % (a, b, "同构（真流形不同 ⇒ 判定过松 ✗）" if same else "不同构 ✓"))
    P("")
    # ---------------- 级数 ----------------
    P("[E] 把整条级数从普查里读出来")
    P("    W_n := #{单尖点, ntet=2n, vol=2n*v_tet} = 全正则理想剖分的单尖点流形数")
    P("    %-3s %-4s %-5s %-12s %-12s %-12s %s"
      % ("n", "T", "W", "S=lnW", "s=S/n", "相邻斜率", "名单"))
    from mpmath import mp, log
    mp.dps = 12
    prev = None
    for n in range(1, 8):
        Tt = 2 * n
        hits = [M for M in snappy.OrientableCuspedCensus
                if M.num_cusps() == 1 and M.num_tetrahedra() == Tt
                and abs(M.volume() - Tt * vt) < 1e-6]
        w = len(hits)
        if w == 0:
            P("    %-3d %-4d %-5d %-12s %-12s %-12s %s"
              % (n, Tt, 0, "-", "-", "-", "（普查只到 10 体，此处无数据，不是真 0）"))
            continue
        S = log(w)
        d = "-" if prev is None else "%.6f" % (S - prev)
        names_s = ", ".join(M.name() for M in hits[:8]) + (" ..." if w > 8 else "")
        P("    %-3d %-4d %-5d %-12.6f %-12.6f %-12s %s"
          % (n, Tt, w, S, S / n, d, names_s))
        prev = S
    P("")
    P("    注：n>=6 需要 12 体以上，超出普查覆盖面。")
    P("")
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
    print("[写出]", OUT)


if __name__ == "__main__":
    main()
