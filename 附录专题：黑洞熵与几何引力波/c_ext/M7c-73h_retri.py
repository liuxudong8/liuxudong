# -*- coding: utf-8 -*-
"""M7c-73h　能否通过换剖分让 Mcomplex 看见全等距群（m015 应为 4）。"""

import snappy
from snappy.snap.t3mlite import Mcomplex


def n_aut(M, tag):
    C = Mcomplex(M)
    k = len(C.isomorphisms_to(C))
    print("  %-14s ntet=%-3d 自同构 %d" % (tag, M.num_tetrahedra(), k))
    return k


for nm, expect in (("m015", 4), ("m009", 4), ("m003", 8)):
    print("== %s  几何等距应为 %d ==" % (nm, expect))
    n_aut(snappy.Manifold(nm), "原始剖分")

    M = snappy.Manifold(nm)
    try:
        M.canonical_retriangulation()
        n_aut(M, "canonical")
    except Exception as e:
        print("  canonical 失败:", type(e).__name__)

    best = 0
    for k in range(8):
        M2 = snappy.Manifold(nm)
        M2.randomize()
        best = max(best, n_aut(M2, "randomize#%d" % k))
    print("  随机化 8 次最大值 = %d  %s" % (best, "命中" if best == expect else "**未命中**"))
    print("")
