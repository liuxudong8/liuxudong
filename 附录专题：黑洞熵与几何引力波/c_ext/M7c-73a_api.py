# -*- coding: utf-8 -*-
"""M7c-73a　探 API：|Aut|=2 的对合能否在三角剖分上读出固定点集。"""

import snappy


def perm_order(p):
    """置换的阶。p: list，p[i] = 像。"""
    n = len(p)
    seen = [False] * n
    from math import gcd
    o = 1
    for i in range(n):
        if seen[i]:
            continue
        k, j = 0, i
        while not seen[j]:
            seen[j] = True
            j = p[j]
            k += 1
        o = o * k // gcd(o, k)
    return o


def dump(name):
    M = snappy.Manifold(name) if not hasattr(name, "isomorphisms_to") else name
    print("== %s  ntet=%d cusps=%d aut=%d =="
          % (M.name(), M.num_tetrahedra(), M.num_cusps(), M.symmetry_group().order()))
    isos = M.isomorphisms_to(M)
    print("  isomorphisms_to(self): %d 个" % len(isos))
    for k, iso in enumerate(isos):
        ti = getattr(iso, "tetrahedra_images", None)
        o = perm_order(ti) if ti else None
        fixed = [i for i, j in enumerate(ti)] if ti else []
        nfix = sum(1 for i, j in enumerate(ti) if i == j) if ti else 0
        print("  [%d] 阶=%s  不动四面体=%d  ti=%s" % (k, o, nfix, ti))
        for attr in ("face_images", "edge_images", "vertex_images"):
            if hasattr(iso, attr):
                print("       %s = %s" % (attr, getattr(iso, attr)[:6]))
    print("")


print("### 已知 aut=4 的小成员（看多元素结构）")
dump("m009")
dump("m015")

print("### 一个 aut=2 的 ntet=5 成员")
found = 0
for M in snappy.OrientableCuspedCensus:
    nt = M.num_tetrahedra()
    if nt > 5:
        break
    if nt == 5 and M.num_cusps() == 1 and M.symmetry_group().order() == 2:
        dump(M)
        found += 1
        if found >= 2:
            break

print("### 一个 aut=2 的 ntet=7 成员")
found = 0
for M in snappy.OrientableCuspedCensus:
    nt = M.num_tetrahedra()
    if nt > 7:
        break
    if nt == 7 and M.num_cusps() == 1 and M.symmetry_group().order() == 2:
        dump(M)
        found += 1
        if found >= 1:
            break
