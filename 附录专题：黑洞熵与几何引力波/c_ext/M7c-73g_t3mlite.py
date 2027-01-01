# -*- coding: utf-8 -*-
"""M7c-73g　t3mlite 的 Mcomplex 是否给出组合置换（含已知真值标定）。"""

from snappy.snap.t3mlite import Mcomplex

for nm, expect in (("m003", 8), ("m004", 8), ("m009", 4), ("m015", 4)):
    M = Mcomplex(nm)
    isos = M.isomorphisms_to(M)
    print("== %s  ntet=%d  组合自同构 %d 个（几何等距应为 %d）=="
          % (nm, len(M), len(isos), expect))
    for k, iso in enumerate(isos[:4]):
        print("   [%d] %s" % (k, {t: [str(v[0]), v[1].tuple()] for t, v in iso.items()}))
    print("")

print("== 一个 |Aut|=2 的 ntet=5 成员 ==")
from snappy import OrientableCuspedCensus
found = 0
for M in OrientableCuspedCensus:
    nt = M.num_tetrahedra()
    if nt > 5:
        break
    if nt == 5 and M.num_cusps() == 1 and M.symmetry_group().order() == 2:
        C = Mcomplex(M)
        isos = C.isomorphisms_to(C)
        print("  %s  组合自同构 %d 个（几何等距 2）" % (M.name(), len(isos)))
        for k, iso in enumerate(isos):
            print("     [%d] %s" % (k, {t: v[1].tuple() for t, v in iso.items()}))
        found += 1
        if found >= 2:
            break
