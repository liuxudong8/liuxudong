# -*- coding: utf-8 -*-
"""M7c-73f　最后一试：extends_to_link 能否给出对合的离散分类。"""

import snappy

print("== 已知例子的 extends_to_link ==")
for nm in ("m003", "m004", "m009", "m015"):
    M = snappy.Manifold(nm)
    G = M.symmetry_group()
    print("  %s aut=%d H1=%s" % (nm, G.order(), M.homology()))
    for k, iso in enumerate(G.isometries()):
        try:
            r = iso.extends_to_link()
        except Exception as e:
            r = "ERR %s" % type(e).__name__
        print("     [%d] extends_to_link -> %r" % (k, r))

print("")
print("== |Aut|=2 的成员上 extends_to_link 的分布（ntet=5,6,7）==")
stat = {5: {}, 6: {}, 7: {}}
tot = {5: 0, 6: 0, 7: 0}
for M in snappy.OrientableCuspedCensus:
    nt = M.num_tetrahedra()
    if nt > 7:
        break
    if nt < 5 or M.num_cusps() != 1:
        continue
    G = M.symmetry_group()
    if G.order() != 2:
        continue
    tot[nt] += 1
    vals = []
    for iso in G.isometries():
        try:
            vals.append(bool(iso.extends_to_link()))
        except Exception:
            vals.append(None)
    key = str(sorted(vals, key=lambda x: (x is None, x)))
    stat[nt][key] = stat[nt].get(key, 0) + 1

for nt in (5, 6, 7):
    print("  ntet=%d  总数 %d" % (nt, tot[nt]))
    for k, v in sorted(stat[nt].items(), key=lambda x: -x[1]):
        print("     %-24s %5d  (%.1f%%)" % (k, v, 100.0 * v / tot[nt]))
