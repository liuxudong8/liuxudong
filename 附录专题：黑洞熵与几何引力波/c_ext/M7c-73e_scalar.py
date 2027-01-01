# -*- coding: utf-8 -*-
"""
M7c-73e　cusp 路径的可用性：|Aut|=2 的两个元素在 cusp 上是否都是标量（无信息）

若两个元素的 cusp_map 都是 ±I（PSL 下的恒等），则 cusp 层面完全没有关于该对合的信息，
「用 cusp 分类对合类型」这条路整体不可行，必须换到组合层面（需 tetrahedra_images）。
"""

import snappy


def is_scalar(m, tol=1e-9):
    a, b = complex(m[0, 0]), complex(m[0, 1])
    c, d = complex(m[1, 0]), complex(m[1, 1])
    return abs(b) < tol and abs(c) < tol and abs(a - d) < tol


def trace_of(m):
    return complex(m[0, 0]) + complex(m[1, 1])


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
    mats = [iso.cusp_maps()[0] for iso in G.isometries()]
    nsc = sum(1 for m in mats if is_scalar(m))
    key = "两者皆标量" if nsc == 2 else ("一标量一非" if nsc == 1 else "皆非标量")
    stat[nt][key] = stat[nt].get(key, 0) + 1

print("M7c-73e　|Aut|=2 的 cusp_map 是否退化")
print("")
print("  ntet   总数  两者皆标量   一标量一非   皆非标量")
for nt in (5, 6, 7):
    s = stat[nt]
    print("  %4d  %6d  %10d  %11d  %10d"
          % (nt, tot[nt], s.get("两者皆标量", 0), s.get("一标量一非", 0), s.get("皆非标量", 0)))
print("")
allsc = sum(stat[n].get("两者皆标量", 0) for n in (5, 6, 7))
alltot = sum(tot.values())
print("  合计：%d / %d = %.1f%% 的成员，两个元素在 cusp 上都是标量"
      % (allsc, alltot, 100.0 * allsc / alltot if alltot else 0))
print("")
print("  ⟹ 若比例很高，则「用 cusp_map 分类对合类型」对本层整体无效：")
print("     层内绝大多数成员在 cusp 层面看不出任何差异。")
