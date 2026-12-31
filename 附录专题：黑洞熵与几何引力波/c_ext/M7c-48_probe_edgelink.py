# -*- coding: utf-8 -*-
"""
M7c-48 probe4  棱链接是否单圈 —— 36d 只做了 χ=0、没做的那一层
  模型：棱 e=(a,b) 的链接是一个圈；圈的顶点 = 含 e 的面（每个棱槽两个，跨面成对），
        圈的弧 = 含 e 的四面体（每个棱槽一条，连它的两个面）。
        故链接连通 ⟺ 单圈（每个面顶点度数恒为 2）。
  标定：m003/m004 是真流形，其每条棱类必须给 1。
"""
import os, sys
from itertools import permutations, product
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

def edge_classes(fm):
    euf = UF(6*T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2): continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b: continue
                euf.u(6*t+EIDX[(a,b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
    return euf.classes()

def edge_link_comps(fm, eslots):
    """链接 = 棱芽上的 2-正则图：从棱芽 (t,e) 跨「含 e 的两个面」各得一个邻居。
       单圈 ⟺ 连通分量 = 1。"""
    germs = list(dict.fromkeys(eslots))
    idx = {g: i for i, g in enumerate(germs)}
    uf = UF(len(germs))
    for (t, e) in germs:
        a, b = EDGES[e]
        for f in range(4):
            if f == a or f == b: continue          # 含 e 的面 = 缺顶点 f ∉ {a,b}
            if (t, f) not in fm: continue
            t2, f2, img = fm[(t, f)]
            if a not in img or b not in img: continue
            e2 = EIDX[tuple(sorted((img[a], img[b])))]
            if (t2, e2) in idx:
                uf.u(idx[(t, e)], idx[(t2, e2)])
    return len({uf.f(i) for i in range(len(germs))})

REF = {nm: decode(nm) for nm in ("m003", "m004")}
print("M7c-48 probe4：棱链接是否单圈")
print("=" * 78)
print("[标定] 真流形 m003 / m004：每条棱类的链接分量（必须全 = 1）")
for nm in ("m003", "m004"):
    fm = REF[nm]
    ecs = edge_classes(fm)
    comps = [edge_link_comps(fm, [(j // 6, j % 6) for j in cl]) for cl in ecs]
    print(f"    {nm}: 棱类 {len(ecs)} 条，价数 {[len(c) for c in ecs]}，链接分量 {comps}"
          f"  {'OK' if all(c == 1 for c in comps) else '**FAIL**'}")
print("")

TR = list(matchings([(t, f) for t in range(T) for f in range(4)]))
stat = defaultdict(Counter)
ex = defaultdict(list)
for mi, matching in enumerate(TR):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, Vc, Ec = build(matching, perms)
        if len(Ec) != T or len(Vc) != 1: continue
        val = tuple(sorted(len(c) for c in Ec))
        if val not in [(2, 10), (4, 8), (6, 6)]: continue
        if not all(link_ok(fm, set(cl)) for cl in Vc): continue
        comps = [edge_link_comps(fm, [(j // 6, j % 6) for j in cl]) for cl in Ec]
        tag = "≠"
        for nm in ("m004", "m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        stat[val][(tag, all(c == 1 for c in comps))] += 1
        if not all(c == 1 for c in comps) and len(ex[val]) < 3:
            ex[val].append((mi, perms, tuple(comps)))
print("[普查] 按（归属, 棱链接全单圈）分组")
for val in [(2, 10), (4, 8), (6, 6)]:
    print(f"  [{val}]")
    for (tag, ok), n in sorted(stat[val].items()):
        print(f"      归属={tag:5s}  棱链接全单圈={str(ok):5s}  个数={n}")
print("")
for val, lst in ex.items():
    for mi, perms, comps in lst:
        print(f"    例 [{val}] mi={mi} perms={perms} 各棱类链接分量={comps}")
print("")
print("读法：棱链接分量 = 1 才是流形；> 1 表示该棱是「捏」的（book 型奇点）。")
