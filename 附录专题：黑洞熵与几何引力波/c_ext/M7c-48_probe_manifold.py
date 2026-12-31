# -*- coding: utf-8 -*-
"""
M7c-48 probe3  一致性探针：(2,10)/(4,8) 那 624 个到底是不是流形
  依据：1 尖点、2 个体的可定向流形只有 m003/m004（普查）。若某表不与它们同构却过了
        link χ=0，则它在「顶点链接是否连通」这一层就不是流形 —— 或我的同构引擎错。
  做法：逐个顶点类，把链接的三角形按共享链接边做并查集，数连通分量。
"""
import os, sys
from itertools import permutations, product
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

def link_comps(fm, vslot):
    """返回链接的连通分量数（链接三角形 = (t,i) 槽，两三角形共享链接边即相连）"""
    tris = [(t, i) for t in range(T) for i in range(4) if 4*t+i in vslot]
    uf = UF(len(tris))
    idx = {tr: k for k, tr in enumerate(tris)}
    def partner(s):
        t, i, j = s
        if (t, j) not in fm: return None
        t2, j2, img = fm[(t, j)]
        if i not in img: return None
        return (t2, img[i], j2)
    seen = set()
    for (t, i) in tris:
        for j in range(4):
            if j == i: continue
            s = (t, i, j)
            if s in seen: continue
            p = partner(s)
            if p is None: continue
            seen.add(s); seen.add(p)
            if p[0:2] in idx:
                uf.u(idx[(t, i)], idx[p[0:2]])
    return len({uf.f(k) for k in range(len(tris))})

def edge_link_circles(fm, eslots):
    """一条边类的链接：每个边槽给两个角 (t, c), (t, d)，数若干圈"""
    corners = []
    for (t, e) in eslots:
        a, b = EDGES[e]
        rest = [x for x in range(4) if x != a and x != b]
        for c in rest: corners.append((t, c))
    # 相邻：同一四面体内两角共享棱 (t, i-棱)；跨面由粘合给出
    uf = UF(len(corners)); idx = {c: k for k, c in enumerate(corners)}
    def nbr(c):
        """围绕顶点 c 的棱（在四面体 t 内）通向的另一个角"""
        t, cc = c
        # 角 (t,cc) 在棱 (t, i) 侧：i != cc，两面 (t,i),(t,j) j∉{i,cc}
        out = []
        for i in range(4):
            if i == cc: continue
            out.append((t, i))
        return out
    # 简化：用粘合把角映射，再在四面体内接对
    for (t, e) in eslots:
        a, b = EDGES[e]
        rest = [x for x in range(4) if x != a and x != b]
        uf.u(idx[(t, rest[0])], idx[(t, rest[1])])
        # 跨面：面 a 与面 b 各把角送出去
        for f in (a, b):
            if (t, f) not in fm: continue
            t2, f2, img = fm[(t, f)]
            for c in rest:
                if c in img and (t2, img[c]) in idx:
                    uf.u(idx[(t, c)], idx[(t2, img[c])])
    return len({uf.f(k) for k in range(len(corners))})

REF = {nm: decode(nm) for nm in ("m003", "m004")}
TR = list(matchings([(t, f) for t in range(T) for f in range(4)]))
print("M7c-48 probe3：624 个是不是流形（顶点链接连通性）")
print("=" * 78)
stat = defaultdict(Counter)
bad_examples = defaultdict(list)
for mi, matching in enumerate(TR):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, Vc, Ec = build(matching, perms)
        if len(Ec) != T or len(Vc) != 1: continue
        val = tuple(sorted(len(c) for c in Ec))
        if val not in [(2, 10), (4, 8), (6, 6)]: continue
        if not all(link_ok(fm, set(cl)) for cl in Vc): continue
        nc = sum(link_comps(fm, set(cl)) for cl in Vc)
        tag = "≠"
        for nm in ("m004", "m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        stat[val][(tag, nc)] += 1
        if nc > 1 and len(bad_examples[val]) < 2:
            bad_examples[val].append((mi, perms, nc))
print("")
for val in [(2, 10), (4, 8), (6, 6)]:
    print(f"[{val}]")
    for (tag, nc), n in sorted(stat[val].items()):
        print(f"    归属={tag:5s}  顶点链接连通分量={nc}  个数={n}")
print("")
for val, ex in bad_examples.items():
    for mi, perms, nc in ex:
        print(f"    例 [{val}] mi={mi} perms={perms} 链接分量={nc}")
print("")
print("读法：链接分量=1 且 χ=0 ⇒ 顶点是环面尖点；分量>1 ⇒ 该顶点是「捏」点，不是流形顶点。")
