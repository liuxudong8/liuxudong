# -*- coding: utf-8 -*-
"""
M7c-48 probe  探针：八个面置换的循环型多重集，是否把 m003 / m004 分干净
              并查它是不是 G-不变量（在 24 条 m004 表上逐个验）
执行：python -u ...\\M7c-48_probe_cyc.py
"""
import os, sys
from itertools import permutations, product
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "M7c-48_orbit_stabilizer.py"), encoding="utf-8").read().split("P(\"=\"*84)")[0])

def cyc(p):
    seen = set(); out = []
    for i in range(len(p)):
        if i in seen: continue
        j = i; L = 0
        while j not in seen:
            seen.add(j); j = p[j]; L += 1
        out.append(L)
    return tuple(sorted(out, reverse=True))

def full_perms(fm):
    """八个槽的完整 4-置换（p(f) = 目标面，其余按 img）"""
    out = []
    for t in range(T):
        for f in range(4):
            t2, f2, img = fm[(t, f)]
            out.append(tuple(img.get(a, f) for a in range(4)))
    return out

def cycProfile(fm):
    return tuple(sorted(Counter(cyc(p) for p in full_perms(fm)).items()))

REF = {nm: decode(nm) for nm in ("m003", "m004")}
print("参照：")
for nm in ("m003", "m004"):
    print(f"  {nm}: {full_perms(REF[nm])}")
    print(f"       循环型多重集 = {cycProfile(REF[nm])}")
print()

# 枚举（只取奇置换口径，与 [B] 同）
TR = list(matchings([(t, f) for t in range(T) for f in range(4)]))
rows = []
for mi, matching in enumerate(TR):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, Vc, Ec = build(matching, perms)
        if len(Ec) != T or len(Vc) != 1: continue
        val = tuple(sorted(len(c) for c in Ec))
        if val != (6, 6): continue
        if not all(link_ok(fm, set(cl)) for cl in Vc): continue
        tag = "≠"
        for nm in ("m004", "m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        rows.append((tag, cycProfile(fm), mi, perms))

print(f"(6,6) 表数 = {len(rows)}")
ct = Counter((tag, prof) for tag, prof, _, _ in rows)
print("按（归属, 循环型多重集）分组：")
for (tag, prof), n in sorted(ct.items()):
    print(f"  {tag:5s} {n:3d}  {prof}")
print()

# 判别力：用循环型多重集能否完美预测归属
pred = {}
for tag, prof, _, _ in rows:
    pred.setdefault(prof, set()).add(tag)
print("判别力检查（每个循环型多重集对应的归属集合）：")
for prof, tags in pred.items():
    print(f"  {prof} → {tags}  {'唯一' if len(tags)==1 else '混淆'}")
ok = all(len(v) == 1 for v in pred.values()) and len(pred) == 2
print(f"⇒ 循环型多重集{'能' if ok else '不能'}把 48 个完全二分，且分出的两类数 =",
      {t: sum(1 for r in rows if r[0] == t) for t in ('m003', 'm004')})
