# -*- coding: utf-8 -*-
"""
M7c-48 probe5  可定向性：这是把 624 与 48 分开的那一层
  推导：面 f 在体 t 内的诱导定向 = (-1)^f ×（其余三顶点的递增序）。
        粘合把面 f 的递增序映到面 f2 的 p-序，sign(p) 已固定在 -1（本族只取奇置换）。
        可定向 ⟺ 存在 σ_t∈{±1} 使 σ_{t2} = σ_t·(-1)^(f+f2) 对所有粘合成立。
        （即：σ 沿粘合传播无矛盾。）
"""
import os, sys
from itertools import permutations, product
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])

def gluing_face_sign(f, f2, img):
    """面 f 的递增序映到面 f2 的序，作为两个有序三元组之间的映射的符号"""
    A = FACES[f]; B = FACES[f2]
    pos = {v: i for i, v in enumerate(B)}
    p = [pos[img[v]] for v in A]
    return parity(p)

def orientable(fm):
    """σ 传播：面 f 在体 t 内的诱导定向 = (-1)^f ×(递增序)。
       粘合把面 f 的递增序映到面 f2 的 q-序；可定向要求
       σ_{t2} = -σ_t·(-1)^(f+f2)·q 。"""
    adj = defaultdict(list)
    for (t, f), (t2, f2, img) in fm.items():
        q = gluing_face_sign(f, f2, img)
        w = -((-1) ** (f + f2)) * q
        adj[t].append((t2, w))
    sig = {0: 1}
    stack = [0]
    while stack:
        t = stack.pop()
        for t2, w in adj[t]:
            want = sig[t] * w
            if t2 not in sig:
                sig[t2] = want; stack.append(t2)
            elif sig[t2] != want:
                return False, sig
    if len(sig) != T:
        return False, sig
    return True, sig

REF = {nm: decode(nm) for nm in ("m003", "m004")}
print("M7c-48 probe5：可定向性")
print("=" * 78)
for nm in ("m003", "m004"):
    o, sig = orientable(REF[nm])
    print(f"  [标定] {nm}: 可定向={o}  σ={sig}")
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
        o, sig = orientable(fm)
        tag = "≠"
        for nm in ("m004", "m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        stat[val][(tag, o)] += 1
        if not o and len(ex[val]) < 2:
            ex[val].append((mi, perms))
print("[普查] 按（归属, 可定向）分组")
for val in [(2, 10), (4, 8), (6, 6)]:
    print(f"  [{val}]")
    for (tag, o), n in sorted(stat[val].items()):
        print(f"      归属={tag:5s}  可定向={str(o):5s}  个数={n}")
print("")
for val, lst in ex.items():
    for mi, perms in lst:
        print(f"    不可定向例 [{val}] mi={mi} perms={perms}")
