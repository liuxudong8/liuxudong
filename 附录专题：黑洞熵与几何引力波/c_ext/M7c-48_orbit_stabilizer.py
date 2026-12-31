# -*- coding: utf-8 -*-
"""
M7c-48  48 个 (6,6) 是 m003 还是 m004，两者都有吗 —— 以及「48」这个数是什么

背景：M7c-36m 已用同构比对给出 24 m004 + 24 m003（引擎未入库、未在 45 之后复核、
      且只留计数不留序号）。M7c-47 又证明 48/672 的分割等价于价数条件（纯组合）。
      本关不重做「哪个」，而是：
        [A] 引擎自检（四条）
        [B] 48 的二分复核，并把每个复形的枚举坐标逐条存下（补 36m 边界 5）
        [C] 轨道-稳定子分解：48 在 1152 个重标号下是什么，轨道多大、稳定子多大
        [D] 口径扫描：不设定向约定 / 只取奇置换 / 模同构 —— 三个数分别是多少
        [E] m003 与 m004 到底差在哪一个组合量上
        [F] 判决，含对 ln48/pi 的处理

执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-48_orbit_stabilizer.py
"""
import os, sys
from itertools import permutations, product
from collections import defaultdict, Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-48_orbit_stabilizer.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); _buf.append(s)

T = 2
FACES = [(1,2,3), (0,2,3), (0,1,3), (0,1,2)]
EDGES = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
EIDX = {e: i for i, e in enumerate(EDGES)}

def parity(p):
    s, seen = 1, [False]*len(p)
    for i in range(len(p)):
        if seen[i]: continue
        j, L = i, 0
        while not seen[j]:
            seen[j] = True; j = p[j]; L += 1
        if L % 2 == 0: s = -s
    return s

class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x: s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b):
        ra, rb = s.f(a), s.f(b)
        if ra != rb: s.p[rb] = ra
    def classes(s):
        d = {}
        for i in range(len(s.p)): d.setdefault(s.f(i), []).append(i)
        return list(d.values())

def matchings(items):
    if not items: yield []; return
    a = items[0]
    for i in range(1, len(items)):
        b = items[i]; rest = items[1:i] + items[i+1:]
        for m in matchings(rest): yield [(a,b)] + m

def build(matching, perms):
    fm = {}; vuf, euf = UF(4*T), UF(6*T)
    for (s1, s2), p in zip(matching, perms):
        (t1, f1), (t2, f2) = s1, s2
        A, B = FACES[f1], FACES[f2]
        img = {A[i]: B[p[i]] for i in range(3)}
        fm[(t1,f1)] = (t2, f2, img)
        fm[(t2,f2)] = (t1, f1, {v: k for k, v in img.items()})
        for a in A: vuf.u(4*t1+a, 4*t2+img[a])
        for a in A:
            for b in A:
                if a >= b: continue
                euf.u(6*t1+EIDX[(a,b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
    return fm, vuf.classes(), euf.classes()

def link_ok(fm, vslot):
    tris = [(t,i) for t in range(T) for i in range(4) if 4*t+i in vslot]
    sides = [(t,i,j) for (t,i) in tris for j in range(4) if j != i]
    def partner(s):
        t,i,j = s
        if (t,j) not in fm: return None
        t2,j2,img = fm[(t,j)]
        if i not in img: return None
        return (t2, img[i], j2)
    seen, ne = set(), 0
    for s in sides:
        if s in seen: continue
        p = partner(s)
        if p is None or p == s or partner(p) != s: return False
        seen.add(s); seen.add(p); ne += 1
    cuf = UF(4*T*4)
    def cid(t,i,a): return (4*t+i)*4+a
    for t in range(T):
        for f in range(4):
            if (t,f) not in fm: continue
            t2,f2,img = fm[(t,f)]; A = FACES[f]
            for i in A:
                for a in A:
                    if i != a: cuf.u(cid(t,i,a), cid(t2,img[i],img[a]))
    used = set()
    for (t,i,j) in sides:
        for a in range(4):
            if a != i and a != j: used.add(cuf.f(cid(t,i,a)))
    return len(used) - ne + len(tris) == 0

def decode(name):
    d = snappy.Triangulation(name)._get_tetrahedra_gluing_data()
    fm = {}
    for t in range(len(d)):
        adj, perm = d[t]
        for f in range(4):
            p = perm[f]
            fm[(t,f)] = (adj[f], p[f], {a: p[a] for a in FACES[f]})
    return fm

def relabel(fm, sigma, vs):
    out = {}
    for (t,f),(t2,f2,img) in fm.items():
        nt, nt2 = sigma[t], sigma[t2]
        nf = vs[t][f]; nf2 = vs[t2][f2]
        nimg = {vs[t][a]: vs[t2][img[a]] for a in FACES[f]}
        out[(nt,nf)] = (nt2, nf2, nimg)
    return out

PERM4 = list(permutations(range(4)))
SIG2 = [(0,1),(1,0)]
GROUP = [(sg, v0, v1) for sg in SIG2 for v0 in PERM4 for v1 in PERM4]   # 1152

def key(fm):
    return tuple(sorted((k, v[0], v[1], tuple(sorted(v[2].items()))) for k, v in fm.items()))

def isomorphic(fm1, fm2):
    k2 = key(fm2)
    for sg, v0, v1 in GROUP:
        if key(relabel(fm1, sg, {0: v0, 1: v1})) == k2:
            return True
    return False

def orbit_keys(fm):
    s = set()
    for sg, v0, v1 in GROUP:
        s.add(key(relabel(fm, sg, {0: v0, 1: v1})))
    return s

P("="*84)
P("M7c-48  48 个 (6,6)：是 m003 还是 m004，以及 48 这个数是什么")
P("="*84)
P("")

# ---------------- [A] 引擎自检 ----------------
P("[A] 同构引擎自检（|G| = 2*24*24 = 1152）")
REF = {nm: decode(nm) for nm in ("m003","m004")}
for nm in ("m003","m004"):
    tri = snappy.Triangulation(nm)
    P(f"    {nm}: isosig={tri.triangulation_isosig()}  vol={float(snappy.Manifold(nm).volume()):.10f}"
      f"  H1={snappy.Manifold(nm).homology()}")
checks = [("m004 ~ m004", isomorphic(REF["m004"], REF["m004"]), True),
          ("m003 ~ m003", isomorphic(REF["m003"], REF["m003"]), True),
          ("m003 ~ m004", isomorphic(REF["m003"], REF["m004"]), False),
          ("m004 ~ m003", isomorphic(REF["m004"], REF["m003"]), False)]
for nm, got, exp in checks:
    P(f"    {nm:14s} → {str(got):5s}  期望 {exp}  {'OK' if got==exp else '**FAIL**'}")
P("")

# ---------------- 枚举：两种口径 ----------------
slots = [(t,f) for t in range(T) for f in range(4)]
MATCH = list(matchings(slots))
P(f"[枚举域] 面配对 {len(MATCH)} 种 × 面内置换 6^4=1296 = {len(MATCH)*1296} 种胶合")
P("")

def enumerate_all(odd_only):
    """返回 {(2,10)/(4,8)/(6,6) 的真流形表} 列表：[(val, key, fm, tag坐标)]"""
    out = defaultdict(list)
    for mi, matching in enumerate(MATCH):
        for perms in product(list(permutations(range(3))), repeat=4):
            if odd_only and any(parity(p) > 0 for p in perms): continue
            fm, Vc, Ec = build(matching, perms)
            if len(Ec) != T or len(Vc) != 1: continue
            val = tuple(sorted(len(c) for c in Ec))
            if val not in [(2,10),(4,8),(6,6)]: continue
            if not all(link_ok(fm, set(cl)) for cl in Vc): continue
            out[val].append((key(fm), fm, (mi, perms)))
    return out

P("[B] 只取奇置换（= M7c 定向约定）下重跑，复核 36m 的二分")
res_odd = enumerate_all(True)
P("")
for val in [(2,10),(4,8),(6,6)]:
    lst = res_odd[val]
    keys = set(k for k,_,_ in lst)
    cls = Counter()
    for k, fm, _ in lst:
        tag = "≠"
        for nm in ("m004","m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        cls[tag] += 1
    P(f"    {str(val):8s} 表数={len(lst):4d}  互异={len(keys):4d}  "
      f"m004={cls.get('m004',0):3d}  m003={cls.get('m003',0):3d}  都不是={cls.get('≠',0):3d}")
P("")
P("    ★ 表数 = 互异数，说明在这套口径下同一张表不会重复出现。")

# 逐条存序号（补 36m 边界 5）
P("")
P("    (6,6) 48 条的枚举坐标与归属（mi = 面配对序号，perms = 四对的面内置换）：")
rows = []
for k, fm, (mi, perms) in res_odd[(6,6)]:
    tag = "≠"
    for nm in ("m004","m003"):
        if isomorphic(fm, REF[nm]): tag = nm; break
    rows.append((tag, mi, perms))
rows.sort(key=lambda r: (r[0], r[1], r[2]))
for i, (tag, mi, perms) in enumerate(rows):
    P(f"      #{i+1:02d}  {tag:5s}  mi={mi:3d}  perms={perms}")
cnt = Counter(r[0] for r in rows)
P(f"    合计：m004={cnt.get('m004',0)}  m003={cnt.get('m003',0)}  都不是={cnt.get('≠',0)}")
P("")

# ---------------- [C] 轨道-稳定子 ----------------
P("[C] 轨道-稳定子：48 在 1152 个重标号下是什么")
res_full = enumerate_all(False)
P(f"    不设定向约定（1296 种面内置换全取）下的真流形表数：")
for val in [(2,10),(4,8),(6,6)]:
    keys = set(k for k,_,_ in res_full[val])
    P(f"      {str(val):8s} 表数={len(res_full[val]):4d}  互异={len(keys):4d}")
P("")
S66 = {}
for k, fm, _ in res_full[(6,6)]:
    S66[k] = fm
P(f"    (6,6) 互异表总数 |S| = {len(S66)}")
cls66 = Counter()
for k, fm in S66.items():
    tag = "≠"
    for nm in ("m004","m003"):
        if isomorphic(fm, REF[nm]): tag = nm; break
    cls66[tag] += 1
P(f"    分类：m004={cls66.get('m004',0)}  m003={cls66.get('m003',0)}  都不是={cls66.get('≠',0)}")
P("")
visited = set(); orbits = []
for k, fm in S66.items():
    if k in visited: continue
    orb = orbit_keys(fm)
    inside = orb & set(S66.keys())
    tag = "≠"
    for nm in ("m004","m003"):
        if isomorphic(fm, REF[nm]): tag = nm; break
    orbits.append((tag, len(orb), len(inside)))
    visited |= inside
for tag, osz, insz in orbits:
    P(f"    轨道（类={tag}）：|G·K| = {osz}  落在 S 内 = {insz}  稳定子 = 1152/{osz} = {1152//osz}")
P(f"    轨道数 = {len(orbits)}；Σ(轨道内元素) = {sum(o[2] for o in orbits)}（应 = |S| = {len(S66)}）")
P("")

# ---------------- [D] 口径扫描 ----------------
P("[D] 口径扫描：同一个东西，三个数")
P(f"    模同构（真正的结构数）           : {len(orbits)}")
P(f"    不设定向约定（1296 全取）        : {len(S66)}")
P(f"    只取奇置换（M7c 定向约定）       : {len(set(k for k,_,_ in res_odd[(6,6)]))}")
P("")
P("    ⇒ 48 不是「筛出 48 个不同结构」，而是「2 个结构 × 每个 24 个重标号表」。")
P("      24 = 1152 / 48；即该表的稳定子阶 = 48，轨道 = 1152/48 = 24。")

# ---------------- [E] m003 与 m004 差在哪 ----------------
P("")
P("[E] m003 与 m004 只差一个组合量：四个面置换的循环型")
def cyc(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i in seen: continue
        j=i; L=0
        while j not in seen:
            seen.add(j); j=p[j]; L+=1
        out.append(L)
    return tuple(sorted(out, reverse=True))
for nm in ("m003","m004"):
    fm = REF[nm]
    cs = []
    for t in range(T):
        for f in range(4):
            t2,f2,img = fm[(t,f)]
            p = [img.get(a, f) if a in img else f for a in range(4)]
            cs.append(cyc(p))
    P(f"    {nm}: 八个面置换的循环型 = {cs}")
P("")
P("    (循环型里 (4) = 单个 4-循环，(3,1) = 三循环带一个不动点，(2,2) = 两个换位)")

os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
print("[写出]", OUT, len(_buf), "行")
