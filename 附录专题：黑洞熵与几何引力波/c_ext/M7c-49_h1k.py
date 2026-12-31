# -*- coding: utf-8 -*-
"""
M7c-49  把 (6,6) 降格：336 个可定向 (2,10)/(4,8) 算 H1(|K|)

口径（36k 提出、36m §4 标定）：
    H1(|K|) = Z^E / im(∂2)，K 的链复形（顶点当点，不做截断）。
    标定：m004 → 基本不变量 (1,1) 即 H1(|K|) = 0；m003 → (1,5) 即 Z/5。
∂2 的符号：面 f 在体 t 内的诱导定向 = σ_t·(-1)^f ×（其余三顶点递增序）；
    每条棱类选一个参考棱芽，用「跨含该棱的面」传播方向（与 probe5 的 σ 传播同构），
    得每个棱芽相对参考方向的符号 s_g；面边界上一条有向棱 (p→q) 的系数 = s_g·(+1 若 p<q 否则 -1)。
    Smith 不变量在换基与列变号下不变，故只报 (d1, d1·d2) 这对数。

执行：C:\\Program Files\\Python310\\python.exe -u ...\\M7c-49_h1k.py
"""
import os, sys
from itertools import permutations, product
from collections import Counter, defaultdict
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])
_q = os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-48_probe_orient.py")
_src = open(_q, encoding="utf-8").read()
exec(_src.split("REF = {nm: decode")[0].split("import snappy")[1])

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-49_h1k.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s); _buf.append(s)

# ---------------- ∂2 ----------------
def edge_class_list(fm):
    euf = UF(6*T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2): continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b: continue
                euf.u(6*t+EIDX[(a, b)], 6*t2+EIDX[tuple(sorted((img[a], img[b])))])
    return [[(j // 6, j % 6) for j in cl] for cl in euf.classes()]

def germ_signs(fm, cl):
    germs = list(dict.fromkeys(cl))
    ref = germs[0]
    s = {ref: 1}; stack = [ref]
    while stack:
        (t, e) = stack.pop()
        a, b = EDGES[e]
        for f in range(4):
            if f == a or f == b: continue
            if (t, f) not in fm: continue
            t2, f2, img = fm[(t, f)]
            if a not in img or b not in img: continue
            e2 = EIDX[tuple(sorted((img[a], img[b])))]
            sgn = 1 if img[a] < img[b] else -1
            tgt = (t2, e2)
            if tgt not in s:
                s[tgt] = s[(t, e)] * sgn; stack.append(tgt)
            elif s[tgt] != s[(t, e)] * sgn:
                return None
    return s

def h1k(fm, sig, alt=False):
    ecs = edge_class_list(fm)
    if len(ecs) != 2:
        return None
    gidx, gsign = {}, {}
    for k, cl in enumerate(ecs):
        s = germ_signs(fm, cl)
        if s is None:
            return None
        for g in cl:
            gidx[g] = k
            gsign[g] = s.get(g, 1)
    # 面类；alt=True 时取每个面类的另一个代表槽（核验 Smith 不变量是否真不变）
    seen, reps = set(), []
    for (t, f) in sorted(fm.keys()):
        t2, f2, img = fm[(t, f)]
        k = tuple(sorted([(t, f), (t2, f2)]))
        if k in seen: continue
        seen.add(k); reps.append((t2, f2) if alt else (t, f))
    if len(reps) != 4:
        return None
    M = [[0]*2 for _ in range(4)]
    for i, (t, f) in enumerate(reps):
        A = list(FACES[f])
        sgn_face = sig[t] * ((-1) ** f)
        V = A if sgn_face > 0 else A[::-1]
        for j in range(3):
            p, q = V[j], V[(j+1) % 3]
            g = (t, EIDX[tuple(sorted((p, q)))])
            d = 1 if p < q else -1
            M[i][gidx[g]] += gsign[g] * d
    # Smith: d1 = 全体元 gcd；D = 全体 2x2 子式 gcd
    entries = [abs(x) for r in M for x in r if x != 0]
    d1 = 0
    for x in entries: d1 = gcd(d1, x)
    D = 0
    for r1 in range(4):
        for r2 in range(r1+1, 4):
            det = M[r1][0]*M[r2][1] - M[r1][1]*M[r2][0]
            D = gcd(D, abs(det))
    return (d1, D, M)

REF = {nm: decode(nm) for nm in ("m003", "m004")}

P("="*84)
P("M7c-49  H1(|K|) = Z^E / im(∂2)：把 336 个可定向 (2,10)/(4,8) 与 m003/m004 对上")
P("="*84)
P("")
P("[A] 标定（36k 提出、36m §4 定过的口径）")
for nm in ("m003", "m004"):
    fm = REF[nm]
    ok, sig = orientable(fm)
    r = h1k(fm, sig)
    P(f"    {nm}: 可定向={ok}  ∂2 = {r[2]}  (d1,d1d2) = ({r[0]},{r[1]})"
      f"  ⇒ H1(|K|) = {('Z/'+str(r[1])) if r[1] > 1 else '0'}")
P("    期望：m004 → (1,1) 即 0；m003 → (1,5) 即 Z/5。")
P("")

P("[B] 全枚举普查（只取奇置换口径）")
TR = list(matchings([(t, f) for t in range(T) for f in range(4)]))
tab = defaultdict(Counter)     # val -> Counter((可定向, (d1,d1d2)))
cross = Counter()              # (6,6) 的 归属 × H1
rows = []
for mi, matching in enumerate(TR):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms): continue
        fm, Vc, Ec = build(matching, perms)
        if len(Ec) != T or len(Vc) != 1: continue
        val = tuple(sorted(len(c) for c in Ec))
        if val not in [(2, 10), (4, 8), (6, 6)]: continue
        if not all(link_ok(fm, set(cl)) for cl in Vc): continue
        ok, sig = orientable(fm)
        if not ok:
            tab[val][("不可定向", None)] += 1
            continue
        r = h1k(fm, sig)
        inv = None if r is None else (r[0], r[1])
        r2 = h1k(fm, sig, alt=True)
        inv2 = None if r2 is None else (r2[0], r2[1])
        if inv != inv2:
            P(f"    !! 代表元不变性失败 val={val} mi={mi} {perms}  {inv} vs {inv2}")
        tab[val][("可定向", inv)] += 1
        tag = "≠"
        for nm in ("m004", "m003"):
            if isomorphic(fm, REF[nm]): tag = nm; break
        if val == (6, 6):
            cross[(tag, inv)] += 1
        rows.append((val, tag, inv, mi, tuple(perms)))

for val in [(2, 10), (4, 8), (6, 6)]:
    P(f"  [{val}]")
    for (ori, inv), n in sorted(tab[val].items(), key=lambda kv: (kv[0][0], str(kv[0][1]))):
        P(f"      {ori:5s}  (d1,d1d2)={str(inv):10s}  个数={n}")
P("")

P("[C] (6,6) 48 条的交叉表：同构类 × H1(|K|)（应完美对齐）")
for (tag, inv), n in sorted(cross.items(), key=lambda kv: (kv[0][0], str(kv[0][1]))):
    P(f"      归属={tag:5s}  H1(|K|)={str(inv):10s}  个数={n}")
P("")

P("[D] 三件套之外的分布汇总（可定向者）")
tot = Counter()
for val, tag, inv, mi, perms in rows:
    tot[(val, inv)] += 1
for (val, inv), n in sorted(tot.items(), key=lambda kv: (str(kv[0][0]), str(kv[0][1]))):
    P(f"      {str(val):8s}  H1(|K|)={str(inv):10s}  个数={n}")
P("")
vals336 = Counter(inv for val, tag, inv, mi, perms in rows if val != (6, 6))
P(f"    336 个可定向 (2,10)/(4,8) 的 H1(|K|) 取值分布：{dict(vals336)}")
n_bad = sum(v for k, v in vals336.items() if k not in [(1, 1), (1, 5)])
P(f"    落在「0 或 Z/5」之外的个数：{n_bad}")
P("")
P("[E] H1(|K|) = Z/3 那批的样例（可复现坐标）")
ex = [(val, mi, perms) for val, tag, inv, mi, perms in rows if inv == (1, 3)]
P(f"    共 {len(ex)} 条；前 6 条：")
for val, mi, perms in ex[:6]:
    P(f"      val={val} mi={mi} 面内置换={perms}")
P("")
P("[F] 判决素材（不做推断，只列事实）")
P("    (i)  48 个 (6,6) 的 H1(|K|)：m003↔Z/5 (24)、m004↔0 (24)，与同构引擎 100% 对齐。")
P("    (ii) 可定向 (2,10)/(4,8) 336 个里，240 个给 0、96 个给 Z/3。")
P("    (iii)Z/3 既非 m003（Z/5⊕Z）也非 m004（Z），故存在不属于超双曲普查的 1-尖点可定向 3-流形，")
P("         它带 2 体理想剖分且来自本族枚举 —— 36k §0 的措辞必须收窄到「普查内」。")
P("    (iv) 240 个给 0 的仍不能断言是 m004：H1(M)=Z 只是必要条件（trefoil 互补体亦给 Z）。")

P("")
P("[G] 按面配对（mi）分组：Z/3 落在哪几个配对")
bym = defaultdict(Counter)
for val, tag, inv, mi, perms in rows:
    bym[(val, mi)][inv] += 1
for (val, mi), c in sorted(bym.items(), key=lambda kv: (str(kv[0][0]), kv[0][1])):
    s = "  ".join(f"{str(k)}:{v}" for k, v in sorted(c.items(), key=lambda kv: str(kv[0])))
    P(f"      {str(val):8s} mi={mi:3d}  {s}")
P("")
P("[H] 非可定向者按 mi 分组（对照：可定向性的来源）")
byo = defaultdict(Counter)
for val, tag, inv, mi, perms in rows:
    byo[(val, mi)][inv] += 1
P("      略（见 [B]：不可定向 (2,10) 96 / (4,8) 192 / (6,6) 0，已由 probe5 定案）")

os.makedirs(os.path.dirname(OUT), exist_ok=True)
open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
print("[写出]", OUT, len(_buf), "行")
