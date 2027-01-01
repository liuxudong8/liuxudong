# -*- coding: utf-8 -*-
"""
M7c-75b　96 张可定向 (4,8) 表的同构类规模

M7c-49 §12 留的开口：240 张 H1(|K|)=0 的表未识别。其中 (2,10) 的 144 张已被
「价数 2 禁正体积几何」（M7c-49 §6 的定理）整族排除，(4,8) 的 96 张没有——它们
价数 4/8，四角之和 2π 可行，几何上没被禁。

本段只做规模侦查：96 张在 1152 个重标号下去重后有几个同构类、各自 H1、各自棱类结构。
不求解，先知道要解多少个。
"""

import os
import sys
from itertools import permutations, product
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
_p = os.path.join(HERE, "M7c-48_orbit_stabilizer.py")
exec(open(_p, encoding="utf-8").read().split('P("="*84)')[0])
_q = os.path.join(HERE, "M7c-48_probe_orient.py")
_src = open(_q, encoding="utf-8").read()
exec(_src.split("REF = {nm: decode")[0].split("import snappy")[1])

from math import gcd

EDGES6 = EDGES
TYPE = {}
for e, tp in zip([(0, 2), (1, 3), (1, 2), (0, 3), (0, 1), (2, 3)], [0, 0, 1, 1, 2, 2]):
    TYPE[tuple(sorted(e))] = tp


def edge_class_list(fm):
    euf = UF(6 * T)
    for (t, f), (t2, f2, img) in fm.items():
        if (t, f) > (t2, f2):
            continue
        for a in FACES[f]:
            for b in FACES[f]:
                if a >= b:
                    continue
                euf.u(6 * t + EIDX[(a, b)], 6 * t2 + EIDX[tuple(sorted((img[a], img[b])))])
    d = defaultdict(list)
    for i in range(6 * T):
        d[euf.f(i)].append((i // 6, i % 6))
    return list(d.values())


def germ_signs(fm, cl):
    germs = list(dict.fromkeys(cl))
    ref = germs[0]
    s = {ref: 1}
    stack = [ref]
    while stack:
        (t, e) = stack.pop()
        a, b = EDGES6[e]
        for f in range(4):
            if f == a or f == b:
                continue
            if (t, f) not in fm:
                continue
            t2, f2, img = fm[(t, f)]
            if a not in img or b not in img:
                continue
            e2 = EIDX[tuple(sorted((img[a], img[b])))]
            sgn = 1 if img[a] < img[b] else -1
            tgt = (t2, e2)
            if tgt not in s:
                s[tgt] = s[(t, e)] * sgn
                stack.append(tgt)
            elif s[tgt] != s[(t, e)] * sgn:
                return None
    return s


def h1k(fm, sig):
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
    seen, reps = set(), []
    for (t, f) in sorted(fm.keys()):
        t2, f2, img = fm[(t, f)]
        k = tuple(sorted([(t, f), (t2, f2)]))
        if k in seen:
            continue
        seen.add(k)
        reps.append((t, f))
    if len(reps) != 4:
        return None
    M = [[0] * 2 for _ in range(4)]
    for i, (t, f) in enumerate(reps):
        A = list(FACES[f])
        sgn_face = sig[t] * ((-1) ** f)
        V = A if sgn_face > 0 else A[::-1]
        for j in range(3):
            p, q = V[j], V[(j + 1) % 3]
            g = (t, EIDX[tuple(sorted((p, q)))])
            d = 1 if p < q else -1
            M[i][gidx[g]] += gsign[g] * d
    entries = [abs(x) for r in M for x in r if x != 0]
    d1 = 0
    for x in entries:
        d1 = gcd(d1, x)
    D = 0
    for r1 in range(4):
        for r2 in range(r1 + 1, 4):
            det = M[r1][0] * M[r2][1] - M[r1][1] * M[r2][0]
            D = gcd(D, abs(det))
    return (d1, D)


def canon(fm):
    best = None
    for sg in SIG2:
        for v0 in PERM4:
            for v1 in PERM4:
                k = key(relabel(fm, sg, {0: v0, 1: v1}))
                if best is None or k < best:
                    best = k
    return best


print("=" * 92)
print("M7c-75b  96 张可定向 (4,8) 表的同构类规模")
print("=" * 92)
print("")

slots = [(t, f) for t in range(T) for f in range(4)]
MATCH = list(matchings(slots))
print("[枚举域] 面配对 %d 种 × 面内置换 6^4（只取奇置换）" % len(MATCH))
print("")

raw = []
for mi, mk in enumerate(MATCH):
    for perms in product(list(permutations(range(3))), repeat=4):
        if any(parity(p) > 0 for p in perms):
            continue
        fm, Vc, Ec = build(mk, perms)
        if len(Ec) != T or len(Vc) != 1:
            continue
        val = tuple(sorted(len(c) for c in Ec))
        if val != (4, 8):
            continue
        if not all(link_ok(fm, set(cl)) for cl in Vc):
            continue
        ok, sig = orientable(fm)
        raw.append((mi, perms, fm, Ec, sig, ok))

print("[A] (4,8) 且链接三件套通过的表：%d 条（M7c-49 报 288 条全表，其中 96 可定向）" % len(raw))
ori = [x for x in raw if x[5]]
print("    可定向：%d    不可定向：%d" % (len(ori), len(raw) - len(ori)))
print("")

print("[B] 可定向 96 张按 1152 个重标号去重")
buckets = defaultdict(list)
for mi, perms, fm, Ec, sig, _ in ori:
    c = canon(fm)
    buckets[c].append((mi, perms, fm, Ec, sig))
print("    同构类数：%d    最大类规模：%d    类规模分布：%s"
      % (len(buckets), max(len(v) for v in buckets.values()),
         dict(Counter(len(v) for v in buckets.values()))))
print("")

print("[C] 每个类的 H1(|K|) 与棱类价数结构")
print("  %-4s %-6s %-10s %-12s %s" % ("#", "规模", "H1(|K|)", "价数", "备注"))
rows = []
for i, (c, mem) in enumerate(sorted(buckets.items(), key=lambda kv: -len(kv[1]))):
    mi, perms, fm, Ec, sig = mem[0]
    r = h1k(fm, sig)
    h1s = "0" if (r and r[1] == 1) else (("Z/%d" % r[1]) if r else "?")
    val = tuple(sorted(len(x) for x in Ec))
    rows.append((i, len(mem), h1s, val))
    print("  %-4d %-6d %-10s %-12s mi=%d" % (i, len(mem), h1s, str(val), mi))

print("")
print("=" * 92)
print("读法")
print("=" * 92)
print("  同构类数就是「真正要解胶合方程的对象数」——96 张表可能只对应极少数几何对象，")
print("  若类数很小，下一步（解 ∏Z=1 找正体积解）的成本可以忽略不计。")
print("  H1(|K|)=0 即流形 H1=Z，与 m004 同调相同；但同调相同不能认出（M7c-49 纪律 136）。")
print("  认出要靠几何：解出正体积结构 + 体积 2.0298832 ⟹ m004；解不出正体积 ⟹ 非双曲。")
