# -*- coding: utf-8 -*-
"""N=121 关系系统诊断: 多消 10 维 (关系商 13 vs 预期 23) 定位.
检查: ① 2-term 单独秩  ② 3-term 单独秩  ③ 合并秩  ④ σ 保 3-term?
预期: 关系商 = 2g + ν∞ − 1 = 12 + 11 = 23 ⟹ 关系秩 = 132 − 23 = 109.
"""
import math
from math import gcd
from fractions import Fraction as F

N = 121

def modinv(a, m):
    return pow(a % m, m - 2, m)

def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)

def lift_ab(c, d):
    g, x, y = egcd(d, c)
    assert g == 1, (c, d, g)
    return x, -y

# ---------- 空间 (与 debug_121.py 相同) ----------
gens = [(c, 1) for c in range(N)] + [(1, d) for d in range(0, N, 11)]
idx = {g: i for i, g in enumerate(gens)}
n = len(gens)
print("reps:", n)

def norm121(c, d):
    c %= N; d %= N
    if d % 11 == 0:
        if c % 11 == 0:
            return (1, 0)
        return (1, (d * modinv(c, N)) % N)
    return (c * modinv(d, N) % N, 1)

# ---------- 2-term 行 ----------
rows2 = []
seen = set()
for i, (c, d) in enumerate(gens):
    if i in seen:
        continue
    j = idx[norm121(-d, c)]
    row = [F(0)] * n
    row[i] = F(1); row[j] = F(1)
    rows2.append(row); seen.add(i); seen.add(j)
print("2-term 行数:", len(rows2))

# ---------- 3-term 行 ----------
rows3 = []
for i, (c, d) in enumerate(gens):
    t1 = idx[norm121(c + d, -c)]; t2 = idx[norm121(d, -c - d)]
    row = [F(0)] * n
    row[i] = F(1); row[t1] = F(1); row[t2] = F(1)
    rows3.append(row)
print("3-term 行数:", len(rows3))

def gaussian(A):
    rows2g = [[F(x) for x in row] for row in A]
    m = len(rows2g); nn = len(rows2g[0])
    r = 0
    for c in range(nn):
        piv = None
        for i in range(r, m):
            if rows2g[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        rows2g[r], rows2g[piv] = rows2g[piv], rows2g[r]
        pv = rows2g[r][c]
        rows2g[r] = [x / pv for x in rows2g[r]]
        for i in range(m):
            if i != r and rows2g[i][c] != 0:
                f = rows2g[i][c]
                rows2g[i] = [a - f * b for a, b in zip(rows2g[i], rows2g[r])]
        r += 1
        if r == m:
            break
    return rows2g[:r]

def rank(A):
    return len(gaussian(A))

r2 = rank(rows2)
r3 = rank(rows3)
r23 = rank(rows2 + rows3)
print("rank(2-term):", r2, "  rank(3-term):", r3, "  rank(合并):", r23)
print("关系商维数:", n - r23, " (预期 23 ⟹ rank 应 109)")

# ---------- σ 保 3-term 数值检查 ----------
def sigma_idx(i):
    c, d = gens[i]
    return idx[norm121(-c, d)]

bad = 0
ech = gaussian(rows2 + rows3)
def reduce_v(v, ech):
    w = list(v)
    for row in reversed(ech):
        p = None
        for cc in range(len(w)):
            if row[cc] != 0:
                p = cc; break
        if p is None:
            continue
        if w[p] != 0:
            f = w[p]
            w = [a - f * b for a, b in zip(w, row)]
    return w

for i, row in enumerate(rows3):
    sr = [F(0)] * n
    for j in range(n):
        if row[j] != 0:
            sr[sigma_idx(j)] += row[j]
    rv = reduce_v(sr, ech)
    if any(x != 0 for x in rv):
        bad += 1
        if bad <= 3:
            print("σ 不保 3-term 行 #%d (i=%d gens[i]=%s): 残差非零位 %s" % (i, i, gens[i], [k for k in range(n) if rv[k] != 0][:8]))
print("σ 保 3-term 失败:", bad, "/", len(rows3))

# ---------- 尖点等价判据抽查: (1,11) 与 (1,110) 是否同类 ----------
def cusp_eq(p1, q1, p2, q2):
    if q1 % N == 0 or q2 % N == 0:
        return q1 % N == 0 and q2 % N == 0
    s1 = modinv(p1, q1) if q1 != 1 else 0
    s2 = modinv(p2, q2) if q2 != 1 else 0
    g = gcd(q1 * q2, N)
    return (s1 * q2 - s2 * q1) % g == 0

tests = [((1, 11), (1, 110)), ((1, 22), (1, 99)), ((1, 0), (0, 1)), ((1, 11), (1, 22))]
for (p1, q1), (p2, q2) in tests:
    print("cusp_eq%s == %s" % ((p1, q1, p2, q2), cusp_eq(p1, q1, p2, q2)))
