# -*- coding: utf-8 -*-
"""N=121 快速秩验证 (模素数消元, 秩与特征无关)."""
from math import gcd

N = 121
MOD = 1000000007

def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)

def inv(a, m):
    g, x, _ = egcd(a % m, m)
    assert g == 1, (a, m, g)
    return x % m

def lift_ab(c, d):
    g, x, y = egcd(d, c)
    assert g == 1, (c, d, g)
    return x, -y

gens = [(c, 1) for c in range(N)] + [(1, d) for d in range(0, N, 11)]
idx = {g: i for i, g in enumerate(gens)}
n = len(gens)

def norm121(c, d):
    c %= N; d %= N
    if d % 11 == 0:
        if c % 11 == 0:
            return (1, 0)
        return (1, (d * inv(c, N)) % N)
    return (c * inv(d, N) % N, 1)

# ---------- 关系行 (整数系数, 模 MOD) ----------
rows = []
seen = set()
for i, (c, d) in enumerate(gens):
    if i in seen:
        continue
    j = idx[norm121(-d, c)]
    row = [0] * n
    row[i] = 1; row[j] = 1
    rows.append(row); seen.add(i); seen.add(j)
rows3 = []
for i, (c, d) in enumerate(gens):
    t1 = idx[norm121(c + d, -c)]; t2 = idx[norm121(d, -c - d)]
    row = [0] * n
    row[i] = 1; row[t1] = 1; row[t2] = 1
    rows3.append(row)
print("2-term:", len(rows), " 3-term:", len(rows3))

def gauss_mod(A, mod):
    rw = [[x % mod for x in row] for row in A]
    m = len(rw); nn = len(rw[0])
    r = 0
    for cc in range(nn):
        piv = None
        for i in range(r, m):
            if rw[i][cc] % mod != 0:
                piv = i; break
        if piv is None:
            continue
        rw[r], rw[piv] = rw[piv], rw[r]
        pv = rw[r][cc] % mod
        pvi = pow(pv, mod - 2, mod)
        rw[r] = [(x * pvi) % mod for x in rw[r]]
        for i in range(m):
            if i != r and rw[i][cc] % mod != 0:
                f = rw[i][cc] % mod
                rw[i] = [(a - f * b) % mod for a, b in zip(rw[i], rw[r])]
        r += 1
        if r == m:
            break
    return r

r23 = gauss_mod(rows + rows3, MOD)
print("关系秩:", r23, "  关系商:", n - r23, "(预期 23)")

# 尖点
def cusp_eq(p1, q1, p2, q2):
    if q1 % N == 0 or q2 % N == 0:
        return q1 % N == 0 and q2 % N == 0
    s1 = inv(p1, q1) if q1 != 1 else 0
    s2 = inv(p2, q2) if q2 != 1 else 0
    g = gcd(q1 * q2, N)
    return (s1 * q2 - s2 * q1) % g == 0

cusp_reps = []
def class_id(p, q):
    for i0, (p0, q0) in enumerate(cusp_reps):
        if cusp_eq(p, q, p0, q0):
            return i0
    cusp_reps.append((p, q))
    return len(cusp_reps) - 1

for (c, d) in gens:
    a, b = lift_ab(c, d)
    class_id(a, c); class_id(b, d)
print("尖点类:", len(cusp_reps), "(预期 12)")

cls_rows = [[0] * n for _ in range(len(cusp_reps))]
for i, (c, d) in enumerate(gens):
    a, b = lift_ab(c, d)
    cls_rows[class_id(a, c)][i] += 1
    cls_rows[class_id(b, d)][i] -= 1
print("边界行秩:", gauss_mod(cls_rows, MOD), "(预期 11)")

rall = gauss_mod(rows + rows3 + cls_rows, MOD)
print("关系+边界总秩:", rall, "  ker(δ):", n - rall, "(预期 12 = 2g)")
