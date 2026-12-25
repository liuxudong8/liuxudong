# -*- coding: utf-8 -*-
"""N=121: 2-term 配对对合性诊断 — 找 rank(2-term)=79≠66 的根源."""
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

def egcd_inv(a, m):
    g, x, _ = egcd(a % m, m)
    assert g == 1, (a, m, g)
    return x % m

gens = [(c, 1) for c in range(N)] + [(1, d) for d in range(0, N, 11)]
idx = {g: i for i, g in enumerate(gens)}
n = len(gens)

def norm121(c, d):
    c %= N; d %= N
    if d % 11 == 0:
        if c % 11 == 0:
            return (1, 0)
        return (1, (d * egcd_inv(c, N)) % N)   # 用真逆 (egcd), 修 Fermat 逆
    return (c * egcd_inv(d, N) % N, 1)

fails = []
selfp = []
for i, (c, d) in enumerate(gens):
    j = idx[norm121(-d, c)]
    if j == i:
        selfp.append((i, (c, d)))
        continue
    cj, dj = gens[j]
    k = idx[norm121(-dj, cj)]
    if k != i:
        fails.append((i, (c, d), j, (cj, dj), k))

print("自配 (j==i):", len(selfp), selfp[:5])
print("非对合 (k!=i):", len(fails))
for f in fails[:15]:
    print("  FAIL i=%d %s -> j=%d %s -> back=%d" % f)

# 用真逆后的 2-term 行数与秩
rows = []
seen = set()
for i, (c, d) in enumerate(gens):
    if i in seen:
        continue
    j = idx[norm121(-d, c)]
    row = [F(0)] * n
    row[i] = F(1); row[j] = F(1)
    rows.append(row); seen.add(i); seen.add(j)
print("2-term 行数 (真逆):", len(rows))

def gaussian(A):
    rw = [[F(x) for x in row] for row in A]
    m = len(rw); nn = len(rw[0])
    r = 0
    for cc in range(nn):
        piv = None
        for i in range(r, m):
            if rw[i][cc] != 0:
                piv = i; break
        if piv is None:
            continue
        rw[r], rw[piv] = rw[piv], rw[r]
        pv = rw[r][cc]
        rw[r] = [x / pv for x in rw[r]]
        for i in range(m):
            if i != r and rw[i][cc] != 0:
                f = rw[i][cc]
                rw[i] = [a - f * b for a, b in zip(rw[i], rw[r])]
        r += 1
        if r == m:
            break
    return rw[:r]

print("rank(2-term) (真逆):", len(gaussian(rows)))
