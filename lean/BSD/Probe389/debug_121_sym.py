# -*- coding: utf-8 -*-
"""N=121 挂点符号级诊断: T_p·{0,r} (Hecke 链) vs 分布链, 逐符号定位 Δ 结构.
严格推导: T_p·{0,r} = {0,pr} + Σ_m {(m/p),(r+m)/p}
                 = {0,pr} + Σ_m {0,(r+m)/p} − Σ_m {0,m/p}   (同调层)
分布恒等式用: D_chain = {0,pr} + Σ_m {0,(r+m)/p} (缺 −Σ_m {0,m/p})
本脚本: ① Δ = T_chain − D_chain 的符号结构  ② Δ vs −Σ_m expand0(m/p)  ③ Δ 类坐标.
"""
import math
from math import gcd
from fractions import Fraction as F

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

# ---------- 关系 (2-term 66 + 3-term 132) ----------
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
rels = rows + rows3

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
    return rw[:r]

ech3 = gauss_mod(rels, MOD)
pivots = []
for row in ech3:
    for c in range(n):
        if row[c] != 0:
            pivots.append(c); break
free3 = [c for c in range(n) if c not in set(pivots)]
d3 = len(free3)
print("关系商:", d3, " free3:", free3)

def reduce_v(v, ech):
    w = [x % MOD for x in v]
    for row in reversed(ech):
        p = None
        for cc in range(len(w)):
            if row[cc] != 0:
                p = cc; break
        if p is None:
            continue
        if w[p] % MOD != 0:
            f = w[p] % MOD
            w = [(a - f * b) % MOD for a, b in zip(w, row)]
    return w

def cc(v):
    rw = reduce_v(v, ech3)
    return [rw[f] for f in free3]

# ---------- 链展开 (符号级, 整数坐标) ----------
def expand0(r):
    coords = [0] * n
    if r is None:
        coords[idx[norm121(0, 1)]] += 1
        return coords
    fl = r.numerator // r.denominator
    if fl != 0:
        coords[idx[norm121(1, 1)]] += fl
    rp = r - fl
    if rp == 0:
        return coords
    u, v = rp.numerator, rp.denominator
    terms = []
    while v != 0:
        qk = u // v
        terms.append(qk)
        u, v = v, u - qk * v
    q_jm2, q_jm1 = F(0), F(1)
    sign = 1
    for j in range(1, len(terms)):
        ai = terms[j]
        qj = ai * q_jm1 + q_jm2
        coords[idx[norm121(int(qj), int(q_jm1))]] += sign
        sign = -sign
        q_jm2, q_jm1 = q_jm1, qj
    return coords

# ---------- Hecke ----------
def roundf(x):
    return int(math.copysign(math.floor(abs(x) + 0.5), x))

def heilbronn_cremona(p):
    if p == 2:
        return [[1, 0, 0, 2], [2, 0, 0, 1], [2, 1, 0, 1], [1, 0, 1, 2]]
    L = [[1, 0, 0, p]]
    for r in range(-(p // 2), p // 2 + 1):
        x1, x2, y1, y2 = p, -r, 0, 1
        a, b = -p, r
        L.append([x1, x2, y1, y2])
        while b:
            q = roundf(a / b)
            c = a - b * q
            a, b = -b, c
            x3 = q * x2 - x1
            x1, x2 = x2, x3
            y3 = q * y2 - y1
            y1, y2 = y2, y3
            L.append([x1, x2, y1, y2])
    return L

def hecke_chain(p, chain):
    """Hecke 直接作用在符号链上: 每个符号 (c:d) ↦ Σ_{M∈R_p} (c:d)M."""
    out = [0] * n
    for i, coeff in enumerate(chain):
        if coeff == 0:
            continue
        c, d = gens[i]
        for h in heilbronn_cremona(p):
            a, b, cc2, dd = h
            u = c * a + d * cc2
            v = c * b + d * dd
            out[idx[norm121(u, v)]] += coeff
    return out

def nonzero(v, label, k=12):
    nz = [(gens[i], v[i]) for i in range(n) if v[i] != 0]
    print("%s 非零位 %d:" % (label, len(nz)), nz[:k])

def analyze(r, p):
    print("\n===== r=%s, p=%d =====" % (r, p))
    chain_r = expand0(r)
    T = hecke_chain(p, chain_r)
    D = expand0(p * r)
    for m in range(p):
        D = [D[i] + expand0((r + F(m)) / p)[i] for i in range(n)]
    Delta = [T[i] - D[i] for i in range(n)]
    S = [0] * n
    for m in range(p):
        S = [S[i] + expand0(F(m) / p)[i] for i in range(n)]
    Tmd = [T[i] - D[i] + S[i] for i in range(n)]   # Δ + Σ_m expand0(m/p)
    nonzero(chain_r, "chain_r", 8)
    nonzero(T, "T_chain", 12)
    nonzero(D, "D_chain", 12)
    nonzero(Delta, "Δ = T−D", 14)
    nonzero(S, "S = Σ_m expand0(m/p)", 10)
    nonzero(Tmd, "Δ + S (应 0 若严格推导成立)", 10)
    cT = cc(T); cD = cc(D); cDl = cc(Delta)
    print("cc(T) 非零:", [(free3[k], cT[k]) for k in range(d3) if cT[k] != 0][:8])
    print("cc(D) 非零:", [(free3[k], cD[k]) for k in range(d3) if cD[k] != 0][:8])
    print("cc(Δ) 非零:", [(free3[k], cDl[k]) for k in range(d3) if cDl[k] != 0][:8])

analyze(F(1, 7), 3)
analyze(F(5, 6), 3)
