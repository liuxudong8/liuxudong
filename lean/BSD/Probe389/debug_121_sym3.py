# -*- coding: utf-8 -*-
"""N=121 v3: Δ 是否 ∈ 边界像空间? φ_H 是否 annihilate 边界像 (纯 H₁ 泛函)?"""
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

# ---------- 边界像子空间 B ⊂ M̂ (23 维) ----------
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
cls_rows = [[0] * n for _ in range(len(cusp_reps))]
for i, (c, d) in enumerate(gens):
    a, b = lift_ab(c, d)
    cls_rows[class_id(a, c)][i] += 1
    cls_rows[class_id(b, d)][i] -= 1
print("尖点类:", len(cusp_reps))

# 边界像在 M̂ 上的类坐标 (11 个 23 维向量)
B_rows = [cc(r) for r in cls_rows]
echB = gauss_mod(B_rows, MOD)
print("B 子空间维数:", len(echB), "(预期 11)")

def in_span(v, echB):
    """v ∈ span(echB)? 联合秩判定."""
    test = [list(x) for x in echB] + [list(v)]
    return len(gauss_mod(test, MOD)) == len(echB)

# ---------- 链/Hecke/Δ ----------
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

def sigma_matrix():
    M = [[0] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        M[idx[norm121(-c, d)]][i] = 1
    return M

def hecke_matrix(p):
    M = [[0] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        col = [0] * n
        for h in heilbronn_cremona(p):
            a, b, cc2, dd = h
            u = c * a + d * cc2
            v = c * b + d * dd
            col[idx[norm121(u, v)]] += 1
        for k in range(n):
            M[k][i] = col[k]
    return M

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % MOD for i in range(len(M))]

def T_free3v(p):
    Hp = hecke_matrix(p)
    cols = []
    for l in range(d3):
        e = [0] * n
        e[free3[l]] = 1
        cols.append(cc(matvec(Hp, e)))
    return [[cols[l][k] for l in range(d3)] for k in range(d3)]

S = sigma_matrix()
def S_free3():
    cols = []
    for l in range(d3):
        e = [0] * n
        e[free3[l]] = 1
        cols.append(cc(matvec(S, e)))
    return [[cols[l][k] for l in range(d3)] for k in range(d3)]

S3 = S_free3()
AP = {2: 0, 3: -1, 5: -3, 7: 0}
rows_phi = []
for p, a in AP.items():
    Tt = [[T_free3v(p)[j][i] for j in range(d3)] for i in range(d3)]
    M = [[(Tt[i][j] - (a if i == j else 0)) % MOD for j in range(d3)] for i in range(d3)]
    rows_phi.extend(M)
St = [[S3[j][i] for j in range(d3)] for i in range(d3)]
rows_phi.extend([[(St[i][j] - (1 if i == j else 0)) % MOD for j in range(d3)] for i in range(d3)])
ech_phi = gauss_mod(rows_phi, MOD)
piv_phi = []
for row in ech_phi:
    for c in range(d3):
        if row[c] != 0:
            piv_phi.append(c); break
free_phi = [c for c in range(d3) if c not in set(piv_phi)]
assert len(free_phi) == 1
fv = free_phi[0]
phi = [0] * d3
phi[fv] = 1
for row in reversed(ech_phi):
    p = None
    for cc2 in range(d3):
        if row[cc2] != 0:
            p = cc2; break
    if p is None or p == fv:
        continue
    s = sum(row[j] * phi[j] for j in range(d3)) % MOD
    phi[p] = (-s * pow(row[p], MOD - 2, MOD)) % MOD

# φ_H 与边界像 B 的配对 (φ·b 对所有 B 基): φ 是 H₁* ⟺ annihilate B?
pairs = [sum(phi[k] * echB_row[k] for k in range(d3)) % MOD for echB_row in echB]
print("φ_H·(B 基) 配对:", pairs, " 全 0 = φ 纯 H₁ 泛函:", all(x == 0 for x in pairs))

def analyze(r, p):
    print("\n===== r=%s, p=%d =====" % (r, p))
    chain_r = expand0(r)
    T = hecke_chain(p, chain_r)
    D = expand0(p * r)
    for m in range(p):
        D = [D[i] + expand0((r + F(m)) / p)[i] for i in range(n)]
    Delta = [T[i] - D[i] for i in range(n)]
    cDl = cc(Delta)
    print("Δ 类坐标非零:", [(free3[k], cDl[k]) for k in range(d3) if cDl[k] != 0][:10])
    print("Δ ∈ span(B 边界像)?", in_span(cDl, echB))

analyze(F(1, 7), 3)
analyze(F(5, 6), 3)
