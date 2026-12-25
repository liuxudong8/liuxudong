# -*- coding: utf-8 -*-
"""N=121 模数域全流程: φ_H 特征 + 验证①λ(0)=0 ②放大分布 (③绝对标定另用精确域)."""
import math
from math import gcd
from fractions import Fraction as F

N = 121
MOD = 1000000009

def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)

def inv(a, m):
    g, x, _ = egcd(a % m, m)
    assert g == 1, (a, m, g)
    return x % m

def inv_mod(a):
    return pow(a % MOD, MOD - 2, MOD)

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

# ---------- 关系 ----------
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
print("关系商:", d3, "(预期 23)")

# ---------- 模数域 class_coords / reduce ----------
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

def class_coords(v, ech, free):
    rw = reduce_v(v, ech)
    return [rw[f] for f in free]

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) % MOD for i in range(len(M))]

# ---------- 算子在模数域 ----------
def sigma_matrix():
    M = [[0] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        M[idx[norm121(-c, d)]][i] = 1
    return M

def heilbronn_cremona(p):
    if p == 2:
        return [[1, 0, 0, 2], [2, 0, 0, 1], [2, 1, 0, 1], [1, 0, 1, 2]]
    L = [[1, 0, 0, p]]
    for r in range(-(p // 2), p // 2 + 1):
        x1, x2, y1, y2 = p, -r, 0, 1
        a, b = -p, r
        L.append([x1, x2, y1, y2])
        while b:
            q = int(math.copysign(math.floor(abs(a / b) + 0.5), a / b))
            c = a - b * q
            a, b = -b, c
            x3 = q * x2 - x1
            x1, x2 = x2, x3
            y3 = q * y2 - y1
            y1, y2 = y2, y3
            L.append([x1, x2, y1, y2])
    return L

def hecke_matrix(p):
    M = [[0] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        col = [0] * n
        for h in heilbronn_cremona(p):
            a, b, cc, dd = h
            u = c * a + d * cc
            v = c * b + d * dd
            col[idx[norm121(u, v)]] += 1
        for k in range(n):
            M[k][i] = col[k]
    return M

def T_free3(p):
    Hp = hecke_matrix(p)
    return [[class_coords(matvec(Hp, [1 if j == l else 0 for j in range(n)]), ech3, free3)[k]
             if False else class_coords(matvec(Hp, [1 if j == l else 0 for j in range(n)]), ech3, free3)[k]
             for l in range(d3)] for k in range(d3)]

def T_free3v(p):
    Hp = hecke_matrix(p)
    cols = []
    for l in range(d3):
        e = [0] * n
        e[free3[l]] = 1   # basis3[l] 在模数域 = 单位向量 e_{free3[l]} (自由列基)
        cols.append(class_coords(matvec(Hp, e), ech3, free3))
    return [[cols[l][k] for l in range(d3)] for k in range(d3)]

S = sigma_matrix()
def S_free3():
    cols = []
    for l in range(d3):
        e = [0] * n
        e[free3[l]] = 1
        cols.append(class_coords(matvec(S, e), ech3, free3))
    return [[cols[l][k] for l in range(d3)] for k in range(d3)]

T2 = T_free3v(2); T3 = T_free3v(3)
print("T₂_free3[0][:4]:", T2[0][:4], " T₃_free3[0][:4]:", T3[0][:4])

S3 = S_free3()
S3sq = [[sum(S3[i][k] * S3[k][j] for k in range(d3)) % MOD for j in range(d3)] for i in range(d3)]
ok = all(S3sq[i][j] == (1 if i == j else 0) for i in range(d3) for j in range(d3))
print("σ_free3² = I (mod P)?", ok)

# ---------- φ_H: (a₂=0, a₃=−1, a₅=−3, a₇=0) 联合特征 + σ⁺ 剪裁 ----------
AP = {2: 0, 3: -1, 5: -3, 7: 0}
rows_phi = []
for p, a in AP.items():
    Tt = [[T_free3v(p)[j][i] for j in range(d3)] for i in range(d3)]
    M = [[(Tt[i][j] - (a if i == j else 0)) % MOD for j in range(d3)] for i in range(d3)]
    rows_phi.extend(M)
# σ⁺: (S3^t − I)·φ = 0
St = [[S3[j][i] for j in range(d3)] for i in range(d3)]
rows_phi.extend([[ (St[i][j] - (1 if i == j else 0)) % MOD for j in range(d3)] for i in range(d3)])
ech_phi = gauss_mod(rows_phi, MOD)
piv_phi = []
for row in ech_phi:
    for c in range(d3):
        if row[c] != 0:
            piv_phi.append(c); break
free_phi = [c for c in range(d3) if c not in set(piv_phi)]
print("φ_H 特征空间维数:", len(free_phi))
if len(free_phi) != 1:
    print("!! 非 1 维")
    raise SystemExit(1)
fv = free_phi[0]
phi = [0] * d3
phi[fv] = 1
for row in reversed(ech_phi):
    p = None
    for cc in range(d3):
        if row[cc] != 0:
            p = cc; break
    if p is None or p == fv:
        continue
    s = sum(row[j] * phi[j] for j in range(d3)) % MOD
    phi[p] = (-s * inv_mod(row[p])) % MOD
print("φ_H =", phi[:8], "...")

# σ⁺
sphi = matvec([[S3[j][i] for j in range(d3)] for i in range(d3)], phi)
print("σ⁺ (S3^t·φ=φ?):", all(sphi[k] == phi[k] for k in range(d3)))

# ---------- 链展开 (模数域) ----------
def expand0(r):
    coords = [0] * n
    if r is None:
        coords[idx[norm121(0, 1)]] = 1
        return coords
    fl = r.numerator // r.denominator
    if fl != 0:
        coords[idx[norm121(1, 1)]] = fl % MOD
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
        coords[idx[norm121(int(qj), int(q_jm1))]] = (coords[idx[norm121(int(qj), int(q_jm1))]] + sign) % MOD
        sign = -sign
        q_jm2, q_jm1 = q_jm1, qj
    return coords

def w3(r):
    return class_coords(expand0(r), ech3, free3)

def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % MOD

lam0 = dot(phi, w3(F(0)))
print("\n① λ(0) mod P =", lam0, "(应 0)")

pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 5), F(1, 7), F(2, 3), F(5, 6), F(3, 4)]
db = 0
for p, a in [(2, 0), (3, -1)]:
    Cp = sum(dot(phi, w3(F(m) / p)) for m in range(p)) % MOD   # Σ_m λ({0,m/p})
    print("p=%d: C_p = Σ_m λ(m/p) mod P = %d" % (p, Cp))
    for r in pts:
        lhs = (a * dot(phi, w3(r))) % MOD
        rhs = (dot(phi, w3(p * r)) + sum(dot(phi, w3((r + F(m)) / p)) for m in range(p))) % MOD
        d0 = (lhs - rhs) % MOD
        d1 = (lhs - rhs + Cp) % MOD   # 修正项版本
        mark = "   "
        if d0 != 0:
            db += 1; mark = "FAIL"
        print("  p=%d r=%s %s lhs=%d rhs=%d Δ=%d  Δ+Cp=%d" % (p, r, mark, lhs, rhs, d0, d1))
print("② 放大分布失败 (mod P):", db, "/", 2 * len(pts))

l17 = dot(phi, w3(F(1, 7)))
print("③ λ_raw(1/7) mod P =", l17, " (锚 M(1/7)=1/2 → s ≡", (inv_mod(2) * inv_mod(l17)) % MOD if l17 else "∞", ")")
