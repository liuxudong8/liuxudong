# -*- coding: utf-8 -*-
"""N=121 全修复版 (egcd 真逆): 验证关系商=23、ker=12、φ_H 存在、验证①②③."""
from math import gcd
from fractions import Fraction as F

N = 121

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

# ---------- 关系 ----------
rows = []
seen = set()
for i, (c, d) in enumerate(gens):
    if i in seen:
        continue
    j = idx[norm121(-d, c)]
    row = [F(0)] * n
    row[i] = F(1); row[j] = F(1)
    rows.append(row); seen.add(i); seen.add(j)
rows3 = []
for i, (c, d) in enumerate(gens):
    t1 = idx[norm121(c + d, -c)]; t2 = idx[norm121(d, -c - d)]
    row = [F(0)] * n
    row[i] = F(1); row[t1] = F(1); row[t2] = F(1)
    rows3.append(row)
print("2-term:", len(rows), " 3-term:", len(rows3))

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

r23 = len(gaussian(rows + rows3))
print("关系秩:", r23, "  关系商:", n - r23, "(预期 23)")

ech3 = gaussian(rows + rows3)

def kernel_basis(rows_echelon, ncols):
    pivots = []
    for row in rows_echelon:
        for c in range(ncols):
            if row[c] != 0:
                pivots.append(c); break
    free = [c for c in range(ncols) if c not in set(pivots)]
    basis = []
    for fv in free:
        v = [F(0)] * ncols
        v[fv] = F(1)
        for row in rows_echelon:
            p = None
            for c in range(ncols):
                if row[c] != 0:
                    p = c; break
            if p in free:
                continue
            s = sum(row[j] * v[j] for j in range(ncols))
            v[p] = -s / row[p]
        basis.append(v)
    return basis, free

basis3, free3 = kernel_basis(ech3, n)
d3 = len(free3)
print("free3 前 12:", free3[:12])

# ---------- 尖点 (真逆) ----------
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
print("尖点类:", len(cusp_reps), cusp_reps)

cls_rows = [[F(0)] * n for _ in range(len(cusp_reps))]
for i, (c, d) in enumerate(gens):
    a, b = lift_ab(c, d)
    cls_rows[class_id(a, c)][i] += F(1)
    cls_rows[class_id(b, d)][i] -= F(1)
print("边界行秩:", len(gaussian(cls_rows)), "(预期 11)")

ech = gaussian(rows + rows3 + cls_rows)
ker, _ = kernel_basis(ech, n)
print("ker(δ) 维数:", len(ker), "(预期 12 = 2g, g=6)")

# ---------- 算子 ----------
def sigma_matrix():
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        M[idx[norm121(-c, d)]][i] = F(1)
    return M

def heilbronn_cremona(p):
    if p == 2:
        return [[1, 0, 0, 2], [2, 0, 0, 1], [2, 1, 0, 1], [1, 0, 1, 2]]
    import math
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
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        col = [F(0)] * n
        for h in heilbronn_cremona(p):
            a, b, cc, dd = h
            u = c * a + d * cc
            v = c * b + d * dd
            col[idx[norm121(u, v)]] += F(1)
        for k in range(n):
            M[k][i] = col[k]
    return M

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

def class_coords(v, ech, free):
    rw = reduce_v(v, ech)
    return [rw[f] for f in free]

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def T_free3(p):
    Hp = hecke_matrix(p)
    return [[class_coords(matvec(Hp, basis3[l]), ech3, free3)[k] for l in range(d3)] for k in range(d3)]

T2 = T_free3(2); T3 = T_free3(3)
print("\nT₂_free3 左上 4×4:", [row[:4] for row in T2[:4]])
print("T₃_free3 左上 4×4:", [row[:4] for row in T3[:4]])

S = sigma_matrix()
S3 = [[class_coords(matvec(S, basis3[l]), ech3, free3)[k] for l in range(d3)] for k in range(d3)]
# σ_free3² = I?
S3sq = [[sum(S3[i][k] * S3[k][j] for k in range(d3)) for j in range(d3)] for i in range(d3)]
ok = all(S3sq[i][j] == (F(1) if i == j else F(0)) for i in range(d3) for j in range(d3))
print("σ_free3² = I ?", ok)

# ---------- φ_H: (a₂=0, a₃=−1) 联合特征 ----------
AP = {2: F(0), 3: F(-1), 5: F(-3), 7: F(0)}
rows_phi = []
for p, a in AP.items():
    Tt = [[T_free3(p)[j][i] for j in range(d3)] for i in range(d3)]
    M = [[Tt[i][j] - (a if i == j else F(0)) for j in range(d3)] for i in range(d3)]
    rows_phi.extend(M)
phi_space, _ = kernel_basis(gaussian(rows_phi), d3)
print("\nφ_H 特征空间维数:", len(phi_space))
if len(phi_space) != 1:
    print("!! 非 1 维 —", "0 维: Hecke 或 a_p 错" if len(phi_space) == 0 else "多维: 需 σ⁺ 剪裁")
    raise SystemExit(1)
phi = phi_space[0]
print("φ_H =", phi)

# σ⁺: S3^t·φ = φ ?
St = [[S3[j][i] for j in range(d3)] for i in range(d3)]
sphi = matvec(St, phi)
print("σ⁺ (S3^t·φ=φ?):", all(sphi[k] == phi[k] for k in range(d3)))

# ---------- 验证 ----------
def expand0(r):
    coords = [F(0)] * n
    if r is None:
        coords[idx[norm121(0, 1)]] += F(1)
        return coords
    fl = r.numerator // r.denominator
    if fl != 0:
        coords[idx[norm121(1, 1)]] += F(fl)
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
        coords[idx[norm121(int(qj), int(q_jm1))]] += F(sign)
        sign = -sign
        q_jm2, q_jm1 = q_jm1, qj
    return coords

def expand_path(x, y):
    cy = expand0(y)
    cx = expand0(x)
    return [cy[i] - cx[i] for i in range(n)]

def w3(r):
    return class_coords(expand_path(None, r), ech3, free3)

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

lam0 = dot(phi, w3(F(0)))
print("\n① λ(0) = φ·w3(0) =", lam0, "(锚 M(0)=0)")

pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 5), F(1, 7), F(2, 3), F(5, 6), F(3, 4)]
db = 0
for p, a in [(2, F(0)), (3, F(-1))]:
    for r in pts:
        lhs = a * dot(phi, w3(r))
        rhs = dot(phi, w3(p * r)) + sum(dot(phi, w3((r + F(m)) / p)) for m in range(p))
        if lhs != rhs:
            db += 1
            print("  分布挂 p=%d r=%s: %s vs %s" % (p, r, lhs, rhs))
print("② 放大分布失败:", db, "/", 2 * len(pts))

l17 = dot(phi, w3(F(1, 7)))
print("③ λ_raw(1/7) =", l17, " (锚 M(1/7)=1/2 → s =", (F(1, 2) / l17 if l17 != 0 else "∞"), ")")
