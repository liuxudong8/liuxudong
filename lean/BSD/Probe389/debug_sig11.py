# -*- coding: utf-8 -*-
"""σ 诊断: 12 维对合性 / 保核性 / 核基坐标 vs restrict_to 投影."""
import math
from fractions import Fraction as F

def modinv(a, m): return pow(a % m, m - 2, m)
def egcd(a, b):
    if b == 0: return (a, 1, 0)
    g, x1, y1 = egcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)
def norm(c, d, Nv):
    c %= Nv; d %= Nv
    if d == 0: return (1, 0)
    return (c * modinv(d, Nv) % Nv, 1)

def build_space(Nv, include_boundary=True):
    gens = [(c, 1) for c in range(Nv)] + [(1, 0)]
    idx = {g: i for i, g in enumerate(gens)}
    n = len(gens)
    def nm(c, d): return idx[norm(c, d, Nv)]
    rows = []
    seen = set()
    for i, (c, d) in enumerate(gens):
        if i in seen: continue
        j = nm(-d, c)
        if j != i:
            row = [F(0)] * n; row[i] = F(1); row[j] = F(1)
            rows.append(row); seen.add(i); seen.add(j)
        else:
            row = [F(0)] * n; row[i] = F(1); rows.append(row); seen.add(i)
    for i, (c, d) in enumerate(gens):
        t1 = nm(c + d, -c); t2 = nm(d, -c - d)
        row = [F(0)] * n; row[i] = F(1); row[t1] = F(1); row[t2] = F(1)
        rows.append(row)
    if include_boundary:
        def delta_class(i):
            c, d = gens[i]
            return (1 if c % Nv == 0 else 0) - (1 if d % Nv == 0 else 0)
        row_inf = [F(delta_class(i)) for i in range(n)]
        rows.append(row_inf)
        rows.append([-x for x in row_inf])
    return gens, idx, rows

def gaussian(A):
    rows = [[F(x) for x in row] for row in A]
    m = len(rows); n = len(rows[0]); r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0: piv = i; break
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]; rows[r] = [x / pv for x in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == m: break
    return rows[:r]

def kernel_basis(ech, ncols):
    pivots = []
    for row in ech:
        for c in range(ncols):
            if row[c] != 0: pivots.append(c); break
    free = [c for c in range(ncols) if c not in set(pivots)]
    basis = []
    for fv in free:
        v = [F(0)] * ncols; v[fv] = F(1)
        for row in ech:
            p = None
            for c in range(ncols):
                if row[c] != 0: p = c; break
            if p in free: continue
            s = sum(row[j] * v[j] for j in range(ncols))
            v[p] = -s / row[p]
        basis.append(v)
    return basis, free

def matmul(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]
def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def expand0(r, reps, Nv):
    n = len(reps); idx = {g: i for i, g in enumerate(reps)}
    coords = [F(0)] * n
    if r is None:
        coords[idx[norm(0, 1, Nv)]] += F(1); return coords
    fl = r.numerator // r.denominator
    if fl != 0: coords[idx[norm(1, 1, Nv)]] += F(fl)
    rp = r - fl
    if rp == 0: return coords
    u, v = rp.numerator, rp.denominator
    terms = []
    while v != 0:
        qk = u // v; terms.append(qk); u, v = v, u - qk * v
    q_jm2, q_jm1 = F(0), F(1)
    sign = 1
    for j in range(1, len(terms)):
        ai = terms[j]
        qj = ai * q_jm1 + q_jm2
        coords[idx[norm(int(qj), int(q_jm1), Nv)]] += F(sign)
        sign = -sign
        q_jm2, q_jm1 = q_jm1, qj
    return coords

def expand_path(x, y, reps, Nv):
    cy = expand0(y, reps, Nv); cx = expand0(x, reps, Nv)
    return [cy[i] - cx[i] for i in range(len(reps))]

def lift_ab(c, d):
    g, x, y = egcd(d, c); assert g == 1, (c, d, g)
    return x, -y

def sigma_matrix(reps, Nv):
    """σ (star involution): (c:d) ↦ (−c:d) 置换 (Cremona §2.4 Implementation)."""
    n = len(reps)
    idx = {g: i for i, g in enumerate(reps)}
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(reps):
        nc = (-c) % Nv
        if d % Nv == 0:
            rep = (1, 0)
        else:
            rep = (nc * modinv(d, Nv) % Nv, 1)
        j = idx[rep]
        M[j][i] = F(1)
    return M

def reduce_v(v, ech):
    w = list(v)
    for row in reversed(ech):
        p = None
        for c in range(len(w)):
            if row[c] != 0: p = c; break
        if p is None: continue
        if w[p] != 0:
            f = w[p]
            w = [a - f * b for a, b in zip(w, row)]
    return w

Nv = 11
gens, idx, rel_rows = build_space(Nv, True)
n = len(gens)

for rr in [F(-1,2), F(-1,3), F(-1,5), F(0), F(1,5), F(2,5), F(3,5), F(1,2)]:
    print("expand0(%s) = %s" % (rr, [str(x) for x in expand0(rr, gens, Nv)]))

ech = gaussian(rel_rows)
ker, free = kernel_basis(ech, n)
d = len(ker)
print("gens:", gens)
print("free:", free, " ker dim:", d)
print("B0:", ker[0])
print("B1:", ker[1])

S = sigma_matrix(gens, Nv)
S2 = matmul(S, S)
id12 = all(S2[i][j] == (F(1) if i == j else F(0)) for i in range(n) for j in range(n))
print("\nσ² = I (12 维):", id12)
if not id12:
    for i in range(n):
        for j in range(n):
            if S2[i][j] != (F(1) if i == j else F(0)):
                print("  S²[%d][%d] = %s (非 I)" % (i, j, S2[i][j]))
print("  σ col 2:", [str(S[k][2]) for k in range(n)])
for i in range(n):
    print("  σ col %d (%s):" % (i, gens[i]), [str(S[k][i]) for k in range(n)])

# 保核: 边界行 × σ·B_j
def delta(v):
    return [sum(rel_rows[-2][k] * v[k] for k in range(n)),
            sum(rel_rows[-1][k] * v[k] for k in range(n))]
for j in range(d):
    print("δ(σ·B%d) = %s" % (j, delta(matvec(S, ker[j]))))

# 基础校验: reduce_v 对核基本身的类坐标
print("\n主元列 (ech):", [c for row in ech for c in range(n) if row[c] != 0][:0] or "见下方")
pivots = []
for row in ech:
    for c in range(n):
        if row[c] != 0:
            pivots.append(c); break
print("pivots:", pivots, " free:", free)
for j in range(d):
    rw = reduce_v(ker[j], ech)
    print("reduce_v(B%d) free 分量 = %s (应 = [%d, %d])" % (j, [rw[f] for f in free], 1 if j==0 else 0, 0 if j==0 else 1))
# σ 保 2-term/3-term 关系?
for i, (c, d) in enumerate(gens):
    j = idx[norm(-d, c, Nv)]
    v2 = [F(0)] * n; v2[i] = F(1); v2[j] = F(1)
    r2 = reduce_v(matvec(S, v2), ech)
    if any(r2[f] != 0 for f in free):
        print("  !! σ 不保 2-term (%s,%s): free=%s" % (gens[i], gens[j], [r2[f] for f in free]))
        break
else:
    print("σ 保 2-term ✓ (在 free 坐标)")
for i, (c, d) in enumerate(gens):
    t1 = idx[norm(c + d, -c, Nv)]; t2 = idx[norm(d, -c - d, Nv)]
    v3 = [F(0)] * n; v3[i] = F(1); v3[t1] = F(1); v3[t2] = F(1)
    r3 = reduce_v(matvec(S, v3), ech)
    if any(r3[f] != 0 for f in free):
        print("  !! σ 不保 3-term (%s): free=%s" % (gens[i], [r3[f] for f in free]))
        break
else:
    print("σ 保 3-term ✓ (在 free 坐标)")

# σ 在核基上的类坐标 (用 reduce 法)
def class_coords(v):
    rw = reduce_v(v, ech)
    return [rw[f] for f in free]
Sk_reduce = [[class_coords(matvec(S, ker[j]))[i] for j in range(d)] for i in range(d)]
print("\nσ on ker (reduce 法):", Sk_reduce)
Sk2 = matmul(Sk_reduce, Sk_reduce)
print("σ² (reduce 法):", Sk2, " =I:", all(Sk2[i][j] == (F(1) if i == j else F(0)) for i in range(d) for j in range(d)))

# restrict_to 法
kerT = [[ker[i][j] for i in range(d)] for j in range(n)]
G = matmul(ker, kerT)
aug = [[F(0)] * (2 * d) for _ in range(d)]
for i in range(d):
    for j in range(d): aug[i][j] = G[i][j]
    aug[i][d + i] = F(1)
echg = gaussian(aug)
Ginv = [[echg[i][d + j] for j in range(d)] for i in range(d)]
Sk_restrict = matmul(Ginv, matmul(ker, matmul(S, kerT)))
print("σ on ker (restrict 法):", Sk_restrict)
print("两法一致:", Sk_reduce == Sk_restrict)

# 手工: σ·B_j 在 B 基系数?
kerT2 = [[ker[j][i] for j in range(d)] for i in range(n)]  # n×d 列
# σ·B_j 投影到 B 基: Ginv·ker·(σ·B_j)
for j in range(d):
    sv = matvec(S, ker[j])
    proj = matvec(Ginv, matvec(ker, sv))
    print("σ·B%d 的 B 基坐标:" % j, proj, " (应 = -e_j 若 σ(c:1)=-(c:1) 且 B 无 (0:1) 分量)")
