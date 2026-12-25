# -*- coding: utf-8 -*-
"""121b1 / N=121 求值层决定性实验 (B' 方案 A).
锚 (Sage docstring verbatim): M(0)=0, M(1/7)=1/2  (121b1: Y²+11Y=X³+11X²+33X,
Cremona p.256; rank 1, 生成元 (0,0); Δ=−1331<0 ⟹ Sage _scaling=1/2).
外部 a_p (数点独立核验): a2=0, a3=−1, a5=−3, a7=0.
Cremona §2.2 Implementation: N=11² prime power ⟹ reps = (c:1) 0≤c<N + (1:d) gcd(d,N)>1.
尖点类: Prop 2.2.3(3) 等价判定, 预期 12 类 (Σ_{d|121} φ(gcd(d,121/d)) = 1+10+1).
判定逻辑: φ_H = T_free3^t 的 (a2,a3) 联合特征向量 (1 维?) — 验证:
  ① φ·w3(0) = 0  (rank 1 ⟹ [0]⁺=0, 锚 M(0)=0)
  ② 放大分布 a_p·φ·w3(r) = φ·w3(pr)+Σφ·w3((r+m)/p)  (不依赖缩放, 基无关)
  ③ λ⁺(1/7) = 1/2 的绝对标定 (总缩放 s)
若 ①② 过 ⟹ 求值层在独立空间 (复合幂 N) 全对, 矛盾=分布公式对边界分量的理论问题."""
import math
from math import gcd
from fractions import Fraction as F
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")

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

# ---------- 空间: 素幂 reps + 复合幂 norm ----------
gens = [(c, 1) for c in range(N)] + [(1, d) for d in range(0, N, 11)]
# (1,0),(1,11),...,(1,110) 共 11 个; (0,1) 在第一类
idx = {g: i for i, g in enumerate(gens)}
n = len(gens)
print("reps 数:", n, "(预期 132)")

def norm121(c, d):
    c %= N; d %= N
    if d % 11 == 0:
        if c % 11 == 0:
            return (1, 0)          # 兜底; 合法输入 (gcd(c,d,N)=1) 不出现
        return (1, (d * modinv(c, N)) % N)
    return (c * modinv(d, N) % N, 1)

# ---------- 关系 (2-term/3-term, Cremona 2.2.6/2.2.7) ----------
rows = []
seen = set()
for i, (c, d) in enumerate(gens):
    if i in seen:
        continue
    j = idx[norm121(-d, c)]
    row = [F(0)] * n
    row[i] = F(1); row[j] = F(1)
    rows.append(row); seen.add(i); seen.add(j)
for i, (c, d) in enumerate(gens):
    t1 = idx[norm121(c + d, -c)]; t2 = idx[norm121(d, -c - d)]
    row = [F(0)] * n
    row[i] = F(1); row[t1] = F(1); row[t2] = F(1)
    rows.append(row)

# ---------- 尖点类 (Prop 2.2.3(3)) ----------
def cusp_eq(p1, q1, p2, q2):
    if q1 % N == 0 or q2 % N == 0:
        return q1 % N == 0 and q2 % N == 0
    s1 = modinv(p1, q1) if q1 != 1 else 0
    s2 = modinv(p2, q2) if q2 != 1 else 0
    g = gcd(q1 * q2, N)
    return (s1 * q2 - s2 * q1) % g == 0

cusp_reps = []
def class_id(p, q):
    for i, (p0, q0) in enumerate(cusp_reps):
        if cusp_eq(p, q, p0, q0):
            return i
    cusp_reps.append((p, q))
    return len(cusp_reps) - 1

# 预扫描全部尖点 (填满类表)
for (c, d) in gens:
    a, b = lift_ab(c, d)
    class_id(a, c); class_id(b, d)
nc = len(cusp_reps)
print("尖点类数:", nc, "(预期 12)  类代表:", cusp_reps)

# 边界行 (每类一行)
cls_rows = [[F(0)] * n for _ in range(nc)]
for i, (c, d) in enumerate(gens):
    a, b = lift_ab(c, d)
    cls_rows[class_id(a, c)][i] += F(1)
    cls_rows[class_id(b, d)][i] -= F(1)

# ---------- 通用线性代数 ----------
def gaussian(A):
    rows2 = [[F(x) for x in row] for row in A]
    m = len(rows2); nn = len(rows2[0])
    r = 0
    for c in range(nn):
        piv = None
        for i in range(r, m):
            if rows2[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        rows2[r], rows2[piv] = rows2[piv], rows2[r]
        pv = rows2[r][c]
        rows2[r] = [x / pv for x in rows2[r]]
        for i in range(m):
            if i != r and rows2[i][c] != 0:
                f = rows2[i][c]
                rows2[i] = [a - f * b for a, b in zip(rows2[i], rows2[r])]
        r += 1
        if r == m:
            break
    return rows2[:r]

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

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def matmul(A, B):
    nn = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(nn)]

def reduce_v(v, ech):
    w = list(v)
    for row in reversed(ech):
        p = None
        for c in range(len(w)):
            if row[c] != 0:
                p = c; break
        if p is None:
            continue
        if w[p] != 0:
            f = w[p]
            w = [a - f * b for a, b in zip(w, row)]
    return w

def class_coords(v, ech, free):
    rw = reduce_v(v, ech)
    return [rw[f] for f in free]

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

# ---------- σ (star involution) ----------
def sigma_matrix():
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(gens):
        rep = norm121(-c, d)
        M[idx[rep]][i] = F(1)
    return M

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

# ---------- 链展开 (Cremona 2.3.2) ----------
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

# ---------- 主流程 ----------
# 关系商 (无边界) — λ 配对
ech3 = gaussian(rows)
basis3, free3 = kernel_basis(ech3, n)
d3 = len(free3)
print("关系商维数:", d3, " free3 前 12 列:", free3[:12])
# 核 (含边界) — H₁
ech = gaussian(rows + cls_rows)
ker, free = kernel_basis(ech, n)
print("H₁ dim (ker):", len(ker), " 2g =", len(ker))

# Hecke 在关系商上 (类坐标)
def T_free3(p):
    Hp = hecke_matrix(p)
    return [[class_coords(matvec(Hp, basis3[l]), ech3, free3)[k] for l in range(d3)] for k in range(d3)]

T2 = T_free3(2); T3 = T_free3(3)
print("\nT₂_free3 特征值核对 (H₁ 方向应含 a₂=0):")
# 特征多项式核查: T2 的迹/特征值
print("  T₂_free3 =", T2)
print("  T₃_free3 =", T3)

# σ 在关系商上
S = sigma_matrix()
S3 = [[class_coords(matvec(S, basis3[l]), ech3, free3)[k] for l in range(d3)] for k in range(d3)]
print("σ_free3 前 6×6:", [row[:6] for row in S3[:6]])

# φ_H: T_free3^t 联合特征 (a₂=0, a₃=−1)
AP = {2: F(0), 3: F(-1)}
rows_phi = []
for p, a in AP.items():
    Tt = [[T_free3(p)[j][i] for j in range(d3)] for i in range(d3)]
    M = [[Tt[i][j] - (a if i == j else F(0)) for j in range(d3)] for i in range(d3)]
    rows_phi.extend(M)
phi_space, _ = kernel_basis(gaussian(rows_phi), d3)
print("\nφ_H 特征空间维数:", len(phi_space))
if len(phi_space) == 0:
    print("!! 无 a_p 联合特征向量 — Hecke 实现或 a_p 数据错")
    raise SystemExit(1)

# 用全部可验证 a_p 联合剪裁 (a5=−3, a7=0 也加)
for p, a in [(5, F(-3)), (7, F(0))]:
    Tt = [[T_free3(p)[j][i] for j in range(d3)] for i in range(d3)]
    M = [[Tt[i][j] - (a if i == j else F(0)) for j in range(d3)] for i in range(d3)]
    rows_phi.extend(M)
phi_space, _ = kernel_basis(gaussian(rows_phi), d3)
print("φ_H (a₂,a₃,a₅,a₇ 联合) 特征空间维数:", len(phi_space))
if len(phi_space) != 1:
    print("!! 联合特征空间非 1 维 — 需 σ⁺/锚剪裁")
phi = phi_space[0]
print("φ_H =", phi)

# σ⁺ 检查: S3^t·φ = φ ?
St = [[S3[j][i] for j in range(d3)] for i in range(d3)]
sphi = matvec(St, phi)
print("σ⁺ 检查 (S3^t·φ = φ?):", all(sphi[k] == phi[k] for k in range(d3)))

# ---------- 验证 ①: φ·w3(0) = 0 (锚 M(0)=0, rank 1) ----------
def w3(r):
    return class_coords(expand_path(None, r), ech3, free3)

lam0 = dot(phi, w3(F(0)))
print("\n① λ(0) = φ·w3(0) =", lam0, " (锚 M(0)=0 — 应 0)")

# ---------- 验证 ②: 放大分布 (基无关, 不依赖缩放) ----------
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

# ---------- 验证 ③: λ⁺(1/7) = 1/2 (总缩放 s) ----------
l17 = dot(phi, w3(F(1, 7)))
print("\n③ λ_raw(1/7) = φ·w3(1/7) =", l17, "  (锚 M(1/7)=1/2 → s =", F(1, 2) / l17 if l17 != 0 else "∞", ")")
