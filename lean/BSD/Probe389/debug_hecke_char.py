# -*- coding: utf-8 -*-
"""Hecke 特征值检验: hecke_matrix(3) 12×12 特征多项式 (应含 x+1), 及约化到 free3."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        hecke_matrix, heilbronn_cremona, norm)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
n = len(reps)

T3 = hecke_matrix(3, reps, Nv)
print("T₃ (12×12) 前 3 行:", T3[:3])

def charpoly_det(M, x):
    """det(xI − M) 特征多项式系数 (Fraction)."""
    m = len(M)
    A = [[M[i][j] for j in range(m)] for i in range(m)]
    # 用插值: 求 det(M − λI) 在 λ = 0..m 的值, 反推多项式
    import math
    def det_mat(MM):
        B = [[F(v) for v in row] for row in MM]
        r = 0
        for c in range(m):
            piv = None
            for i in range(r, m):
                if B[i][c] != 0:
                    piv = i; break
            if piv is None:
                continue
            B[r], B[piv] = B[piv], B[r]
            pv = B[r][c]
            B[r] = [v / pv for v in B[r]]
            for i in range(m):
                if i != r and B[i][c] != 0:
                    f = B[i][c]
                    B[i] = [a - f * b for a, b in zip(B[i], B[r])]
            r += 1
        det = F(1)
        # 恢复: 行交换符号未跟踪, 用 LU 更稳 — 简化: 用最终对角 (RREF 主元)
        pivs = []
        for row in B:
            pv = next((v for v in row if v != 0), None)
            pivs.append(pv if pv is not None else F(1))
        return prod(pivs)
    def prod(L):
        p = F(1)
        for v in L:
            p *= v
        return p
    vals = []
    for lam in range(m + 1):
        M = [[F(M[i][j]) - (F(lam) if i == j else F(0)) for j in range(m)] for i in range(m)]
        vals.append(det_mat(M))
    # 插值: 多项式 p(λ) = Σ c_j λ^j, p(λ_i) = vals[i]
    # 拉格朗日基
    coef = [F(0)] * (m + 1)
    for i in range(m + 1):
        # L_i(λ) = Π_{j≠i} (λ − j)/(i − j)
        L = [F(0)] * (m + 1)
        L[0] = F(1)
        for j in range(m + 1):
            if j == i:
                continue
            L2 = [F(0)] * (m + 1)
            for d in range(m):
                L2[d] += L[d] * (-F(j))
                L2[d + 1] += L[d]
            L = L2
        den = F(1)
        for j in range(m + 1):
            if j != i:
                den *= F(i - j)
        for d in range(m + 1):
            coef[d] += vals[i] * L[d] / den
    return coef

cp = charpoly_det(T3, None)
print("\nT₃ 特征多项式系数 (从常数项):", cp)
# 检验 x+1 因子: 特征值 −1 ⟺ p(−1) = 0
poly_val = sum(c * ((-1) ** d) for d, c in enumerate(cp))
print("p(−1) =", poly_val, " (0 ⟹ 特征值 −1 存在)")
# 因子分解 (试根 0..±12)
roots = []
for r0 in range(-15, 16):
    v = sum(c * (F(r0) ** d) for d, c in enumerate(cp))
    if v == 0:
        roots.append(r0)
print("整数根:", roots)
