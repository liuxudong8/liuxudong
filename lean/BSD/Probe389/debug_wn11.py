# -*- coding: utf-8 -*-
"""诊断: w_N 矩阵在 N=11 的核保持性与 w_N^2 = I."""
import math, sys
from fractions import Fraction as F
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
import l11_lambda as L

Nv = 11
reps, idx, rows = L.build_space(Nv)
n = len(reps)
ech = L.gaussian(rows)
ker = L.kernel_basis(ech, n)
d = len(ker)
print("ker dim:", d)
for j in range(d):
    nz = [(i, ker[j][i]) for i in range(n) if ker[j][i] != 0]
    print("B[%d]:" % j, nz)

W = L.wn_matrix(reps, Nv)
print("w_N matrix (12x12, non-zero cols):")
for i in range(n):
    nz = [(k, W[k][i]) for k in range(n) if W[k][i] != 0]
    print("  col %d (%s):" % (i, reps[i]), nz)

W2 = L.matmul(W, W)
print("w_N^2 - I 非零项数:", sum(1 for i in range(n) for j in range(n) if W2[i][j] != (F(1) if i == j else F(0))))

# w_N 保持核?  W·B[i] 是否在 span(B)?
kerT = [[ker[i][j] for i in range(d)] for j in range(n)]
for j in range(d):
    wB = L.matvec(W, ker[j])
    # 投影到核: 用 Gram 求坐标
    G = L.matmul(ker, kerT)
    aug = [[F(0)] * (2 * d) for _ in range(d)]
    for i in range(d):
        for k in range(d):
            aug[i][k] = G[i][k]
        aug[i][d + i] = F(1)
    echg = L.gaussian(aug)
    Ginv = [[echg[i][d + k] for k in range(d)] for i in range(d)]
    coord = L.matvec(Ginv, L.matvec(ker, wB))
    resid = [wB[i] - sum(coord[k] * ker[k][i] for k in range(d)) for i in range(n)]
    nzr = [(i, resid[i]) for i in range(n) if resid[i] != 0]
    print("w_N(B[%d]) coords:" % j, coord, " resid non-zero:", nzr if nzr else "ZERO (in ker)")
