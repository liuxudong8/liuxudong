# -*- coding: utf-8 -*-
"""free3 上的 T₃ 正确投影: T₃·(自由生成元) 的 12 维像 → class_coords 取坐标.
特征多项式试根 — 检验是否含 a₃ = −1."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        hecke_matrix)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
n = len(reps)
d3 = len(free3)

T3 = hecke_matrix(3, reps, Nv)
# 自由生成元 e_j 的 12 维向量
e = [[F(1) if i == j else F(0) for i in range(n)] for j in free3]
# T₃·e_j
proj = []
for v in e:
    Tv = [sum(T3[i][k] * v[k] for k in range(n)) for i in range(n)]
    proj.append(class_coords(Tv, ech3, free3))
M = [[proj[j][i] for j in range(d3)] for i in range(d3)]  # M[i][j] = 列 j 的第 i 坐标
print("T₃ on free3 (正确投影):")
for row in M:
    print("  ", row)

# 特征值: 试整数根 + 二次根判别
def det3(M, lam):
    a, b, c = M[0]; d, e, f = M[1]; g, h, i = M[2]
    return (a - lam) * ((e - lam) * (i - lam) - f * h) - b * (d * (i - lam) - f * g) + c * (d * h - (e - lam) * g)

roots = []
for r0 in range(-12, 13):
    if det3(M, F(r0)) == 0:
        roots.append(r0)
print("整数特征值:", roots, " (期望含 −1)")
# 二次因子余项
resid = det3(M, None)  # 占位不用
# 多项式: p(λ) = det(M − λI)
import itertools
coefs = []
for r0 in [F(0), F(1), F(2), F(3)]:
    coefs.append(det3(M, r0))
print("p(0..3) =", coefs)
# 若 p 有整数根集 R, 余下二次部分
print("p(−1) =", det3(M, F(-1)))
