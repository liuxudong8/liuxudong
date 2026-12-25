# -*- coding: utf-8 -*-
"""验证 φ⁺ 泛函公理: Hecke 特征 (T₃^t·φ⁺ = a₃·φ⁺), 偶性 λ⁺(−r)=λ⁺(r), 对称 λ⁺(1−r)=λ⁺(r)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, hecke_matrix, matvec, matmul)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
n = len(reps)
ech3 = gaussian(rel_rows)
basis, free3 = kernel_basis(ech3, n)
d3 = len(free3)
print("free3 基向量 (12 维代表):")
for k, b in enumerate(basis):
    print("  b%d:" % k, b)

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

# 1) Hecke 特征: T₃ 在 free3 类坐标上的矩阵
T3 = hecke_matrix(3, reps, Nv)
T3f = [[F(0)] * d3 for _ in range(d3)]
for j in range(d3):          # 列 j: T₃·b_j 的类坐标
    Tbj = matvec(T3, basis[j])
    c = class_coords(Tbj, ech3, free3)
    for l in range(d3):
        T3f[l][j] = c[l]
print("\nT₃ on free3:", T3f)
# 对偶特征: T₃^t·φ⁺ = a₃·φ⁺
T3t = [[T3f[l][k] for l in range(d3)] for k in range(d3)]  # 转置: 行 k 列 l
phi_pT = matvec(T3t, phi_p)
print("T₃^t·φ⁺ =", phi_pT, "  a₃·φ⁺ =", [-1 * x for x in phi_p])
print("Hecke 特征 (T₃^t·φ⁺ = −φ⁺):", phi_pT == [-x for x in phi_p])

# 2) 偶性: λ⁺(−r) vs λ⁺(r)
for r in [F(1, 2), F(1, 3), F(1, 27)]:
    def lv(rr):
        w = class_coords(expand_path(None, rr, reps, Nv), ech3, free3)
        return sum(phi_p[k] * w[k] for k in range(d3))
    print("\nλ⁺(%s) = %s   λ⁺(−%s) = %s   λ⁺(1−%s) = %s" % (r, lv(r), r, lv(-r), r, lv(1 - r)))

# 3) σ 特征: 泛函层面 (φ⁺ 应湮灭 H⁻, 已知)
# 4) 边界: λ⁺ 在尖点类上的值 — 尖点 ∞ 与 0 的差 = (1:0)−(0:1) 的 δ 像
#    λ⁺ 在 (1:0)−(0:1) 上应 = 0?  (尖点差 = 边界, 模符号 λ 在边界=周期)
w_cusp = class_coords(expand_path(None, F(0), reps, Nv), ech3, free3)
print("\n(1:0)−(0:1) 类坐标 = λ⁺({∞,0}) 的坐标:", w_cusp, " λ⁺(0) =", sum(phi_p[k] * w_cusp[k] for k in range(d3)))
