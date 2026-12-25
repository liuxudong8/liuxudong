# -*- coding: utf-8 -*-
"""分布关系 (模符号 Hecke 公理): a_p·λ⁺(r) = Σ_{M∈Heilbronn(p)} λ⁺(M·r)?
11a1: a₃ = −1.  若成立 ⟹ φ⁺ 是 Hecke 特征泛函; 若失败 ⟹ φ⁺ 锚拟合不足, 需公理联合求解."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, heilbronn_cremona)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lv(r):
    w = class_coords(expand_path(None, r, reps, Nv), ech3, free3)
    return sum(phi_p[k] * w[k] for k in range(3))

p = 3
ap = -1
H = heilbronn_cremona(p)
print("HeilbronnCremona(3) 矩阵数:", len(H))
for M in H:
    print("  ", M)

def mobius(r, M):
    a, b, c, d = M
    return (a * r + b) / (c * r + d)

print("\n分布关系检验: a_p·λ⁺(r) ?= Σ_M λ⁺(M·r)")
ok_all = True
for r in [F(1, 2), F(1, 3), F(1, 9), F(1, 27), F(2, 3), F(0)]:
    lhs = ap * lv(r)
    rhs = sum(lv(mobius(r, M)) for M in H)
    ok = lhs == rhs
    ok_all = ok_all and ok
    print("r=%s: a_p·λ⁺=%s  Σ_M λ⁺(M·r)=%s  一致: %s" % (r, lhs, rhs, ok))
print("全部一致:", ok_all)

# 若失败: 用公理联合求解 λ⁺ 泛函 (锚 + 分布 + σ + 边界)
# 分布关系是"值级"约束: 对锚点 r=1/i 成立 ⟹ 对泛函坐标的线性方程
print("\n用分布关系对锚点建立线性方程 (检验锚 + 分布自洽):")
for r in [F(1, 2), F(1, 3), F(1, 4)]:
    # 展开: a_p·Σ φ_k w_k(r) = Σ_M Σ_k φ_k w_k(M·r)  ⟹  Σ_k φ_k·(a_p·w_k(r) − Σ_M w_k(M·r)) = 0
    A = []
    for k in range(3):
        wk_r = class_coords(expand_path(None, r, reps, Nv), ech3, free3)[k]
        sum_M = sum(class_coords(expand_path(None, mobius(r, M), reps, Nv), ech3, free3)[k] for M in H)
        A.append(ap * wk_r - sum_M)
    print("  r=%s: 系数 (φ⁺ 应使 Σ=0): %s" % (r, A))
