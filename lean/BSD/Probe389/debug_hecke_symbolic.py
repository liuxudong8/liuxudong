# -*- coding: utf-8 -*-
"""符号层 Hecke 特征检验: φ·cc(T_p^t·chain(r)) = a_p·φ·cc(chain(r))
T_p^t = T_p 矩阵转置 (Hecke 自伴), chain(r) = {∞,r} 的 12 维符号向量.
若过 ⟹ φ 是真 Hecke 特征符号, "放大形式"≠符号层作用 (需修正分布公式);
若挂 ⟹ φ 非 Hecke 特征 (锚/求值层错)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        hecke_matrix, expand_path)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
n = len(reps)
d3 = len(free3)

def w3v(v):
    return class_coords(v, ech3, free3)

def chain_v(r):
    return expand_path(None, r, reps, Nv)

def lv(phi, r):
    return sum(phi[j] * w3v(chain_v(r))[j] for j in range(d3))

def lv_v(phi, v):
    cc = w3v(v)
    return sum(phi[j] * cc[j] for j in range(d3))

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]
phi_m = [F(-1, 2), F(0), F(0)]
pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5), F(2, 3), F(5, 6), F(1, 7)]

for name, phi in [("λ⁺", phi_p), ("λ⁻", phi_m)]:
    print("=====", name, "=====")
    for p, ap in [(2, -2), (3, -1)]:
        T = hecke_matrix(p, reps, Nv)
        Tt = [[T[j][i] for j in range(n)] for i in range(n)]  # 转置
        bad = 0
        for r in pts:
            lhs = lv_v(phi, [sum(Tt[i][k] * chain_v(r)[k] for k in range(n)) for i in range(n)])
            rhs = ap * lv(phi, r)
            if lhs != rhs:
                bad += 1
                print("  挂 p=%d r=%-5s: %s vs %s" % (p, r, lhs, rhs))
        print("  p=%d: 失败 %d 个 (共 %d 点)" % (p, bad, len(pts)))
