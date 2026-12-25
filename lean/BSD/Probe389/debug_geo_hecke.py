# -*- coding: utf-8 -*-
"""几何 Heilbronn 展开 vs norm 展开:
T_p 几何展开: Σ_{M∈H_p} {∞, M·r} (M·r = (ar+b)/(cr+d))
norm 展开: T·chain(r) (hecke_matrix)
若 cc 不等 ⟹ hecke_matrix(norm) ≠ 几何 Hecke.
再检验几何展开的 Hecke 特征: φ⁺·cc(Σ_M chain(M·r)) = a_p·φ⁺·cc(chain(r))."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        hecke_matrix, heilbronn_cremona, expand_path)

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

def mobius(a, b, c, d, r):
    # (a r + b)/(c r + d), 若分母 0 返回 None (∞)
    den = c * r + d
    if den == 0:
        return None
    return (a * r + b) / den

phi = [F(-1, 2), F(-1, 1), F(1, 5)]
pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(2, 3), F(5, 6)]
for p in [2, 3]:
    H = heilbronn_cremona(p)
    T = hecke_matrix(p, reps, Nv)
    print("===== p=%d (H 有 %d 个矩阵) =====" % (p, len(H)))
    for r in pts:
        # 几何: Σ_M {∞, M·r}
        geo = [F(0)] * n
        for M in H:
            a, b, c, d = M
            Mr = mobius(a, b, c, d, r)
            if Mr is None:
                geo[0] += 1  # {∞, ∞} = 0? 占位, 后处理
            else:
                cv = chain_v(Mr)
                geo = [geo[i] + cv[i] for i in range(n)]
        # 周期归约: M·r 可能 >1 或 <0, expand_path 内部已归约; 若 None(∞) 则 {∞,∞}=0
        # (∞ 项贡献 0)
        geo_cc = w3v(geo)
        norm_cc = w3v([sum(T[i][k] * chain_v(r)[k] for k in range(n)) for i in range(n)])
        same = geo_cc == norm_cc
        # 几何 Hecke 特征
        lhs = sum(phi[j] * geo_cc[j] for j in range(d3))
        # 注意 a_p 值: p=2 → −2, p=3 → −1
        ap = -2 if p == 2 else -1
        rhs = ap * sum(phi[j] * w3v(chain_v(r))[j] for j in range(d3))
        print("  r=%-5s: 几何vs norm 类坐标全等 %s; 几何特征 φ·geo=%s vs a_p·λ=%s %s"
              % (r, same, lhs, rhs, "✓" if lhs == rhs else "✗"))
