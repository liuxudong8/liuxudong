# -*- coding: utf-8 -*-
"""正确符号层 Hecke 特征: φ⁺·cc(T_p·chain(r)) = a_p·φ⁺·cc(chain(r)).
(Hecke 作用在商上 = T_free3, 交换律已证. 非转置 12×12.)"""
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

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]
phi_m = [F(-1, 2), F(0), F(0)]
pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5), F(2, 3), F(5, 6), F(1, 7)]

for name, phi in [("λ⁺", phi_p), ("λ⁻", phi_m)]:
    print("=====", name, "=====")
    for p, ap in [(2, -2), (3, -1)]:
        T = hecke_matrix(p, reps, Nv)
        bad = 0
        for r in pts:
            c = chain_v(r)
            Tc = [sum(T[i][k] * c[k] for k in range(n)) for i in range(n)]
            lhs = sum(phi[j] * w3v(Tc)[j] for j in range(d3))
            rhs = ap * lv(phi, r)
            if lhs != rhs:
                bad += 1
                print("  挂 p=%d r=%-5s: %s vs %s" % (p, r, lhs, rhs))
        print("  p=%d: 失败 %d/%d" % (p, bad, len(pts)))
