# -*- coding: utf-8 -*-
"""转置交换律 + 转置特征数值核对: cc(T^t·chain) vs T^t_free3·cc(chain);
以及 φ⁺·cc(T^t·chain) 对 a_p·φ⁺·cc(chain) 逐项打印."""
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

phi = [F(-1, 2), F(-1, 1), F(1, 5)]

for p, ap in [(2, -2), (3, -1)]:
    T = hecke_matrix(p, reps, Nv)
    # T^t on free3: 列 j = cc(T^t·e_j)
    Ttf = []
    for j in free3:
        e = [F(1) if i == j else F(0) for i in range(n)]
        Ttv = [sum(T[k][i] * e[k] for k in range(n)) for i in range(n)]
        Ttf.append(w3v(Ttv))
    Mt = [[Ttf[j][i] for j in range(d3)] for i in range(d3)]
    print("T_%d^t on free3:" % p)
    for row in Mt:
        print("  ", row)
    print("  (T_p^t)·φ⁺ =", [sum(Mt[i][j] * phi[j] for j in range(d3)) for i in range(d3)],
          " a_p·φ⁺ =", [ap * v for v in phi])
    for r in [F(1, 2), F(1, 3), F(0)]:
        c = chain_v(r)
        Ttc = [sum(T[k][i] * c[k] for k in range(n)) for i in range(n)]
        left = w3v(Ttc)
        right = [sum(Mt[i][j] * w3v(c)[j] for j in range(d3)) for i in range(d3)]
        comm = left == right
        lv = sum(phi[i] * left[i] for i in range(d3))
        rhs = ap * sum(phi[i] * w3v(c)[i] for i in range(d3))
        print("  r=%s: 转置交换律 %s, φ·cc(T^t·chain)=%s, a_p·λ(r)=%s" % (r, comm, lv, rhs))
