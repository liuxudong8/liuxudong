# -*- coding: utf-8 -*-
"""投影交换律检验: cc(T_p·chain(r)) vs T_p_free3·cc(chain(r)).
若不等 ⟹ Hecke 不保持关系子空间/cc 非投影 (实现错);
若等 ⟹ 符号层 Hecke 特征 = (T_p_free3)^t·φ 应过, 挂 ⟹ φ 泛函与 cc 配对错."""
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

pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(1, 5), F(2, 3), F(5, 6), F(1, 7)]
for p in [2, 3]:
    T = hecke_matrix(p, reps, Nv)
    # T_p_free3: 列 j = cc(T_p·e_j)
    Tf = []
    for j in free3:
        e = [F(1) if i == j else F(0) for i in range(n)]
        Tv = [sum(T[i][k] * e[k] for k in range(n)) for i in range(n)]
        Tf.append(w3v(Tv))
    # Tf[i][j] = 列 j 的第 i 坐标
    M = [[Tf[j][i] for j in range(d3)] for i in range(d3)]
    print("T_%d on free3:" % p)
    for row in M:
        print("  ", row)
    bad = 0
    for r in pts:
        c = chain_v(r)
        Tc = [sum(T[i][k] * c[k] for k in range(n)) for i in range(n)]
        left = w3v(Tc)
        right = [sum(M[i][j] * w3v(c)[j] for j in range(d3)) for i in range(d3)]
        if left != right:
            bad += 1
            print("  交换律挂 r=%s: %s vs %s" % (r, left, right))
    print("  交换律失败:", bad, "/", len(pts))
