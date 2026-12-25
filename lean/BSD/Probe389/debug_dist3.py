# -*- coding: utf-8 -*-
"""正确分布关系 (权 2 归一化): a_p·λ(r) = λ(p·r) + Σ_{k=0}^{p-1} λ((r+k)/p).
推导: T_p f = p·f(pz) + p^{-1}Σ_k f((z+k)/p), 积分 ∞→r."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords, expand_path)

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
print("分布关系: a_p·λ⁺(r) = λ⁺(p·r) + Σ_{k=0}^{p−1} λ⁺((r+k)/p)")
ok_all = True
for r in [F(1, 2), F(1, 3), F(0), F(1, 9), F(2, 3), F(1, 4)]:
    lhs = ap * lv(r)
    rhs = lv(p * r) + sum(lv((r + F(k)) / p) for k in range(p))
    ok = lhs == rhs
    ok_all = ok_all and ok
    print("r=%s: a_p·λ⁺=%s   λ(pr)+Σλ((r+k)/p)=%s  一致: %s" % (r, lhs, rhs, ok))
print("全部一致:", ok_all)
