# -*- coding: utf-8 -*-
"""分布公式系数穷举: a_p·λ(r) = c1·λ(p·r) + c2·Σ_k λ((r+k)/p), c1,c2 ∈ {1, 1/p, p}."""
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
tests = [F(1, 2), F(1, 3), F(0), F(1, 9)]
coeffs = [(1, 1), (1, F(1, p)), (F(1, p), 1), (1, p), (p, 1),
          (F(1, p), F(1, p)), (p, F(1, p)), (F(1, p), p)]
for c1, c2 in coeffs:
    ok = True
    for r in tests:
        lhs = ap * lv(r)
        rhs = c1 * lv(p * r) + c2 * sum(lv((r + F(k)) / p) for k in range(p))
        if lhs != rhs:
            ok = False
            break
    if ok:
        print("c1=%s c2=%s: 全部一致 ✓" % (c1, c2))
print("穷举完成 (无 ✓ 则系数组合全失败)")
