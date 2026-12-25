# -*- coding: utf-8 -*-
"""Hecke 对偶作用 (伴随 Möbius, 无 det 因子):
a_p·λ⁺(r) = Σ_{M∈H} (λ⁺(M^{-1}·r) − λ⁺(M^{-1}·∞)),  M^{-1}·r = (d r − b)/(−c r + a)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords, expand_path, heilbronn_cremona)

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

def minv_r(r, M):
    a, b, c, d = M
    num = d * r - b
    den = -c * r + a
    if den == 0:
        return None   # ∞
    return num / den

def minv_inf(M):
    a, b, c, d = M
    if -c == 0:
        return None   # ∞
    return F(-d, c)

print("对偶分布: a_p·λ⁺(r) = Σ_M (λ⁺(M⁻¹r) − λ⁺(M⁻¹∞))")
ok_all = True
for r in [F(1, 2), F(1, 3), F(0), F(1, 9), F(2, 3)]:
    lhs = ap * lv(r)
    s = F(0)
    for M in H:
        r1 = minv_r(r, M)
        i1 = minv_inf(M)
        s += lv(r1) if r1 is not None else F(0)
        if i1 is not None:
            s -= lv(i1)
    ok = lhs == s
    ok_all = ok_all and ok
    print("r=%s: a_p·λ⁺=%s  Σ=%s  一致: %s" % (r, lhs, s, ok))
print("全部一致:", ok_all)
