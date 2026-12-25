# -*- coding: utf-8 -*-
"""求值层独立真值检验:
① λ⁺((1:1)) = ∫₀¹ f⁺ = 0 且 λ⁻((1:1)) = 0 (cusp form 常数项 0)
② 周期: λ(r) = λ(r+1) (⟺ λ((1:1)) = 0 时 {∞,r+1} = (1:1) + {∞,r})
③ λ(0) = λ(1)"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords, expand_path)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
d3 = len(free3)

def w3(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

def lv(phi, r):
    return sum(phi[j] * w3(r)[j] for j in range(d3))

def lv_vec(phi, v):
    cc = class_coords(v, ech3, free3)
    return sum(phi[j] * cc[j] for j in range(d3))

phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]
phi_m = [F(-1, 2), F(0), F(0)]

# ① (1:1) 的 λ 值
w11 = class_coords([F(1) if idx[(1, 1)] == j else F(0) for j in range(len(expand_path(None, F(0), reps, Nv)))], ech3, free3)
print("w3((1:1)) =", w11)
print("λ⁺((1:1)) =", sum(phi_p[j] * w11[j] for j in range(d3)), " (数学应 0)")
print("λ⁻((1:1)) =", sum(phi_m[j] * w11[j] for j in range(d3)), " (数学应 0)")

# ② 周期
for r in [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 5)]:
    a = lv(phi_p, r); b = lv(phi_p, r + 1)
    c = lv(phi_m, r); d = lv(phi_m, r + 1)
    print("r=%s: λ⁺(r)=%s λ⁺(r+1)=%s %s | λ⁻(r)=%s λ⁻(r+1)=%s %s"
          % (r, a, b, "✓" if a == b else "✗", c, d, "✓" if c == d else "✗"))

# ③ λ(0) vs λ(1)
print("λ⁺(0)=%s λ⁺(1)=%s | λ⁻(0)=%s λ⁻(1)=%s" % (lv(phi_p, F(0)), lv(phi_p, F(1)), lv(phi_m, F(0)), lv(phi_m, F(1))))
