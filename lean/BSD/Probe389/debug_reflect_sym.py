# -*- coding: utf-8 -*-
"""M⁺ 反射恒等式 λ(x)+λ(1−x)=2λ(0) 的普适性检验."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path

N = 11
reps, idx, rel_rows = build_space(N, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam(r):
    w = expand_path(None, r, reps, N)
    w3 = class_coords(w, ech3, free3)
    return sum(phi_p[k] * w3[k] for k in range(3))

l0 = lam(F(0))
print("λ(0) =", l0, " 2λ(0) =", 2 * l0)
print("--- 普适性检验: λ(x)+λ(1−x) ?= 2λ(0) ---")
for x in [F(1,27), F(4,27), F(1,5), F(2,5), F(3,5), F(4,5), F(1,3), F(2,3), F(1,7), F(6,7), F(1,11), F(10,11)]:
    s = lam(x) + lam(1 - x)
    print("x=%s: λ(x)=%s λ(1−x)=%s 和=%s 命中? %s" % (x, lam(x), lam(1-x), s, s == 2 * l0))
