# -*- coding: utf-8 -*-
"""手工验算 μ(1, n=3): α^{-3}(λ⁺(1/27) − λ⁺(1/9)/α) 与 debug 值对照."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path
from l11_series import modinv, alpha_ordinary, f2padic

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lv(r):
    w = class_coords(expand_path(None, r, reps, Nv), ech3, free3)
    return sum(phi_p[k] * w[k] for k in range(3))

for r in [F(1, 9), F(1, 27), F(1, 3), F(1, 81)]:
    print("λ⁺(%s) = %s   (p 进 mod 3⁷: %s)" % (r, lv(r), f2padic(lv(r), 3 ** 7)))

p = 3
pk = 3 ** 7
alpha = alpha_ordinary(-1, p, 7)
ainv = modinv(alpha, pk)
print("α =", alpha, " α^{-1} =", ainv, " α·α^{-1} =", alpha * ainv % pk)

# μ(1, n=3)
l27 = f2padic(lv(F(1, 27)), pk)
l9 = f2padic(lv(F(1, 9)), pk)
zn = pow(ainv, 3, pk)
mu1 = zn * (l27 - l9 * ainv) % pk
print("λ⁺(1/27) mod 3⁷ =", l27, " λ⁺(1/9) mod 3⁷ =", l9)
print("μ(1, n=3) =", mu1, " (debug 期望 44)")

# μ(2/1 即 ω(2)·1 = −1, n=3)
lm27 = f2padic(lv(F(-1, 27)), pk)
lm9 = f2padic(lv(F(-1, 9)), pk)
mu2 = zn * (lm27 - lm9 * ainv) % pk
print("λ⁺(−1/27) =", lm27, " λ⁺(−1/9) =", lm9, " μ(−1, n=3) =", mu2, " (debug 期望 2048)")

# μ(1, n=2): 应 = α^{-2}(λ⁺(1/9) − λ⁺(1/3)/α)
l3 = f2padic(lv(F(1, 3)), pk)
zn2 = pow(ainv, 2, pk)
mu1n2 = zn2 * (l9 - l3 * ainv) % pk
print("μ(1, n=2) =", mu1n2)
