# -*- coding: utf-8 -*-
"""n=2 判别: s_j = Σ_a μ(ω(a)γ^j) 是否恒定? docstring series(2,prec=3) T⁰=68."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path
from l11_series import f2padic, modinv, alpha_ordinary

N = 11
reps, idx, rel_rows = build_space(N, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam(r):
    w = expand_path(None, r, reps, N)
    w3 = class_coords(w, ech3, free3)
    return sum(phi_p[k] * w3[k] for k in range(3))

p, ap, n, pk = 3, -1, 2, 3**7
alpha = alpha_ordinary(ap, p, 7)
ainv = modinv(alpha, pk)
zn = pow(ainv, n, pk)
w = p ** (n - 1)
print("n=2: zn = α^-2 =", zn, " w =", w)
gamma = 4
gp = 1
for j in range(3):
    b1 = 1 * gp            # teich[1]
    b2 = 2186 * gp         # teich[2] = −1 mod 3^7
    l11 = lam(F(b1 % (p*w), p*w)); l12 = lam(F(b1 % w, w))
    l21 = lam(F(b2 % (p*w), p*w)); l22 = lam(F(b2 % w, w))
    mu1 = zn * (f2padic(l11, pk) - f2padic(l12, pk) * ainv) % pk
    mu2 = zn * (f2padic(l21, pk) - f2padic(l22, pk) * ainv) % pk
    print("j=%d: λ1(1/9)=%s λ1(1/3)=%s λ2(1/9)=%s λ2(1/3)=%s μ1=%d μ2=%d s=%d" %
          (j, l11, l12, l21, l22, mu1, mu2, (mu1 + mu2) % pk))
    gp *= gamma
print("若 s 恒定: T⁰(series(2,prec=3)) = 3·s mod 3^4;  docstring = 68")
