# -*- coding: utf-8 -*-
"""
n=2 对照: Σ_j s_j vs (1-1/α)^2·λ(0), 期望 T0=68 mod 3^4 (series(2,prec=3)).
检查偏差模式: n=3 差 −1/α mod 3^7; n=2 是否同构?
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path)
from l11_series import (modinv, f2padic, teichmuller, alpha_ordinary, e_bounds)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam(r):
    w = expand_path(None, r, reps, Nv)
    w3 = class_coords(w, ech3, free3)
    return sum(phi[k] * w3[k] for k in range(len(free3)))

p, ap = 3, -1
for (n, prec) in [(2, 3), (3, 5)]:
    p_power = p ** (n - 1)
    bounds = [None] + [b for b in e_bounds(n - 1, prec, p)[1:]]
    padic_prec = max(bounds[1:]) + 5
    pk = p ** padic_prec
    alpha = alpha_ordinary(ap, p, padic_prec)
    alpha_inv = modinv(alpha, pk)
    zn = pow(alpha_inv, n, pk)
    teich = [teichmuller(a, p, padic_prec) for a in range(p)]
    w = p ** (n - 1)
    gamma = 1 + p
    tgt = (1 - alpha_inv) ** 2 % pk * f2padic(F(1, 5), pk) % pk
    total = 0
    slist = []
    for j in range(p_power):
        gp = pow(gamma, j)
        s = 0
        for a in range(1, p):
            b = teich[a] * gp
            l1 = lam(F(b % (p * w), p * w))
            l2 = lam(F(b % w, w))
            mu = zn * (f2padic(l1, pk) - f2padic(l2, pk) * alpha_inv) % pk
            s = (s + mu) % pk
        slist.append(s)
        total = (total + s) % pk
    print("n=%d prec=%d: p_power=%d  padic_prec=%d" % (n, prec, p_power, padic_prec))
    print("  s_j =", slist)
    print("  Σ s_j = %d  mod 3^%d = %d" % (total, prec, total % (p ** prec)))
    print("  目标 (1-1/α)^2 λ(0) = %d  mod 3^%d = %d   (Sage 期望 %d)" % (tgt, prec, tgt % (p ** prec), 68))
    print("  偏差 = %d = ? −1/α mod 3^%d = %d" % ((total - tgt) % pk, padic_prec, (-alpha_inv) % pk))
