# -*- coding: utf-8 -*-
"""诊断: 11a1/p=3 series 偏差来源."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import (alpha_ordinary, teichmuller, f2padic, Lambda11, modinv)

p = 3
pk = 3 ** 7
lam = Lambda11(11, [F(-1, 2), F(-1, 1), F(1, 5)])

alpha = alpha_ordinary(-1, p, 7)
print("α =", alpha, " α²+α+3 mod 3⁷ =", (alpha * alpha + alpha + 3) % pk)
ainv = modinv(alpha, pk)
print("α·α^{-1} mod 3⁷ =", alpha * ainv % pk)

for a in (1, 2):
    print("ω(%d) = %d (应 ≡ %d mod 3, ω^2=ω: %s)" % (a, teichmuller(a, p, 7), a,
          teichmuller(a, p, 7) ** 2 % pk == teichmuller(a, p, 7)))

# λ⁺ 分母检查: b/27 与 b/9, b = 1..26 (代表性)
bad = []
for b in range(1, 27):
    v = lam(F(b, 27))
    if v.denominator % 3 == 0:
        bad.append((b, v))
    v9 = lam(F(b, 9))
    if v9.denominator % 3 == 0:
        bad.append((b, v9))
print("含 3 分母的 λ⁺ 值数:", len(bad), "  前 5:", bad[:5])

# 逐 j 的 s_j (未加权) — 归约版 vs 不归约版
gamma = 1 + p
print("j | b1 b2 | μ1_red μ2_red s_red | μ1_raw μ2_raw s_raw")
gp = 1
for j in range(9):
    b1 = teichmuller(1, p, 7) * gp
    b2 = teichmuller(2, p, 7) * gp
    w = p ** 2
    zn = pow(ainv, 3, pk)
    r1a = b1 % (p * w); r1b = b1 % w
    l11 = f2padic(lam(F(r1a, p * w)), pk)
    l12 = f2padic(lam(F(r1b, w)), pk)
    mu1r = zn * (l11 - l12 * ainv) % pk
    r2a = b2 % (p * w); r2b = b2 % w
    l21 = f2padic(lam(F(r2a, p * w)), pk)
    l22 = f2padic(lam(F(r2b, w)), pk)
    mu2r = zn * (l21 - l22 * ainv) % pk
    s_red = (mu1r + mu2r) % pk
    l11 = f2padic(lam(F(b1, p * w)), pk)
    l12 = f2padic(lam(F(b1, w)), pk)
    mu1w = zn * (l11 - l12 * ainv) % pk
    l21 = f2padic(lam(F(b2, p * w)), pk)
    l22 = f2padic(lam(F(b2, w)), pk)
    mu2w = zn * (l21 - l22 * ainv) % pk
    s_raw = (mu1w + mu2w) % pk
    print("%d | %d %d | %d %d %d | %d %d %d" % (j, b1, b2, mu1r, mu2r, s_red, mu1w, mu2w, s_raw))
    gp = gp * gamma

# 常数项: 归约版 vs 不归约版
tot_r = 0
tot_w = 0
gp = 1
for j in range(9):
    b1 = teichmuller(1, p, 7) * gp
    b2 = teichmuller(2, p, 7) * gp
    w = p ** 2
    zn = pow(ainv, 3, pk)
    l11 = f2padic(lam(F(b1 % (p * w), p * w)), pk)
    l12 = f2padic(lam(F(b1 % w, w)), pk)
    mu1r = zn * (l11 - l12 * ainv) % pk
    l21 = f2padic(lam(F(b2 % (p * w), p * w)), pk)
    l22 = f2padic(lam(F(b2 % w, w)), pk)
    mu2r = zn * (l21 - l22 * ainv) % pk
    tot_r = (tot_r + mu1r + mu2r) % pk
    l11 = f2padic(lam(F(b1, p * w)), pk)
    l12 = f2padic(lam(F(b1, w)), pk)
    mu1w = zn * (l11 - l12 * ainv) % pk
    l21 = f2padic(lam(F(b2, p * w)), pk)
    l22 = f2padic(lam(F(b2, w)), pk)
    mu2w = zn * (l21 - l22 * ainv) % pk
    tot_w = (tot_w + mu1w + mu2w) % pk
    gp = gp * gamma
print("Σ_j s_j (归约, mod 3⁷) =", tot_r, " mod 3⁵ =", tot_r % 243)
print("Σ_j s_j (不归约, mod 3⁷) =", tot_w, " mod 3⁵ =", tot_w % 243)
print("(1−1/α)²·(1/5) mod 3⁵ =", (1 - ainv) ** 2 % pk * f2padic(F(1, 5), pk) % 243)
