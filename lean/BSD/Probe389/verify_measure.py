# -*- coding: utf-8 -*-
"""测度全质量恒等式: Σ_{b∈(ℤ/p^n)^×} μ(b,n) = (1−1/α)²·L(E,1)/Ω (对 11a1: L/Ω = 1/5).
验证 n=2,3 两档 + 与 Sage series 常数项 68 mod 243 对照."""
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

p = 3
pk = 3 ** 9   # 高精度基准
alpha = alpha_ordinary(-1, p, 9)
ainv = modinv(alpha, pk)
print("α mod 3⁹ =", alpha)

def mu(b, n):
    """μ(b, n) = α^{-n}(λ⁺(b/p^n) − λ⁺(b/p^{n-1})/α), 模 pk."""
    zn = pow(ainv, n, pk)
    w = p ** (n - 1)
    l1 = f2padic(lv(F(b, p * w)), pk)
    l2 = f2padic(lv(F(b, w)), pk)
    return zn * (l1 - l2 * ainv) % pk

for n in (2, 3):
    total = 0
    for b in range(1, p ** n):
        if b % p == 0:
            continue
        total = (total + mu(b, n)) % pk
    theory = (1 - ainv) ** 2 % pk * f2padic(F(1, 5), pk) % pk
    print("n=%d: Σ μ(b,n) mod 3⁹ = %d   理论 (1−1/α)²·(1/5) = %d   一致: %s" %
          (n, total, theory, total == theory))
    print("       mod 3⁵ =", total % 243, " (Sage series 常数项 = 68)")

# 分开看: n=3 的 Σ λ⁺(b/27) 与 Σ λ⁺(b/9)
S27 = sum(lv(F(b, 27)) for b in range(1, 27) if b % 3 != 0)
S9 = sum(lv(F(b, 9)) for b in range(1, 9) if b % 3 != 0)
S3 = sum(lv(F(b, 3)) for b in range(1, 3))
print("\nΣ_{b∈(ℤ/27)^×} λ⁺(b/27) =", S27)
print("Σ_{b∈(ℤ/9)^×} λ⁺(b/9) =", S9)
print("Σ_{b∈(ℤ/3)^×} λ⁺(b/3) =", S3)
print("α^{-3}(S27 − S9/α) mod 3⁹ =", pow(ainv, 3, pk) * (f2padic(S27, pk) - f2padic(S9, pk) * ainv) % pk)
