# -*- coding: utf-8 -*-
"""
综合追踪: 逐项 μ/s_j/λ 值 + 分布恒等式检查 + T0 目标恒等式.
目标恒等式:  Σ_{j,a} μ(teich[a]·γ^j) 必须 ≡ (1−1/α)²·λ(0) mod 3^5 = 68.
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
K = len(free3)
phi = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam(r):
    w = expand_path(None, r, reps, Nv)
    w3 = class_coords(w, ech3, free3)
    return sum(phi[k] * w3[k] for k in range(K))

p, ap = 3, -1
n, prec = 3, 5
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

print("p=%d n=%d prec=%d padic_prec=%d pk=3^%d" % (p, n, prec, padic_prec, padic_prec))
print("alpha = %d, alpha_inv = %d, zn(alpha^-n) = %d" % (alpha, alpha_inv, zn))

# 目标恒等式数值
tgt = (1 - alpha_inv) ** 2 % pk * f2padic(F(1, 5), pk) % pk
print("目标 (1-1/alpha)^2·λ(0) mod 3^7 = %d  → mod 3^5 = %d  (Sage 期望 68)" % (tgt, tgt % (p ** 5)))

print("\n--- 逐项追踪 (j=0..8, a=1,2) ---")
total = 0
s_list = []
for j in range(p_power):
    gamma_power = pow(gamma, j)
    s = 0
    details = []
    for a in range(1, p):
        b = teich[a] * gamma_power
        rb27 = F(b % (p * w), p * w)
        rb9 = F(b % w, w)
        l1 = lam(rb27)
        l2 = lam(rb9)
        mu = zn * (f2padic(l1, pk) - f2padic(l2, pk) * alpha_inv) % pk
        s = (s + mu) % pk
        details.append((a, b, rb27, l1, rb9, l2, mu))
    s_list.append(s)
    total = (total + s) % pk
    for (a, b, rb27, l1, rb9, l2, mu) in details:
        print("j=%d a=%d b=%d  λ(%s)=%s  λ(%s)=%s  μ=%d" % (j, a, b, str(rb27), str(l1), str(rb9), str(l2), mu))
    print("    s_j = %d" % s)

print("\nΣ s_j = %d mod 3^7 → mod 3^5 = %d   (目标 68)" % (total, total % (p ** 5)))
print("差 (Σ−目标) = %d mod 3^7   [注意 562 = −alpha^{-1} mod 3^7?] " % ((total - tgt) % pk))
print("alpha_inv = %d,  −alpha_inv mod 3^7 = %d" % (alpha_inv, (-alpha_inv) % pk))

# 分布恒等式: a_p·f(r) = Σ_m f((r+m)/p) + f(pr)   (r=1/9, p=3, a_3=-1)
print("\n--- 分布恒等式检查 (r=1/9, p=3, a_3=-1) ---")
r = F(1, 9)
lhs = ap * lam(r)
rhs_terms = [lam((r + F(m)) / p) for m in range(p)]
rhs_terms.append(lam(p * r))
rhs = sum(rhs_terms)
print("a_p·f(1/9) = %s" % str(lhs))
print("Σ_m f((1/9+m)/3) = %s" % " + ".join(str(x) for x in rhs_terms[:-1]))
print("+ f(1/3) = %s" % str(rhs_terms[-1]))
print("右边 = %s   → 成立? %s" % (str(rhs), str(lhs == rhs)))

# 分布恒等式另一形式: (a_p - 1)·f(r) = Σ_{m=1}^{p-1} f((r+m)/p) + f(r/p) - f(pr)?  不标准, 跳过

# 检查另一 r
print("\n--- 分布恒等式检查 (r=0, p=3) ---")
r = F(0)
lhs = ap * lam(r)
rhs_terms = [lam((r + F(m)) / p) for m in range(p)]
rhs_terms.append(lam(p * r))
rhs = sum(rhs_terms)
print("a_p·f(0) = %s" % str(lhs))
print("Σ_m f(m/3) = %s" % " + ".join(str(x) for x in rhs_terms[:-1]))
print("+ f(0) = %s" % str(rhs_terms[-1]))
print("右边 = %s   → 成立? %s" % (str(rhs), str(lhs == rhs)))
