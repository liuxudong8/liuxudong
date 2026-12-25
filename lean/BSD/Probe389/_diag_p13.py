# -*- coding: utf-8 -*-
"""诊断: p=13 series(13) T^0 部分和分解.
数学预期: L_p(0) = 0 (rank 2 ⟹ L(E,1)=0) ⟹ T^0 应 ≡ 0 mod 13^5.
若 Σ_j s_j mod 13^7 ≠ 0: measure/求值语义问题; 若 = 0: series_lp 内部问题.
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import f2padic, modinv, alpha_ordinary, teichmuller

p, ap, n, prec = 13, -3, 3, 5
padic_prec = 7
pk = p ** padic_prec
w = p ** (n - 1)
pd, pw = p ** n, w
gamma = 1 + p

pari_d, pari_w = {}, {}
with open(r"C:\proj2\BSD\Probe389\ms389a1_series%d_out.txt" % p, encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line)
        if m:
            r = F(int(m.group(4)), int(m.group(5)))
            val = F(m.group(6))
            (pari_d if m.group(3) == str(pd) else pari_w)[r] = val

def lam(r):
    return (pari_d if r.denominator == pd else pari_w)[r]

alpha = alpha_ordinary(ap, p, padic_prec)
alpha_inv = modinv(alpha, pk)
zn = pow(alpha_inv, n, pk)
print("p=%d: alpha = %d mod %d | alpha_inv = %d | z = alpha^-%d = %d" % (p, alpha, pk, alpha_inv, n, zn))
print("alpha mod p =", alpha % p)

total = 0
p_power = p ** (n - 1)
gp = 1
for j in range(p_power):
    s = 0
    for a in range(1, p):
        b = teichmuller(a, p, padic_prec) * gp
        l1 = f2padic(lam(F(b % (p * w), p * w)), pk)
        l2 = f2padic(lam(F(b % w, w)), pk)
        mu = zn * (l1 - l2 * alpha_inv) % pk
        s = (s + mu) % pk
    total = (total + s) % pk
    if j < 3 or j >= p_power - 2:
        print("j=%d: s_j = %d" % (j, s))
    gp = gp * gamma

print("Σ_j s_j mod 13^7 =", total)
print("Σ_j s_j mod 13^5 =", total % (p ** 5))
print("Σ_j s_j mod 13^2 =", total % (p ** 2))
