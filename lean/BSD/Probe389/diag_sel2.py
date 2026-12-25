# -*- coding: utf-8 -*-
"""diag_sel2.py — |Sel2| 判定诊断：打印每个 d 在 p=2 / p=389 的 witness 与判定细节"""
from fractions import Fraction

def g(x): return 4*x**3 + 4*x**2 - 8*x + 1

def vp_of(r, p):
    num = abs(r.numerator); den = abs(r.denominator)
    v = 0
    while num % p == 0 and num > 0:
        num //= p; v += 1
    while den % p == 0:
        den //= p; v -= 1
    return v

def q2_sq_detail(c):
    v = vp_of(c, 2)
    if v % 2 != 0:
        return (False, f"v2={v} odd")
    u = c / Fraction(2)**v
    um = (u.numerator % 8) * pow(u.denominator % 8, -1, 8) % 8
    return (um == 1, f"v2={v}, unit mod8={um}")

def q389_sq_detail(c):
    v = vp_of(c, 389)
    if v % 2 != 0:
        return (False, f"v389={v} odd")
    u = c / Fraction(389)**v
    pnum = u.numerator % 389; pden = u.denominator % 389
    r = (pnum * pow(pden, 389-2, 389)) % 389
    leg = pow(r, 194, 389)
    return (leg == 1, f"v389={v}, unit mod389={r}, legendre={leg}")

# g mod 389 的重根 r
r = None
for x in range(389):
    if g(x) % 389 == 0 and (12*x*x + 8*x - 8) % 389 == 0:
        r = x; break
print(f"g mod 389 重根 r = {r}")
if r is not None:
    k = (g(r)//389) % 389
    print(f"g(r)/389 mod 389 = {k}, legendre((g(r)/389)|389) = {pow(k,194,389)}")

print("\n--- p=2 判定: 找 witness x = a/2^n (n<=5, a<2^{n+6}) ---")
for d in [1, -1, 2, -2, 389, -389, 778, -778]:
    found = None
    for n in range(0, 6):
        den = 2**n
        for a in range(0, 2**(n+6)):
            x = Fraction(a, den)
            ok, det = q2_sq_detail(g(x)/d)
            if ok:
                found = (n, a, str(x), det)
                break
        if found: break
    print(f"d={d:5d}: {'OK  witness x='+str(found) if found else 'FAIL'}")

print("\n--- p=389 判定: 找 witness x in [0,389^2) ---")
for d in [1, -1, 2, -2, 389, -389, 778, -778]:
    found = None
    for x in range(389*389):
        ok, det = q389_sq_detail(Fraction(g(x), d))
        if ok:
            found = (x, g(x), det)
            break
    print(f"d={d:5d}: {'OK  witness x='+str(found) if found else 'FAIL'}")
