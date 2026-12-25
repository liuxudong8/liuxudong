# -*- coding: utf-8 -*-
"""最小测试: expand_infinity 对 -3/11 (r'=8/11, 连分数 [0;1,2,1,2], q:1,3,4,11)."""
import math
from fractions import Fraction as F

def modinv(a, m):
    return pow(a % m, m - 2, m)

def norm(c, d, Nv):
    c %= Nv; d %= Nv
    if d == 0:
        return (1, 0)
    return (c * modinv(d, Nv) % Nv, 1)

def expand_infinity(r_num, r_den, Nv):
    reps = [(c, 1) for c in range(Nv)] + [(1, 0)]
    idx = {g: i for i, g in enumerate(reps)}
    n = len(reps)
    coords = [F(0)] * n
    coords[idx[norm(0, 1, Nv)]] -= F(1)
    r = F(r_num, r_den)
    rp = r - math.floor(r)
    print("r=%s floor=%s r'=%s" % (r, math.floor(r), rp))
    if rp == 0:
        return coords, reps, idx
    a, b = rp.numerator, rp.denominator
    u, v = a, b
    terms = []
    while v != 0:
        qk = u // v
        terms.append(qk)
        u, v = v, u - qk * v
    print("terms:", terms)
    q_jm2, q_jm1 = F(0), F(1)
    sign = 1
    for j in range(1, len(terms)):
        ai = terms[j]
        qj = ai * q_jm1 + q_jm2
        print("    [state] j=%d ai=%d qm2=%s qm1=%s -> qj=%s" % (j, ai, q_jm2, q_jm1, qj))
        q_jm2, q_jm1 = q_jm1, qj
        t = norm(int(qj), int(q_jm2), Nv)
        print("  j=%d ai=%d q_j=%s -> %s  sign %d" % (j, ai, qj, t, sign))
        coords[idx[t]] += F(sign)
        sign = -sign
    return coords, reps, idx

coords, reps, idx = expand_infinity(-3, 11, 11)
print("chain (-3/11):")
for i, v in enumerate(coords):
    if v != 0:
        print("   %s : %s" % (reps[i], v))
