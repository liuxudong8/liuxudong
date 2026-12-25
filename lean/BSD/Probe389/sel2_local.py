# -*- coding: utf-8 -*-
"""389a1 |Sel2| 三次域复算 — 第 2 阶段 (B): 局部 Selmer 判定 (v3)
is_square_389 / is_square_2: A⊗Qp 平方判定 (分数系数 + 赋值 + Newton/枚举)
"""
from fractions import Fraction as Fr

def mul(p, q):
    c = [Fr(0)]*5
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            c[i+j] += a*b
    c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
    c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
    return [c[0], c[1], c[2]]

def add(p, q):
    return [p[i] + q[i] for i in range(3)]

def scale(p, s):
    return [x*s for x in p]

def spec(z, r):
    return z[0] + z[1]*r + z[2]*r*r

def inv_frac(z):
    """z 的乘法逆 (Fraction, 3x3 Cramer)"""
    a0, a1, a2 = z
    def coefs(q):
        c = [Fr(0)]*5
        for i, a in enumerate([a0, a1, a2]):
            for j, b in enumerate(q):
                c[i+j] += a*b
        c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
        c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
        return [c[0], c[1], c[2]]
    M = [[coefs([1,0,0])[i], coefs([0,1,0])[i], coefs([0,0,1])[i]] for i in range(3)]
    bv = [Fr(1), Fr(0), Fr(0)]
    def det3(A):
        return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
                - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
                + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))
    D = det3(M)
    if D == 0:
        raise ZeroDivisionError("non-invertible")
    sol = []
    for k in range(3):
        Mk = [row[:] for row in M]
        for i in range(3):
            Mk[i][k] = bv[i]
        sol.append(det3(Mk)/D)
    return sol

def v_p_frac(x, p):
    if x == 0:
        return None
    n, d = x.numerator, x.denominator
    v = 0
    while n % p == 0 and n != 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    return v

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p-1)//2, p) == 1 else -1

def sqrt_mod(a, p):
    """Tonelli-Shanks 平方根 mod p"""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p+1)//4, p)
    q = p - 1; s = 0
    while q % 2 == 0:
        q //= 2; s += 1
    if s == 1:
        return pow(a, (p+1)//4, p)
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s; c = pow(z, q, p); t = pow(a, q, p); r = pow(a, (q+1)//2, p)
    while t != 1:
        i = 0; t2 = t
        while t2 != 1:
            t2 = t2*t2 % p; i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m-i-1), p)
        m = i; c = b*b % p; t = t*c % p; r = r*b % p
    return r

def frac_mod(x, p):
    if x.denominator % p == 0:
        return None
    return (x.numerator % p) * pow(x.denominator % p, -1, p) % p

def congruent(x, y, p, K):
    for a, b in zip(x, y):
        d = a - b
        if d != 0:
            v = v_p_frac(d, p)
            if v is None or v < K:
                return False
    return True

def vP_of(z, p=389):
    w = [z[0] + z[1]*209 + z[2]*209**2,
         z[1] + 2*z[2]*209,
         z[2],
         Fr(0), Fr(0), Fr(0)]
    vP = None; src = None
    for j in range(6):
        vj = v_p_frac(w[j], p)
        if vj is None:
            continue
        cand = 2*vj + j
        if vP is None or cand < vP:
            vP = cand; src = j
    return vP, src

def reduce_Gbar(coef5):
    c = list(coef5)
    c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
    c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
    return [(c[0] % 389), (c[1] % 389), (c[2] % 389)]

def mul_bar(p, q):
    c = [0]*5
    for i in range(3):
        for j in range(3):
            c[i+j] += p[i]*q[j]
    return reduce_Gbar(c)

def is_square_389(z, K=3):
    zQ = spec(z, 358)
    vQ = v_p_frac(zQ, 389)
    vP, _ = vP_of(z)
    if vP is None or vQ is None:
        return False
    if vP % 2 == 1 or vQ % 2 == 1:
        return False
    if vP > 2*K or vQ > K:
        return False
    pi = [Fr(-209), Fr(1), Fr(0)]
    pinv = inv_frac(pi)
    w = z
    for _ in range(vP):
        w = mul(w, pinv)
    for _ in range(vQ):
        w = scale(w, Fr(1, 389))
    w209 = frac_mod(spec(w, 209), 389)
    w358 = frac_mod(spec(w, 358), 389)
    wder = frac_mod(w[1] + 2*w[2]*209, 389)
    if w209 is None or w358 is None or wder is None:
        return False
    if legendre(w209, 389) != 1 or legendre(w358, 389) != 1:
        return False
    rP = sqrt_mod(w209, 389)
    if rP is None or (rP*rP) % 389 != w209:
        return False
    rQ = sqrt_mod(w358, 389)
    if rQ is None or (rQ*rQ) % 389 != w358:
        return False
    Lq_den = (358 - 209)**2 % 389
    sq = reduce_Gbar([43681 % 389, -418 % 389, 1, 0, 0])
    Lq_poly = scale(sq, pow(Lq_den, -1, 389) % 389)
    one_Lq = [1 - Lq_poly[0], -Lq_poly[1], -Lq_poly[2]]
    wbar = [frac_mod(w[0], 389), frac_mod(w[1], 389), frac_mod(w[2], 389)]
    p1 = wder * pow(2*rP % 389, -1, 389) % 389
    for sP in (1, -1):
        for sQ in (1, -1):
            yP = [((sP)*(rP - 209*p1)) % 389, (sP*p1) % 389, 0]
            yQ = [(sQ*rQ) % 389, 0, 0]
            y0 = add(mul_bar(yP, one_Lq), mul_bar(yQ, Lq_poly))
            y0 = [x % 389 for x in y0]
            if mul_bar(y0, y0) != wbar:
                continue
            y = [Fr(x) for x in y0]
            for _ in range(K+1):
                y = scale(add(y, mul(w, inv_frac(y))), Fr(1, 2))
            if congruent(mul(y, y), w, 389, K):
                return True
    return False

def is_square_2(z, K=5):
    vs = [v_p_frac(c, 2) for c in z]
    m0 = 0
    for v in vs:
        if v is not None and v < 0 and -v > m0:
            m0 = -v
    zp = [c * Fr(2, 1)**m0 for c in z]
    zp = [int(c.numerator) for c in zp]
    vp = None
    for i, c in enumerate(zp):
        v2 = v_p_frac(c, 2)
        if v2 is None:
            continue
        cand = 3*v2 + i          # 2 完全分歧 e=3: v_P(2) = 3
        if vp is None or cand < vp:
            vp = cand
    if vp is None:
        return False
    if m0 % 2 == 1 or vp % 2 == 1:
        return False
    if vp > K:
        return False
    b = [Fr(0), Fr(1), Fr(0)]
    binv = inv_frac(b)
    w = z
    for _ in range(vp):
        w = mul(w, binv)
    m = 2**K
    for c0 in range(1, m, 2):
        for c1 in range(m):
            for c2 in range(m):
                y2 = mul([Fr(c0), Fr(c1), Fr(c2)], [Fr(c0), Fr(c1), Fr(c2)])
                if congruent(y2, w, 2, K):
                    return True
    return False

if __name__ == "__main__":
    print("== 判定自检 ==")
    one = [Fr(1), Fr(0), Fr(0)]
    b = [Fr(0), Fr(1), Fr(0)]
    b2 = mul(b, b)
    b4 = mul(b2, b2)
    for name, z in [("1", one), ("beta", b), ("beta^2", b2), ("beta^4", b4)]:
        r2 = is_square_2(z); r389 = is_square_389(z)
        print("  %s: p=2 %s, p=389 %s" % (name, r2, r389))
    z389 = [Fr(389), Fr(0), Fr(0)]
    print("  389: p=2 %s, p=389 %s" % (is_square_2(z389), is_square_389(z389)))
    two = [Fr(2), Fr(0), Fr(0)]
    print("  2: p=2 %s, p=389 %s" % (is_square_2(two), is_square_389(two)))
    gp = (-19, 16, 5)
    gpsq = mul([Fr(x) for x in gp], [Fr(x) for x in gp])
    print("  gamma_P^2: p=2 %s, p=389 %s" % (is_square_2(gpsq), is_square_389(gpsq)))
    u1 = (-7, 2, 1)
    u1sq = mul([Fr(x) for x in u1], [Fr(x) for x in u1])
    print("  u1^2: p=2 %s, p=389 %s" % (is_square_2(u1sq), is_square_389(u1sq)))
