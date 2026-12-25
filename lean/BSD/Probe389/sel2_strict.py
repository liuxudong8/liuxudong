# -*- coding: utf-8 -*-
"""严格平方判定器 v2 (Newton 提升) — 对比定位 sel2_local 的误判
A = Q(beta), G(x) = x^3+2x^2-8x+2, 2O_A = (beta)^3 (完全分歧 e=3)
389O_A = P^2 Q,  P = (389, beta-209) [e=2],  Q = (389, beta-358) [e=1]
"""
from fractions import Fraction as Fr
import sel2_local as L

def mul(p, q):
    return L.mul(p, q)

def add(p, q):
    return L.add(p, q)

def scale(p, s):
    return L.scale(p, s)

def inv(z):
    return L.inv_frac(z)

def vp(x, p):
    if x == 0:
        return None
    num = abs(x.numerator); den = abs(x.denominator)
    v = 0
    while num % p == 0 and num > 0:
        num //= p; v += 1
    while den % p == 0:
        den //= p; v -= 1
    return v

def congruent(x, y, p, K):
    for a, b in zip(x, y):
        d = a - b
        if d != 0:
            v = vp(d, p)
            if v is None or v < K:
                return False
    return True

# ---------------- p=2: 完全分歧 e=3, 2O_A=(beta)^3 ----------------
def newton_sqrt_2(w, K=7):
    """w 单位 (v_P(w)=0), 求 y: y^2 ≡ w mod 2^K. 返回 y 或 None"""
    # 约化: O_A/2 = F2[eps]/eps^3. 单位平方像 = {1, 1+eps^2}
    wb = [x % 2 for x in w]
    if wb == [1, 0, 0]:
        y = [Fr(1), Fr(0), Fr(0)]
    elif wb == [1, 0, 1]:
        y = [Fr(1), Fr(1), Fr(0)]   # (1+eps)^2 = 1+eps^2
    else:
        return None
    # Newton 提升: y_{n+1} = (y_n + w/y_n)/2, 每步在 2-adic 收敛 (w 单位)
    for _ in range(K + 3):
        yinv = inv(y)
        y = scale(add(y, mul(w, yinv)), Fr(1, 2))
    if congruent(mul(y, y), w, 2, K):
        return y
    return None

def is_square_2_strict(z, K=7):
    """z ∈ A*² in A⊗Q2"""
    m0 = 0
    for c in z:
        v = vp(c, 2)
        if v is not None and v < 0 and -v > m0:
            m0 = -v
    zp = [c * Fr(2)**m0 for c in z]
    vp_min = None
    for i, c in enumerate(zp):
        v2 = vp(c, 2)
        if v2 is None:
            continue
        cand = 3*v2 + i
        if vp_min is None or cand < vp_min:
            vp_min = cand
    if vp_min is None:
        return False
    if m0 % 2 == 1 or vp_min % 2 == 1:
        return False
    b = [Fr(0), Fr(1), Fr(0)]
    binv = inv(b)
    w = z
    for _ in range(vp_min):
        w = mul(w, binv)
    return newton_sqrt_2(w, K) is not None

# ---------------- p=389: P^2 Q ----------------
def newton_sqrt_389(w, K=4):
    """w 单位 (v_P=0, v_Q=0), 求 y: y^2 ≡ w mod 389^K. P 侧 e=2 (Newton 需注意)"""
    wP = L.frac_mod(L.spec(w, 209), 389)
    wQ = L.frac_mod(L.spec(w, 358), 389)
    wder = L.frac_mod(w[1] + 2*w[2]*209, 389)
    if wP is None or wQ is None or wder is None:
        return None
    if L.legendre(wP, 389) != 1 or L.legendre(wQ, 389) != 1:
        return None
    rP = L.sqrt_mod(wP, 389)
    rQ = L.sqrt_mod(wQ, 389)
    # 构造 y0 mod 389: P 侧 (ramified e=2, 需导数值) + Q 侧
    # y0 的 P 侧: 在 O_A/P^2 上平方根提升: yP = rP + p1*(beta-209)
    #   w = y^2 mod P^2: w'(209) = 2*y(209)*y'(209) -> y'(209) = w'(209)/(2*rP)
    p1 = wder * pow(2*rP % 389, -1, 389) % 389
    for sP in (1, -1):
        for sQ in (1, -1):
            yP = [((sP)*(rP - 209*p1)) % 389, (sP*p1) % 389, 0]
            yQ = [(sQ*rQ) % 389, 0, 0]
            Lq_den = (358 - 209)**2 % 389
            sq = L.reduce_Gbar([43681 % 389, -418 % 389, 1, 0, 0])
            Lq_poly = L.scale(sq, pow(Lq_den, -1, 389) % 389)
            one_Lq = [1 - Lq_poly[0], -Lq_poly[1], -Lq_poly[2]]
            y0 = L.add(L.mul_bar(yP, one_Lq), L.mul_bar(yQ, Lq_poly))
            y0 = [x % 389 for x in y0]
            if L.mul_bar(y0, y0) != [x % 389 for x in w]:
                continue
            y = [Fr(x) for x in y0]
            for _ in range(K + 3):
                yinv = inv(y)
                y = scale(add(y, mul(w, yinv)), Fr(1, 2))
            if congruent(mul(y, y), w, 389, K):
                return y
    return None

def is_square_389_strict(z, K=4):
    zQ = L.spec(z, 358)
    vQ = vp(zQ, 389)
    vP, _ = L.vP_of(z)
    if vP is None or vQ is None:
        return False
    if vP % 2 == 1 or vQ % 2 == 1:
        return False
    if vP > 2*K or vQ > K:
        return False
    pi = [Fr(-209), Fr(1), Fr(0)]
    pinv = inv(pi)
    w = z
    for _ in range(vP):
        w = mul(w, pinv)
    for _ in range(vQ):
        w = scale(w, Fr(1, 389))
    return newton_sqrt_389(w, K) is not None

if __name__ == "__main__":
    one = [Fr(1), Fr(0), Fr(0)]
    b = [Fr(0), Fr(1), Fr(0)]
    b2 = mul(b, b)
    b4 = mul(b2, b2)
    print("== 严格判定自检 (对比 sel2_local) ==")
    for name, z in [("1", one), ("beta", b), ("beta^2", b2), ("beta^4", b4)]:
        r2s = is_square_2_strict(z); r2 = L.is_square_2(z)
        r389s = is_square_389_strict(z); r389 = L.is_square_389(z)
        flag = "  <-- 不一致!" if (r2s != r2 or r389s != r389) else ""
        print("  %s: p=2 strict=%s old=%s | p=389 strict=%s old=%s%s" % (name, r2s, r2, r389s, r389, flag))
    z389 = [Fr(389), Fr(0), Fr(0)]
    two = [Fr(2), Fr(0), Fr(0)]
    for name, z in [("389", z389), ("2", two)]:
        r2s = is_square_2_strict(z); r2 = L.is_square_2(z)
        r389s = is_square_389_strict(z); r389 = L.is_square_389(z)
        flag = "  <-- 不一致!" if (r2s != r2 or r389s != r389) else ""
        print("  %s: p=2 strict=%s old=%s | p=389 strict=%s old=%s%s" % (name, r2s, r2, r389s, r389, flag))
