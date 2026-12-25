# -*- coding: utf-8 -*-
"""389a1 |Sel2| 独立复算 — ℚ(S,2) 侧标准 2-descent
E: y^2 = x^3 + x^2 - 2x = x(x-1)(x+2),  E[2](Q) = (Z/2)^2 (x=0,1,-2)
类空间: delta = (d1,d2) in Q(S,2)^2,  S = {2, 389}
  覆盖: d1 u^2 = x, d2 v^2 = x-1, d3 w^2 = x+2,  d3 = 1/(d1 d2)  (类)
局部可解(素数 p): ∃ x ∈ Qp: x/d1, (x-1)/d2, (x+2)/d3 ∈ Qp*²
无穷点: 符号条件 (实点)
delta ∈ Sel2 <=> 处处局部可解. 期望 |Sel2| = 4 (Magma: 2-Selmer rank 2)
"""
from fractions import Fraction as Fr

# 类空间: S = 坏素点 {389} ∪ {2} ∪ {p | ∏(e_i-e_j)} = {2,3,389}
# e = (0, 1, -2): 差 (0-1)(0+2)(1+2) = -6 -> 3 | 差
S2 = [1, -1, 2, -2, 3, -3, 6, -6, 389, -389, 778, -778, 1167, -1167, 2334, -2334]
print(f"ℚ(S,2) 类数: {len(S2)}")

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

def leg(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p-1)//2, p) == 1 else -1

def is_sq_qp(x, p):
    """x ∈ Qp 是平方"""
    if x == 0:
        return True
    v = vp(x, p)
    if v is None or v % 2 != 0:
        return False
    u = x / Fr(p)**v
    if p == 2:
        um = (u.numerator % 8) * pow(u.denominator % 8, -1, 8) % 8
        return um == 1
    r = (u.numerator % p) * pow(u.denominator % p, -1, p) % p
    return leg(r, p) == 1

def loc_p(d1, d2, p, xrange):
    d3 = 1  # d1*d2*d3 = 1 类 -> d3 = 1/(d1 d2) 的类; 用 (x+2)/d3 平方 <=> (x+2)*(d1*d2) 平方 (类意义)
    # 直接用类: 需 x/d1, (x-1)/d2, (x+2)*d1*d2 全平方
    for x in xrange:
        if is_sq_qp(Fr(x, 1)/Fr(d1), p) and is_sq_qp(Fr(x-1, 1)/Fr(d2), p) and is_sq_qp(Fr(x+2, 1)*Fr(d1)*Fr(d2), p):
            return True
    return False

def loc_oo(d1, d2):
    """实点: 需 ∃ x ∈ R: x/d1 ≥ 0, (x-1)/d2 ≥ 0, (x+2)/d3 ≥ 0 (类意义 d3=1/(d1d2))
    且 x(x-1)(x+2) ≥ 0 自动 (d1 d2 d3 = 1). 区间 (-∞,-2),(-2,0),(0,1),(1,∞) + 端点
    端点 x=-2,0,1: 对应 2-torsion (y=0): x/d1=0 或 x-1=0 或 x+2=0 -> 0 是平方, 检查其余"""
    d3 = 1  # 符号条件用 d1,d2 及 d3=1/(d1d2) 的符号
    sg = lambda n: 1 if n > 0 else (-1 if n < 0 else 0)
    for x in [-3, -1, Fr(1, 2), 2, -2, 0, 1]:
        x = float(x)
        ok = True
        for (num, dn) in [(x, d1), (x-1, d2), (x+2, d1*d2)]:   # (x+2)/d3 = (x+2)*d1*d2
            if num < 0 and dn > 0 or num > 0 and dn < 0:
                ok = False; break
            if num == 0:
                continue
        if ok:
            return True
    return False

# p=2 的 x 枚举: x = a/2^n, n<=6, a ∈ [0, 2^(n+6)); 用 ℤ2 代表 + 分数
X2 = []
for n in range(0, 7):
    for a in range(-16, 2**(n+5)):
        X2.append(Fr(a, 2**n))
X2 += [Fr(-2), Fr(-1), Fr(0), Fr(1)]      # 2-torsion 特解 x = -2, 0, 1 及代表
# p=389 的 x 枚举: x ∈ ℤ389 代表 [0, 389) + 2-torsion 特解
X389 = [Fr(x, 1) for x in range(389)]
X389 += [Fr(-2), Fr(-1), Fr(0), Fr(1)]
# p=3 的 x 枚举: x mod 9 代表 + 2-torsion 特解
X3 = [Fr(x, 1) for x in range(9)]
X3 += [Fr(-2), Fr(-1), Fr(0), Fr(1)]

print("== ℚ(S,2) 标准 2-descent: |Sel2(389a1)| ==")
sel = [(1, 1)]   # δ(O): 平凡类恒可解 (O 点 x=∞)
for d1 in S2:
    for d2 in S2:
        if (d1, d2) == (1, 1):
            continue
        ok2 = loc_p(d1, d2, 2, X2)
        ok3 = loc_p(d1, d2, 3, X3)
        ok389 = loc_p(d1, d2, 389, X389)
        okoo = loc_oo(d1, d2)
        if ok2 and ok3 and ok389 and okoo:
            sel.append((d1, d2))
print(f"局部可解 (2, 389, ∞) 的 (d1,d2) 数: {len(sel)}")
for s in sel:
    print("   ", s)
print(f"|Sel2| = {len(sel)}  (含 (1,1) 平凡类: {'是' if (1,1) in sel else '否'})")
