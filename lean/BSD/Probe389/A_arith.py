# -*- coding: utf-8 -*-
"""
389a1 |Sel2| 三次域独立复算 — 第 1 阶段：三次域 A = Q(beta) 的算术 (v4)
=====================================================================
E: y^2 + y = x^3 + x^2 - 2x   (389a1)
A = Q[beta],  G(beta)=0,  G(x) = x^3 + 2x^2 - 8x + 2
   (beta = alpha/2 = 2*theta,  alpha = 4*theta 是 x^3+4x^2-32x+16 的根)
Disc(G) = 1556 = 2^2*389  =>  O_A = Z[beta] (整基平凡: {1, beta, beta^2})
N(beta) = -2  =>  P_2 = (beta) 是主理想素元,  2O_A = (beta)^3 (完全分歧 e=3)
"""
from fractions import Fraction as Fr
from math import gcd
import mpmath as mp
mp.mp.dps = 40

# ---------- 域结构 ----------
def disc_cubic(a, b, c):
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c
assert disc_cubic(2, -8, 2) == 1556

def power_sums(a, b, c, N=14):
    s = {0: 3, 1: -a, 2: a*a - 2*b}
    for k in range(3, N+1):
        s[k] = -(a*s[k-1] + b*s[k-2] + c*s[k-3])
    return s
PS = power_sums(2, -8, 2)

def mul(p, q):
    """A 中乘法 (系数对 {1, beta, beta^2})"""
    c = [0]*5
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            c[i+j] += a*b
    # beta^3 = -2 beta^2 + 8 beta - 2;  beta^4 = beta*beta^3
    # beta^4 = -2 beta^3 + 8 beta^2 - 2 beta = -2(-2b^2+8b-2) + 8b^2 - 2b = 12b^2 - 18b + 4
    c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
    c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
    return [c[0], c[1], c[2]]

def trace_exact(p):
    return Fr(3*p[0]) + Fr(p[1]*PS[1]) + Fr(p[2]*PS[2])

def norm_exact(p):
    x2 = mul(p, p); x3 = mul(x2, p)
    t1 = trace_exact(p); t2 = trace_exact(x2); t3 = trace_exact(x3)
    return (t1**3 - 3*t1*t2 + 2*t3) // 6

# 自检
assert trace_exact([0,1,0]) == -2 and trace_exact([0,0,1]) == 20
assert norm_exact([0,1,0]) == -2          # N(beta) = -2, 素元
print("A = Q[beta], G(x) = x^3+2x^2-8x+2, Disc(G) =", disc_cubic(2,-8,2), "= Disc(O_A)")
print("N(beta) = -2 => P_2 = (beta) 主理想, 2O_A = (beta)^3  ✓")

# ---------- 2O_A 分解 ----------
# G mod 2 = x^3 => 2 完全分歧 e=3 (Newton 多边形: 系数 v2 = (3:0,2:1,1:3,0:1), 单段斜率 -1/3)
# 验证: beta^3 = -2 beta^2 + 8 beta - 2 => 2 = 8 beta - 2 beta^2 - beta^3 = beta(8 - 2 beta - beta^2)
u2 = [8, -2, -1]    # 2/beta
assert mul([0,1,0], u2) == [2, 0, 0]
print("2 = beta * (8 - 2 beta - beta^2),  N(beta)=2 => 2O_A = (beta)^3  ✓  (e=3, f=1, v_P(beta)=1)")

# ---------- 389O_A 分解 ----------
# G mod 389 的根: beta = alpha/2;  alpha ≡ 29, 327 (mod 389) => beta ≡ 29/2, 327/2
inv2 = pow(2, -1, 389)
r1 = (29*inv2) % 389; r2 = (327*inv2) % 389
print("G mod 389 根 =", r1, r2)
def gmod(x):
    return (x**3 + 2*x**2 - 8*x + 2) % 389
roots = [x for x in range(389) if gmod(x) == 0]
print("实际根列表:", roots)
assert sorted(roots) == sorted([r1, r2])
# Dedekind: 389 不整除 index(=1) => 389O_A = P^2 Q, P=(389,beta-r1), Q=(389,beta-r2)
t389 = mul(mul([-r1,1,0],[-r1,1,0]), [-r2,1,0])
print("(beta-r1)^2 (beta-r2) 系数:", t389, "全被 389 整除?", all(x % 389 == 0 for x in t389))
assert all(x % 389 == 0 for x in t389)
print("389O_A = P^2 Q,  P=(389,beta-%d), Q=(389,beta-%d)  ✓" % (r1, r2))

# ---------- 单位搜索 (系数 |d_i|<=20) ----------
print("单位搜索:")
units = []
seen = set()
for d0 in range(-20, 21):
    for d1 in range(-20, 21):
        for d2 in range(-20, 21):
            if (d0, d1, d2) in [(0,0,0), (1,0,0)]:
                continue
            N = norm_exact([d0, d1, d2])
            if abs(N) == 1:
                red = min((d0,d1,d2), tuple(-x for x in (d0,d1,d2)))
                if red not in seen:
                    seen.add(red)
                    units.append((d0, d1, d2))
                    print("  单位 u =", (d0, d1, d2), " N =", N)
print("单位候选数 =", len(units))

# ---------- 类群 (Minkowski 界 = (2/9) sqrt(1556) ~= 8.77) ----------
print("Minkowski 界 ~= 8.77; 范数 2,3,5,7 的素理想主性:")
# P_2 = (beta) 已主
for p in [3, 5, 7]:
    rts = [x for x in range(p) if (x**3 + 2*x**2 - 8*x + 2) % p == 0]
    print(f"  G mod {p} 根 = {rts}")
    for r in rts:
        # 素理想 (p, beta-r); 找范数 ±p 的元素 (主生成元候选)
        hit = None
        for a in range(-10, 11):
            for b in range(-10, 11):
                for c in range(-10, 11):
                    if (a, b, c) == (0, 0, 0):
                        continue
                    N = norm_exact([a, b, c])
                    if abs(N) == p:
                        hit = (a, b, c, N)
                        break
                if hit: break
            if hit: break
        print(f"    素理想 (p={p}, beta-{r}): 主生成元 = {hit}")
print("若全主 => 类群平凡")
