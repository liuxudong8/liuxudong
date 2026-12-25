# -*- coding: utf-8 -*-
"""读取 theta_389a1_11_out.txt, 计算 Theta_{E/K,2}(T) mod (11^2, T^11), 对比 CH22 Table 1 靶.
公式: Theta(T) = alpha^{-3} * Sum_{i=0}^{120} Sum_{a=1}^{10} (alpha*f2(i,a) - f3(i,a)) * (1+T)^i
       mod 121, T^11 截断.
"""
import re
from math import comb

p, n = 11, 2
p2, p3 = p ** 2, p ** 3
MOD = p ** 2  # 121
TRUNC = p    # T^p 截断 (mod T^11)

# alpha: Hensel 根 x^2 - a_11 x + 11 = x^2 + 4x + 11, alpha ≡ a_11 = -4 ≡ 7 mod 11
# alpha mod 121 = 29 (验证 29^2+4*29+11 = 242 ≡ 0 mod 121)
alpha = 29
alpha_inv3 = pow(alpha, -3, MOD)  # alpha^{-3} mod 121 = 105

f2 = {}  # (i,a) -> f(P_2)
f3 = {}  # (i,a) -> f(P_3)
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_out.txt", encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
        if m:
            i, a, lvl, c, d, val = int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)), int(m.group(6))
            if lvl == 2:
                f2[(i, a)] = val
            else:
                f3[(i, a)] = val

print("点计数: f2=%d, f3=%d" % (len(f2), len(f3)))
assert len(f2) == p ** n * (p - 1) and len(f3) == p ** n * (p - 1), "点缺失"

# 二项式 (1+T)^i mod T^11: 系数 C(i,k) mod 121
def binom_coeff(i, k, mod):
    return comb(i, k) % mod

# 求和: coef[k] = alpha^{-3} * Sum_{i,a} (alpha*f2 - f3) * C(i,k)  mod 121
coef = [0] * TRUNC
for (i, a) in f2:
    diff = (alpha * f2[(i, a)] - f3[(i, a)]) % MOD
    if diff:
        for k in range(TRUNC):
            coef[k] = (coef[k] + diff * binom_coeff(i, k, MOD)) % MOD
for k in range(TRUNC):
    coef[k] = (coef[k] * alpha_inv3) % MOD

target = {0: 0, 1: 0, 2: 10, 3: 69, 4: 1, 5: 103, 6: 106, 7: 66, 8: 11, 9: 55, 10: 110}
print("\nTheta_{E/K,2}(T) mod (121, T^11):")
ok = True
for k in range(TRUNC):
    t = target.get(k, None)
    mark = ""
    if t is not None:
        mark = "OK" if coef[k] == t else ("MISMATCH (target %d)" % t)
        if coef[k] != t:
            ok = False
    print("  T^%-2d coef=%4d  %s" % (k, coef[k], mark))
print("\n结果:", "命中 CH22 Table 1 靶" if ok else "未命中")
