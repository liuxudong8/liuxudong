# -*- coding: utf-8 -*-
"""读取 n=1 theta 输出, 计算 Theta_{E/K,1}(T) mod (11, T^11), 对比 CH22 靶 mod 11.
Theta(T) = alpha^{-2} * Sum_{i=0}^{10} Sum_{a=1}^{10} (alpha*f({0,a/11}) - f({0,x2/121})) * (1+T)^i  mod 11
"""
import re
from math import comb

p, n = 11, 1
MOD = p  # 11
TRUNC = p

alpha = 7 % MOD          # alpha mod 11 = a_p = -4 ≡ 7
alpha_inv2 = pow(alpha, -2, MOD)  # 7^{-2} mod 11 = 8^2? 7^{-1}=8, 8^2=64≡9

f1, f2 = {}, {}
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_n1_out.txt", encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
        if m:
            i, a, lvl, c, d, val = map(int, m.groups())
            (f1 if lvl == 1 else f2)[(i, a)] = val

print("计数: f1=%d f2=%d, alpha_inv2=%d" % (len(f1), len(f2), alpha_inv2))
assert len(f1) == p * (p - 1) and len(f2) == p * (p - 1)

coef = [0] * TRUNC
for i in range(p):
    for a in range(1, p):
        diff = (alpha * f1[(i, a)] - f2[(i, a)]) % MOD
        for k in range(TRUNC):
            coef[k] = (coef[k] + diff * (comb(i, k) % MOD)) % MOD
for k in range(TRUNC):
    coef[k] = (coef[k] * alpha_inv2) % MOD

# CH22 靶 mod 11: 10T^2+69T^3+T^4+103T^5+106T^6+66T^7+11T^8+55T^9+110T^10
target11 = {k: (v % MOD) for k, v in {2: 10, 3: 69, 4: 1, 5: 103, 6: 106, 7: 66, 8: 11, 9: 55, 10: 110}.items()}
print("\nTheta_{E/K,1}(T) mod (11, T^11):")
ok = True
for k in range(TRUNC):
    t = target11.get(k)
    mark = ""
    if t is not None:
        mark = "OK" if coef[k] == t else "MISMATCH (target %d)" % t
        if coef[k] != t:
            ok = False
    print("  T^%-2d coef=%3d  %s" % (k, coef[k], mark))
print("\n结果:", "命中 CH22 靶 mod 11" if ok else "未命中")
