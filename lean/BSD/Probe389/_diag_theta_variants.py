# -*- coding: utf-8 -*-
"""theta 复刻变体矩阵: 在已缓存 f2/f3 数据上快速测试约定变体, 找命中 CH22 靶的组合.
基准: x = a*u^i, 权重 (1+T)^i, diff = alpha*f(P_n) - f(P_{n+1}), {0, x/p^n}.
变体轴: u 指数方向, x 逆, 差分符号, 路径方向, 权重方向.
"""
import re
from math import comb

p, n = 11, 2
p2, p3 = p ** 2, p ** 3
MOD = p ** 2
TRUNC = p
alpha = 29
alpha_inv3 = pow(alpha, -3, MOD)

f2, f3 = {}, {}
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_out.txt", encoding="utf-8") as fh:
    for line in fh:
        m = re.match(r"i=(\d+) a=(\d+) f(\d)=(\d+)/(\d+)=\s*(-?\d+)", line.strip())
        if m:
            i, a, lvl, c, d, val = map(int, m.groups())
            (f2 if lvl == 2 else f3)[(i, a)] = val

# 阶: 12 mod 121 的阶 = 11; 12 mod 1331 的阶 = 121
ord2 = 11
ord3 = 121

def binom(i, k):
    return comb(i % (p ** n), k) % MOD  # i 周期 121

def val_of(fdict, i, a, uexp, xinv, layer):
    """返回 f({0, (a*u^{uexp})^{±1} mod p^layer / p^layer})."""
    mod = p ** layer
    x = (a * pow(12, uexp, mod)) % mod
    if xinv:
        x = pow(x, -1, mod)
    # 需要缓存里有对应 (i', a'): a' = a 或 a^{-1}, uexp' ≡ uexp mod 阶
    # 直接查: fdict 以枚举 i(0..120) 为键. 找 i' 使 12^{i'} ≡ 12^{uexp} (mod 层), a' 匹配.
    if xinv:
        a2 = pow(a, -1, p)  # a^{-1} mod 11, 1..10
    else:
        a2 = a
    # 找 i' ∈ 0..120: (a2 * 12^{i'}) % mod == x
    # 由于缓存 i'=0..120 全覆盖所有 (a', 层单位), 直接枚举找
    for i2 in range(p ** n):
        if (a2 * pow(12, i2, mod)) % mod == x:
            return fdict[(i2, a2)]
    raise KeyError((i, a, uexp, xinv, layer))

def compute(uexp_mode, xinv, diff_sign, path_sign, weight_mode, uexp_shift):
    """uexp_mode: 'same'/'neg' (u 指数 = i 或 -i); weight_mode: 'same'/'neg'."""
    coef = [0] * TRUNC
    for i in range(p ** n):
        for a in range(1, p):
            ue = i if uexp_mode == 'same' else -i
            if uexp_shift:
                ue += uexp_shift
            try:
                v2 = val_of(f2, i, a, ue, xinv, 2)
                v3 = val_of(f3, i, a, ue, xinv, 3)
            except KeyError:
                continue
            diff = (alpha * v2 - v3) % MOD
            if diff_sign == 'neg':
                diff = (-diff) % MOD
            if path_sign == 'neg':
                diff = (-diff) % MOD
            w = i if weight_mode == 'same' else -i
            for k in range(TRUNC):
                coef[k] = (coef[k] + diff * binom(w, k)) % MOD
    for k in range(TRUNC):
        coef[k] = (coef[k] * alpha_inv3) % MOD
    return coef

target = [0, 0, 10, 69, 1, 103, 106, 66, 11, 55, 110]
hits = 0
for ue in ('same', 'neg'):
    for xi in (False, True):
        for ds in ('pos', 'neg'):
            for ps in ('pos', 'neg'):
                for wm in ('same', 'neg'):
                    for ushift in (0, 121):
                        coef = compute(ue, xi, ds, ps, wm, ushift)
                        if coef == target:
                            print("HIT:", ue, xi, ds, ps, wm, ushift)
                            hits += 1
                        else:
                            # 部分匹配: 报告 T^2 与 T^0
                            if coef[2] == 10 and coef[0] == 0 and coef[1] == 0:
                                print("partial(T2=10,T0=T1=0):", ue, xi, ds, ps, wm, ushift, coef[:5])
print("总命中:", hits)
