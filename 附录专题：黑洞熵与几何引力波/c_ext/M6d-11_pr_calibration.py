# -*- coding: utf-8 -*-
"""M6d-11：用已知定理当尺子校准
[1] 精确 6j（Racah，mpmath 60 位）对 Ponzano-Regge：判 (j) 还是 (j+1/2)，判相位常数是否 pi/4
[2] 用同一把尺子量我们的 15j：公共相位是否有 j-线性项（已知定理要求 0）
"""
import os, math
import numpy as np
from mpmath import mp, mpf, sqrt, pi, cos, sin, factorial, acos, nstr

mp.dps = 60

def sixj_equilateral(j):
    """{j j j; j j j} 的 Racah 级数，j 为整数。"""
    j = int(j)
    def D(a, b, c):
        return sqrt(factorial(a + b - c) * factorial(a - b + c) * factorial(-a + b + c)
                    / factorial(a + b + c + 1))
    pref = D(j, j, j) ** 4
    s = mpf(0)
    for k in range(3 * j, 4 * j + 1):
        num = (-1) ** k * factorial(k + 1)
        den = (factorial(k - 3 * j) * factorial(k - 3 * j) * factorial(k - 3 * j)
               * factorial(k - 3 * j)
               * factorial(4 * j - k) * factorial(4 * j - k) * factorial(4 * j - k))
        s += mpf(num) / den
    return pref * s

th_ext = acos(mpf(-1) / 3)          # 正四面体外二面角
print("=" * 80)
print("[1] 精确 6j vs Ponzano-Regge（正四面体，全棱相等）")
print("    theta_ext = %.12f rad = %.9f deg" % (float(th_ext), float(th_ext) * 180 / float(pi)))
print()
print("    %-5s %-16s %-11s %-11s %-11s" % ("j", "{6j}_exact", "e(j)", "e(j+1/2)", "delta(rad)"))
for j in [10, 20, 40, 80]:
    ex = sixj_equilateral(j)
    L = mpf(j) + mpf(1) / 2
    V = L ** 3 / (6 * sqrt(mpf(2)))
    pref = 1 / sqrt(12 * pi * V)
    A_j = pref * cos(6 * mpf(j) * th_ext + pi / 4)
    A_L = pref * cos(6 * L * th_ext + pi / 4)
    # 反解相位常数：exact = pref * cos(6*L*th + delta)
    arg = ex / pref
    if abs(arg) > 1:
        arg = mpf(1) if arg > 0 else mpf(-1)
    delta = acos(arg) - 6 * L * th_ext
    # 归一到 [-pi,pi)
    delta = delta - 2 * pi * mp.floor((delta + pi) / (2 * pi))
    print("    %-5d %-16s %-11.2e %-11.2e %-11.6f" % (
        j, nstr(ex, 12), float(abs(ex - A_j) / abs(A_j)), float(abs(ex - A_L) / abs(A_L)), float(delta)))
print("    (e = 相对误差；delta 应 = pi/4 = %.9f)" % float(pi / 4))

print()
print("[2] 同一把尺子量我们的 15j：公共相位该不该随 j 线性增长")
R = cxroot = r"H:\lean\work\bh_entropy_benchmark"
d = np.load(os.path.join(cxroot, "output", "dense_lambda_run.npz"))
js = np.asarray(d["js"], float); re = np.asarray(d["re"], float); im = np.asarray(d["im"], float)
A = re + 1j * im
arg = np.angle(A)
# 已知定理：两支共轭 => 公共相位为 j 无关的常数 => arg A mod pi 应为常数
m = np.mod(arg, np.pi)
# 线性拟合 arg mod pi = psi*j + c（逐点减去 pi 的整数倍做展开）
best = None
for n in range(-6, 7):
    y = np.mod(arg - n * np.pi / 2 * 0, np.pi)
    pass
# 直接用无跳变版本：把 m 当作 psi*j + c 的残差最小化
X = np.vstack([js, np.ones_like(js)]).T
sol, res, *_ = np.linalg.lstsq(X, m, rcond=None)
pred = X @ sol
print("    arg A mod pi 对 j 线性拟合: psi = %+.9f   c = %+.9f   rms = %.2e" % (sol[0], sol[1], np.sqrt(np.mean((m - pred) ** 2))))
# 强制 psi = 0 的拟合
c0 = np.mean(m)
print("    强制 psi = 0:              c  = %+.9f              rms = %.2e" % (c0, np.sqrt(np.mean((m - c0) ** 2))))
imw = -5.668395205010579773
print("    Im W      = %+.15f ; mod pi = %+.9f ; mod 2pi = %+.9f" % (imw, np.mod(imw, np.pi), np.mod(imw, 2 * np.pi)))
print("    已知定理要求 psi = 0（两支共轭，公共相位是常数）")
print("=" * 80)
