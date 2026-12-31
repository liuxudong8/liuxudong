# -*- coding: utf-8 -*-
"""
scale_theta.py -- 第三个长度只能是 l = l_P * (l_Lam/l_P)^theta

问题（用户 2026-12-31 提出）：物理稳定性要一个长度标度，而这个标度会不会
从 Lambda 的 1e-122 推导（结合长度的定义）里自己生出来？

本脚本只做一件事：把这个"会不会"变成一个数 —— 观测要求的指数 theta。

用法：
    & "C:\Program Files\Python310\python.exe" -u scale_theta.py
"""
import sys
from mpmath import mp, mpf, sqrt, log10

mp.dps = 30

lP = mpf("1.616255e-35")        # 普朗克长度 (m)
LAM_LP2 = mpf("2.888e-122")     # Lambda * l_P^2（ERRATA E-08 记录值，无量纲）

RATIO = 1 / sqrt(LAM_LP2)       # l_Lam / l_P
LG = log10(RATIO)

TARGETS = [
    ("质子电荷半径", mpf("0.8414e-15")),
    ("QCD 标度 1 fm", mpf("1.0e-15")),
    ("电子康普顿波长", mpf("3.86159268e-13")),
]


def main():
    print("尺度从哪来 —— 把「Λ 能不能生出长度」算成一个指数")
    print("Python:", sys.version.split()[0], " mpmath dps:", mp.dps)
    print()
    print("输入（两个纯数 + 一个锚）：")
    print("  Lambda * l_P^2 = %s            （无量纲，观测）" % LAM_LP2)
    print("  l_P            = %s m       （锚，外部）" % lP)
    print("  => l_Lam / l_P = %.6e ,  log10 = %.4f" % (RATIO, LG))
    print("  => l_Lam       = %.4e m   （%.2f Gpc，哈勃尺度）"
          % (lP * RATIO, lP * RATIO / mpf("3.0857e25")))
    print()
    print("=" * 78)
    print("观测要求的指数：l_target = l_P * (l_Lam/l_P)^theta")
    print("=" * 78)
    print("  %-18s %-14s %-12s %s" % ("目标", "长度 (m)", "log10(l/l_P)", "theta"))
    for nm, val in TARGETS:
        th = log10(val / lP) / LG
        print("  %-18s %-14.4e %-12.4f %.4f" % (nm, val, log10(val / lP), th))
    print()
    print("  读法：三个完全不同的尺度给出三个不同的 theta。")
    print("        故「一个 theta 定天下」不成立；每个尺度各要一个纯数。")
    print()

    print("=" * 78)
    print("无参数候选 theta：只有 1/3 落在物质尺度附近，其余全废")
    print("=" * 78)
    print("  %-8s %-16s %-24s %s" % ("theta", "预测长度 (m)", "长度", "相对质子半径"))
    rp = mpf("0.8414e-15")
    for tag, th in [("1/4", mpf(1) / 4), ("1/3", mpf(1) / 3),
                    ("1/2", mpf(1) / 2), ("2/3", mpf(2) / 3)]:
        p = lP * RATIO ** th
        fm = p / mpf("1e-15")
        s = ("%.4f fm" % fm) if abs(fm) < mpf("1e6") else ("%.2e m" % p)
        print("  %-8s %-16.4e %-24s %.3e 倍" % (tag, p, s, p / rp))
    print()
    h = lP * RATIO ** (mpf(1) / 2)
    t = lP * RATIO ** (mpf(2) / 3)
    print("  结论 1：theta=1/2 给 %.2e m（宏观），theta=2/3 给 %.2e m（天文），" % (h, t))
    print("          只有 theta=1/3 落在 fm 量级。")
    th13 = lP * RATIO ** (mpf(1) / 3)
    print("  结论 2：theta=1/3 给 %.4f fm，比质子半径大 %.2f 倍 —— 不是命中。"
          % (th13 / mpf("1e-15"), th13 / rp))
    print("  结论 3：观测要求 theta = %.4f，与 1/3 差 %.2f%%（长度上就是 %.2f 倍）。"
          % (log10(rp / lP) / LG,
             100 * (mpf(1) / 3 - log10(rp / lP) / LG) / (mpf(1) / 3),
             th13 / rp))
    print()
    print("=" * 78)
    print("判决：Lambda 单独给出的是 l_Lam = 9.5e25 m（哈勃），不是费米子尺度；")
    print("      差 60 个量级。要落到物质尺度，必须再给一个指数 theta；")
    print("      theta = 1/3 是唯一无参数且量级正确的候选，但它差 3.47 倍，故不成立。")
    print("      即：缺的不是尺度本身，是 theta —— 或等价地，缺第三个纯数。")


if __name__ == "__main__":
    main()
