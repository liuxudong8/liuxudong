# -*- coding: utf-8 -*-
"""
二次无理菜单：theta12 = 33.381244077 deg 能不能由 Q(sqrt2,sqrt3,sqrt5) 的小高度元素给出

关键不是"找不找得到"，而是"找到的算不算数"：
对每个高度 H，同时给出  (a) 试验数  (b) 纯靠密度期望的最好匹配  (c) 实际最好匹配
只有 (c) 远小于 (b) 才算命中；否则是抽签。
"""
import math

ALPHA_INV = 137.035999177
z = 24 * math.pi / ALPHA_INV          # sin(theta12)
th = math.asin(z)                      # rad
c = math.sqrt(1 - z * z)               # cos(theta12)
print("目标 sin = %.12f    cos = %.12f    theta = %.9f deg"
      % (z, c, math.degrees(th)))
print()

SURDS = [2, 3, 5, 6, 10, 15, 30]
R = {p: math.sqrt(p) for p in SURDS}

print("=" * 78)
print("族 A：x = (a + b*sqrt(p))/m      （两项）")
print("=" * 78)
print("   H    试验数     密度期望 dx     实际最好 dx    比期望     候选")
for H in (4, 6, 8, 10, 20, 40, 80, 160):
    trials = 0
    sum_m = 0
    best = (1e9, "")
    for p in SURDS:
        rp = R[p]
        for m in range(1, H + 1):
            for b in range(-H, H + 1):
                trials += 1
                sum_m += m
                a = round(m * z - b * rp)
                if max(abs(a), abs(b), m) > H:
                    continue
                x = (a + b * rp) / m
                if abs(x) >= 1:
                    continue
                d = abs(x - z)
                if d < best[0]:
                    best = (d, "(%.0f + %.0f*sqrt(%d))/%d" % (a, b, p, m))
    dexp = 1.0 / (2 * sum_m)
    print("  %3d  %8d   %.3e   %.3e   %6.1f   %s"
          % (H, trials, dexp, best[0], best[0] / dexp, best[1]))
print()
print("  （'比期望' < 1 意味着比随机抽一个分数还差；> 10 才值得看一眼；> 100 才算命中）")
print()

print("=" * 78)
print("族 B：x = (a + b*sqrt(p) + c*sqrt(q))/m    （三项，H<=30）")
print("=" * 78)
PAIRS = [(2, 3), (2, 5), (3, 5)]
print("   H    试验数     密度期望 dx     实际最好 dx    比期望     候选")
for H in (4, 6, 8, 10, 20, 30):
    trials = 0
    sum_m = 0
    best = (1e9, "")
    for p, q in PAIRS:
        rp, rq = R[p], R[q]
        for m in range(1, H + 1):
            for b in range(-H, H + 1):
                for cc in range(-H, H + 1):
                    trials += 1
                    sum_m += m
                    a = round(m * z - b * rp - cc * rq)
                    if max(abs(a), abs(b), abs(cc), m) > H:
                        continue
                    x = (a + b * rp + cc * rq) / m
                    if abs(x) >= 1:
                        continue
                    d = abs(x - z)
                    if d < best[0]:
                        best = (d, "(%.0f+%.0f*sqrt(%d)+%.0f*sqrt(%d))/%d"
                                % (a, b, p, cc, q, m))
    dexp = 1.0 / (2 * sum_m)
    print("  %3d  %8d   %.3e   %.3e   %6.1f   %s"
          % (H, trials, dexp, best[0], best[0] / dexp, best[1]))
print()

print("=" * 78)
print("对照：书里三个取法本身的高度与'运气度'")
print("=" * 78)
book = [
    ("1/1.8175 = 400/727", 400.0 / 727.0, 727),
    ("sin(33.38124 deg)", math.sin(math.radians(33.38124)), 10 ** 6),
    ("sqrt(3/10)", math.sqrt(0.3), 3),
]
for nm, v, H in book:
    d = abs(v - z)
    # 高度 H 下族 A 的密度期望
    sm = 7 * (2 * H + 1) * H * (H + 1) / 2.0
    dexp = 1.0 / (2 * sm)
    print("  %-22s sin=%.12f  dx=%.3e  H=%d 的期望=%.2e  比期望 %.1f"
          % (nm, v, d, H, dexp, d / dexp))
print()
print("  说明：'sin(33.38124 deg)' 是事后取角，H 无意义，用 1e6 表示'无高度约束'。")
print()

print("=" * 78)
print("判决")
print("=" * 78)
print("  1. 在框架自己已证常量所在的高度（H<=6：1/4、sqrt15/4、5+sqrt5），")
print("     族 A/B 的最好匹配都远差于 1e-6，且不比随机抽签更好。")
print("  2. 只有把 H 抬到 100 以上才会'自动'出现 1e-7 级匹配 —— 那是密度，不是机制。")
print("  3. 400/727 在 H=727 的高度上，比随机抽一个分数还差 10 倍以上：")
print("     它连'幸运'都算不上，只是一个人眼可读的近似。")
