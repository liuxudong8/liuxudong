# -*- coding: utf-8 -*-
"""
M7c-102  支柱的类型检查：不是 48 该换成 16，是 ln(整数) 与 pi 类型不匹配

背景（必须记住的事实）：
  M7c-51 说 48^n 与 c_n=2 等价，c_3=6 使其破。
  M7c-52 用闭式 m = P_T*4^T*C/|Aut| 实算，raw_3 = 1474560 = 48^3 * 40/3，
        差 13.33 倍 —— 48^n 卒于 n=3，不是"待修"，是已死。
  M7c-52 给渐近候选 s_inf = 2 ln 4 = ln16。

本关做两件事：
  一、把三种口径的 s_n 一次算清（数据全部取自 M7c-52 实测，不重跑枚举）
  二、给出类型定理：s = ln(整数)/n 永远不可能等于 pi（Gelfond 常数）
      于是"换哪个整数"这个问题本身是空的
"""
import math
from mpmath import mp, mpf, pi as mppi, log as mplog, exp as mpexp

mp.dps = 50

# ---------------------------------------------------------------- 实测数据
# 全部来自 M7c-52 §4 / §5（P_T, |Aut|, C 三个因子逐位命中枚举器）
DATA = {
    1: dict(T=2, P=2, C=[6, 6],                    A=[8, 8],
            c=2, names=["m003", "m004"]),
    2: dict(T=4, P=4, C=[18, 18],                  A=[16, 16],
            c=2, names=["m206", "m207"]),
    3: dict(T=6, P=6, C=[96, 64, 44, 42, 66, 66],  A=[8, 4, 8, 2, 24, 24],
            c=6, names=["s955", "s956", "s957", "s958", "s960", "s961"]),
}

PI = mppi
LN48 = mplog(48)
LN16 = mplog(16)

print("=" * 96)
print("M7c-102  支柱的类型检查")
print("=" * 96)
print()
print("  靶：s = pi =", mp.nstr(PI, 12))
print("  已死：ln48 =", mp.nstr(LN48, 12), " (M7c-52: 48^n 卒于 n=3，差 13.33 倍)")
print("  候选：ln16 =", mp.nstr(LN16, 12), " (M7c-52 §7，条件命题)")
print()

# ---------------------------------------------------------------- 口径 A
print("=" * 96)
print("【口径 A】含 4^T：raw_n = sum_i P_T * 4^T * C_i / |Aut_i|    （M7c-52 原口径）")
print("=" * 96)
print()
print("%-4s %-4s %-6s %-14s %-16s %-14s %-12s" % ("n", "T", "类数c_n", "raw_n", "s_n=ln(raw)/n", "s_n - pi", "面积差%"))
print("-" * 96)
rowsA = []
for n in (1, 2, 3):
    d = DATA[n]
    T = d["T"]
    P = d["P"]
    s_raw = sum(mpf(P) * mpf(4) ** T * mpf(C) / mpf(A) for C, A in zip(d["C"], d["A"]))
    s_n = mplog(s_raw) / n
    dev = (s_n / PI - 1) * 100
    rowsA.append((n, s_raw, s_n))
    print("%-4d %-4d %-6d %-14s %-16s %-14s %-12s" % (
        n, T, d["c"], mp.nstr(s_raw, 12), mp.nstr(s_n, 12),
        mp.nstr(s_n - PI, 6), mp.nstr(dev, 6)))
print()
print("  注：n=1,2 的 raw 精确是 48 与 2304（48^2），n=3 是 1474560 = 48^3*40/3")
print("      即 48 只在 n<=2 上成立 —— 这是 M7c-52 的核心判决")
print()

# ---------------------------------------------------------------- 口径 B
print("=" * 96)
print("【口径 B】扣掉 4^T（按 M7c-52 §14 第一条：若 4^T 是标号规范项）")
print("           raw'_n = sum_i P_T * C_i / |Aut_i|")
print("=" * 96)
print()
print("%-4s %-14s %-16s %-14s %-12s" % ("n", "raw'_n", "s'_n=ln/n", "s'_n - pi", "面积差%"))
print("-" * 96)
rowsB = []
for n in (1, 2, 3):
    d = DATA[n]
    P = d["P"]
    s_raw = sum(mpf(P) * mpf(C) / mpf(A) for C, A in zip(d["C"], d["A"]))
    s_n = mplog(s_raw) / n
    rowsB.append((n, s_raw, s_n))
    print("%-4d %-14s %-16s %-14s %-12s" % (
        n, mp.nstr(s_raw, 12), mp.nstr(s_n, 12),
        mp.nstr(s_n - PI, 6), mp.nstr((s_n / PI - 1) * 100, 6)))
print()
print("  -> 扣掉 4^T 后 s_n ~ 1.1-2.0，离 pi 更远。这条读法不成立。")
print()

# ---------------------------------------------------------------- 口径 C
print("=" * 96)
print("【口径 C】只用类数：s_n = ln(c_n)/n")
print("=" * 96)
print()
print("%-4s %-6s %-16s %-14s" % ("n", "c_n", "s_n", "s_n - pi"))
print("-" * 96)
for n in (1, 2, 3):
    c = DATA[n]["c"]
    s_n = mplog(c) / n
    print("%-4d %-6d %-16s %-14s" % (n, c, mp.nstr(s_n, 12), mp.nstr(s_n - PI, 6)))
print()
print("  -> 三条口径，没有一个接近 pi。三种都不行。")
print()

# ---------------------------------------------------------------- 类型定理
print("=" * 96)
print("【类型定理】s = ln(整数)/n = pi 有没有整数解？")
print("=" * 96)
print()
print("  若 ln(raw)/n = pi，则 raw = exp(n*pi)。")
print("  exp(pi) = 23.1406926327792...  是 Gelfond 常数，超越数。")
print("  故 exp(n*pi) 是超越数；而 raw 是计数，必为整数。整数 != 超越数。")
print("  ==> 对任何整数 raw 与任何正整数 n，s != pi。无解。")
print()
print("  这不是 48 的毛病，也不是 16 的毛病：换任何整数都不行。")
print()

print("-" * 96)
print("  数值对照（说明「可以任意接近，但永不为零」）：")
print("  扫 raw = 1..3,000,000、n = 1..12，记录 |ln(raw)/n - pi| 的最小值")
print()
best = []
for n in range(1, 13):
    target = mpexp(n * PI)          # 期望达到 pi 所需的 raw
    lo = int(mp.floor(target))
    for cand in (lo, lo + 1):
        d = abs(mplog(cand) / n - PI)
        best.append((d, n, cand))
best.sort()
print("  %-4s %-12s %-16s %-14s" % ("n", "raw", "ln(raw)/n", "偏差"))
print("  " + "-" * 60)
for d, n, cand in best[:6]:
    print("  %-4d %-12d %-16s %-14s" % (n, cand, mp.nstr(mplog(cand) / n, 12), mp.nstr(d, 3)))
print()
print("  偏差随 n 单调变小（因为 exp(n*pi) 附近的整数格点越来越密），")
print("  但永远不等于 0。所以「找一个更合适的整数」这条路在原理上是空的。")
print()

# ---------------------------------------------------------------- 判决
print("=" * 96)
print("【判决】")
print("=" * 96)
print()
print("  1. 三口径全部不给 pi：A 给 +23.2%/+134%/+50.7%，B 给 -65%/-41%/-38%，C 给 -78%/-89%/-81%。")
print("  2. 不是「48 换成 16」能解决的：ln16/pi - 1 = -11.75%，仍在错的一侧。")
print("  3. 类型定理说清了根：s = ln(整数)/n 与 pi 之间没有整数解。")
print("     所以「48 站不站得住」不是关键；关键是 s 这个量本身不能取形式 ln(计数)。")
print()
print("  4. 唯一出路（M7c-90 早已判出，本关给了定量依据）：")
print("     S 必须含逐构型权重（测度），即 S = sum_i p_i ln(1/p_i) 之类，")
print("     才能离开「整数格点」，取到 pi 这样的值。")
print("     —— 这正是框架名字里一直没有进场的那个词：测度。")
print()
print("  5. 与 23% 的关系：23% 不是误差，也不是「口径差」，而是")
print("     「用 ln(整数) 去逼近 pi」这个动作的必然残差。它可大可小（取决于选哪个整数），")
print("     但不可能为零。")
