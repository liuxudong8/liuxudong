# -*- coding: utf-8 -*-
"""
entropy_spectrum_candidates.py -- 熵谱的候选间距，与我们的 ln2 摆在一起比

背景：
  M0-6 判 48 个复形最多给 ln2 = 0.6931 nats。用户问：别人怎么从"纯数学"出熵谱？
  事实：别人出的是 S = ln(整数)。谱性来自"整数"，不来自几何。
  本脚本把已知的四条间距与我们的 ln2 列成一表，并把"6"这个候选一并算上。

用法：
    & "C:\Program Files\Python310\python.exe" -u entropy_spectrum_candidates.py
"""
from mpmath import mp, mpf, log, pi, sqrt

mp.dps = 25

def main():
    print("熵谱候选间距：ΔS 与对应的 ΔA（单位 ℓ_P^2）")
    print()
    cands = [
        ("Bekenstein-Mukhanov, k=2",      log(2),       4 * log(2)),
        ("本框架 48 个（分类熵，非量子）",  log(2),       None),
        ("Hod 1998 (QNM, ln3)",            log(3),       4 * log(3)),
        ("LQG 每加一刺穿, j=1",            log(3),       4 * log(3)),
        ("若价数 6 读成简并度",             log(6),       4 * log(6)),
        ("Maggiore (ΔS=2π)",               2 * pi,       8 * pi),
        ("Bekenstein 最小增面积",          None,         8 * pi),
    ]
    print("  %-32s %-14s %s" % ("来源", "ΔS", "ΔA / l_P^2"))
    print("  " + "-" * 68)
    for name, ds, da in cands:
        s_ds = ("%.6f" % ds) if ds is not None else "—"
        s_da = ("%.6f" % da) if da is not None else "—"
        print("  %-32s %-14s %s" % (name, s_ds, s_da))
    print()

    # ---- LQG 的机制：S = N * ln(2j+1)，N = A / A(j) ----
    print("---- LQG 的机制（Dreyer gr-qc/0211076）：熵 = 刺穿数 × ln(整数) ----")
    for j in [mpf(1), mpf("0.5"), mpf("1.5")]:
        ds = log(2 * j + 1)
        gamma = ds / (2 * pi * sqrt(j * (j + 1)))
        print("  j=%-4s  ΔS=ln(2j+1)=%.6f   ΔA=4ΔS=%.6f   反解 gamma=%.6f"
              % (j, ds, 4 * ds, gamma))
    print("  注：要与 A/4 对上，需 ln(2j+1)/ln(3)=1 => j=1，gamma=ln3/(2 pi sqrt2)=%.6f"
          % (log(3) / (2 * pi * sqrt(2))))
    print()

    # ---- 我们的 ln2 与它们的比 ----
    print("---- 我们的 ln2 与各候选之比 ----")
    base = log(2)
    for name, ds, _ in cands[:6]:
        if ds is None:
            continue
        print("  %-32s ln2 / ΔS = %.4f" % (name, base / ds))
    print()

    print("---- 要害：整数能不能长大 ----")
    print("  别人：N = A / A(j) ~ (l_Lam/l_P)^2 = %.3e，且每加一个刺穿 N -> N+1" % (mpf("3.4801e121")))
    print("        故 S 是随 A 走的一条阶梯，间距 ln(2j+1) —— 这才是'谱'。")
    print("  我们：N = 48 个复形的同构类数 = 2，且没有'再加一格'的方向（V=1 已最小）。")
    print("        ln2 是分类结果，不是量子。差别不在'数学 vs 物理'，在整数能不能长大。")
    print()

    print("=" * 74)
    print("判决：熵谱 = ln(整数)。整数须能随宏观量增长才是'谱'。")
    print("      我们有 2，别人有 10^122 且可 +1。所以不是记账错，是我们没有可增长的量。")
    print("      可试的候选：价数 6 读成简并度 => ΔS = ln6 = %.6f，ΔA = %.6f"
          % (log(6), 4 * log(6)))
    print("      与 Hod 的 %.3f、8pi 的 %.3f 可数值区分（差 %.3f / %.3f）。"
          % (4 * log(3), 8 * pi, 4 * log(6) - 4 * log(3), 8 * pi - 4 * log(6)))


if __name__ == "__main__":
    main()
