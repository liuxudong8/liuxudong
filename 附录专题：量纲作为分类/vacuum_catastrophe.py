# -*- coding: utf-8 -*-
"""
vacuum_catastrophe.py -- 真空灾变在 theta 语言里是什么，以及我们有没有进展

三件事：
  A. 真空灾变要求的截断长度，换算成 theta 是几
  B. 它与"几何平均 sqrt(l_P * l_Lam)"是不是同一件事
  C. 两个计数指数（1 与 2/3）给出的 N 差多少；我们的 omega 若当 Lambda 用会给出什么

用法：
    & "C:\Program Files\Python310\python.exe" -u vacuum_catastrophe.py
"""
import sys
from mpmath import mp, mpf, sqrt, log10, pi, exp

mp.dps = 30

# ---- 常数（SI，CODATA/Planck 2018 量级）----
G  = mpf("6.67430e-11")
c  = mpf("2.99792458e8")
hbar = mpf("1.054571817e-34")
LAM = mpf("1.1e-52")            # 宇宙学常数 m^-2
lP = sqrt(hbar * G / c**3)      # 普朗克长度 m
EP = sqrt(hbar * c**5 / G)      # 普朗克能量 J
eV = mpf("1.602176634e-19")

LAM_LP2 = LAM * lP**2
lLam = 1 / sqrt(LAM)            # Lambda 长度 m
RATIO = lLam / lP
LG = log10(RATIO)


def main():
    print("真空灾变与「尺寸」—— 我们有没有进展")
    print("Python:", sys.version.split()[0], " mpmath dps:", mp.dps)
    print()
    print("---- 基本量 ----")
    print("  l_P            = %.6e m" % lP)
    print("  Lam            = %s m^-2" % LAM)
    print("  Lam * l_P^2    = %.4e      （ERRATA 记 2.888e-122，同量级）" % LAM_LP2)
    print("  l_Lam = 1/sqrt(Lam) = %.4e m   (%.2f Gpc)" % (lLam, lLam / mpf("3.0857e25")))
    print("  l_Lam / l_P    = %.4e , log10 = %.4f" % (RATIO, LG))
    print()

    # ---- A. 真空灾变要求的截断 ----
    rho_mass = LAM * c**2 / (8 * pi * G)        # kg/m^3
    rho = rho_mass * c**2                       # J/m^3（能量密度，勿混用质量密度）
    mu4 = rho * (hbar * c)**3                   # J^4
    mu = mu4 ** (mpf(1) / 4)                    # J
    mu_eV = mu / eV
    lcut = hbar * c / mu
    print("---- A. 真空灾变要求的截断 ----")
    print("  rho_Lam        = %.4e J/m^3   (= %.4e kg/m^3)" % (rho, rho_mass))
    print("  截断能量 mu    = %.4e J = %.4f meV" % (mu, mu_eV * 1000))
    print("  截断长度       = hbar c / mu = %.4e m = %.4f mm" % (lcut, lcut * 1000))
    theta_cut = log10(lcut / lP) / LG
    print("  => theta(lcut) = %.4f" % theta_cut)
    print()

    # ---- B. 与几何平均比较 ----
    lgm = sqrt(lP * lLam)
    print("---- B. 与几何平均 sqrt(l_P * l_Lam) 比较 ----")
    print("  几何平均       = %.4e m = %.4f mm" % (lgm, lgm * 1000))
    print("  两者之比       = %.3f   （(8pi)^(1/4) = %.3f，标准约定因子）"
          % (lcut / lgm, (8 * pi) ** (mpf(1) / 4)))
    print("  故：真空灾变 <=> theta = 1/2（几何平均），差一个 (8pi)^(1/4) 的约定因子。")
    print("      上一份 M0-3 表里 theta=1/2 给 3.92e-5 m = 0.039 mm，与此一致。")
    print()

    # ---- C. 两个计数指数 ----
    print("---- C. 两个计数指数给出的 N ----")
    target = -log10(LAM_LP2)
    print("  已达 Lam*l_P^2 = 10^-%.1f" % target)
    N1 = mpf(10) ** target                        # rho ~ M_P^4 / N
    N23 = mpf(10) ** (mpf(3) / 2 * target)        # rho ~ M_P^4 * N^(-2/3)
    print("  若 rho ~ M_P^4 / N^1     -> N = 10^%.0f" % log10(N1))
    print("  若 rho ~ M_P^4 / N^(2/3) -> N = 10^%.0f" % log10(N23))
    print("  两者差 %.0f 个量级；但 N 不可观测（它只是'宇宙有多少个胞'），故判不了。"
          % (log10(N23) - log10(N1)))
    print("  自洽性：N^(1/3) * l_P = %.3e m，与 l_Lam = %.3e m 同量级（差 %.1f 倍）"
          % (N23 ** (mpf(1) / 3) * lP, lLam, N23 ** (mpf(1) / 3) * lP / lLam))
    print()

    # ---- D. 我们的 omega ----
    print("---- D. 把框架里的 omega 当 Lambda 用，会给出什么 ----")
    omega = exp(mp.pi * 1j / 6)     # M7c-36h/36i 定下的值 e^{i pi/6}
    print("  omega = e^{i pi/6} = %.6f %+.6fi , |omega| = %.6f"
          % (mpf(omega.real), mpf(omega.imag), abs(omega)))
    print("  若 Lambda * l_P^2 ~ |omega| = 1  ->  Lam ~ l_P^-2（普朗克量级）")
    print("  与观测 Lam*l_P^2 = %.2e 相差 %.0f 个量级" % (LAM_LP2, target))
    print("  结论：单位根只能给 O(1) 的量；按 spin foam 的读法把 omega 当 Lambda 的")
    print("        共轭，本框架给出的是灾变值本身，不是灾变的解决。")
    print()
    # ---- E. 面积记账 vs 体积记账：122 到底数的是什么 ----
    print("---- E. 122 数的是面积，183 数的是体积 ----")
    area = (lLam / lP) ** 2                     # 视界面积 / l_P^2
    print("  (l_Lam/l_P)^2        = %.4e   (= 1/(Lam l_P^2), 同一个量的两种写法)" % area)
    print("  1/(Lam l_P^2)        = %.4e" % (1 / LAM_LP2))
    print("  dS 视界熵 S = pi*area = %.4e" % (pi * area))
    print("  体积计数 (l_Lam/l_P)^3 = %.4e" % ((lLam / lP) ** 3))
    print("  两者之比 sqrt(area)   = %.4e ,  log10 = %.2f"
          % (sqrt(area), log10(sqrt(area))))
    print("  rho/M_P^4 = 1/(8pi*area) = %.4e   （核对：%.4e）"
          % (1 / (8 * pi * area), rho / (EP**4 / (hbar * c)**3)))
    print()
    print("  => 真空灾变的 10^122 不是'胞数'，它是 dS 视界面积 / l_P^2（即视界熵）。")
    print("     我们的 10^183 是体积计数。差 60.77 个量级 = 一个 (l_Lam/l_P)。")
    print("     精确读法：rho_Lam = M_P^4 / (8pi * 面积)，即'每个普朗克面积 1/(8pi) 个量子'，")
    print("     而不是'每个普朗克体积一个量子'。")
    print()
    print("=" * 78)
    print("判决（修正）：两侧不是同一个东西。真空灾变是度规账（两个实测尺寸之比）；")
    print("      我们是计数账（纯数）。数值对上不是胜利也不是巧合，而是'数面积还是数体积'")
    print("      的二选一：面积给 122（= dS 熵，有 A/4 独立支撑），体积给 183（我们的胞记账）。")


if __name__ == "__main__":
    main()
