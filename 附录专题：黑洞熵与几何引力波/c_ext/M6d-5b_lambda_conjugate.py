# -*- coding: utf-8 -*-
"""
M6d-5b_lambda_conjugate.py
Lambda 记账改判：伴随量是 sqrt(V) 而非 V
自检点：[1] 恒等式残差应 <=1e-15；[4] v=1 时应回到 R/R_H = 1.000
"""
import math

c    = 2.99792458e8
G    = 6.67430e-11
hbar = 1.054571817e-34
lP   = math.sqrt(hbar*G/c**3)
Mpc  = 3.0856775814913673e22
LAM  = 1.089e-52

print("="*80)
print("[0] 常数")
print("  lP       = %.8e m" % lP)
print("  lP^2     = %.8e m^2" % (lP*lP))
print("  LAM      = %.4e 1/m^2" % LAM)
print("  LAM*lP^2 = %.6e" % (LAM*lP*lP))

print("="*80)
print("[1] 恒等式  LAM*lP^2/(lP*H0/c)^2 == 3*Omega_L   (Friedmann, 不是巧合)")
for h in (67.4, 70.0, 73.0):
    H0 = h*1e3/Mpc
    RH = c/H0
    Om = LAM*c*c/(3.0*H0*H0)
    lhs = (LAM*lP*lP)/((lP/RH)**2)
    print("  H0=%5.1f  Om_L=%.6f  3Om_L=%.6f  ratio=%.6f  resid=%+.3e"
          % (h, Om, 3*Om, lhs, lhs-3*Om))

print("="*80)
print("[2] 2.02 的真身：它随 H0 动，框架没动")
for h in (60.0, 67.4, 70.0, 73.0, 80.0):
    H0 = h*1e3/Mpc
    print("    H0=%5.1f -> 3*Om_L=%.4f" % (h, 3.0*(LAM*c*c/(3.0*H0*H0))))

print("="*80)
print("[3] 离散模型  |LAM|*lP^2 = kappa/sqrt(V*v),  V=N*v  (Planck 单位)")
H0 = 67.4*1e3/Mpc
RH = c/H0
Vp = (RH/lP)**4
tgt = LAM*lP*lP
v4 = math.sqrt(5)/96.0
print("  R_H=%.5e m   R_H/lP=%.5e   V/lP^4=%.5e" % (RH, RH/lP, Vp))
print("  4-simplex v (a=lP) = %.10f lP^4" % v4)
print("  %-16s %12s %14s %16s" % ("cell", "N", "sqrt(V*v)", "kappa_req"))
for lab, v in (("Planck-cube 1", 1.0), ("simplex a=lP", v4),
               ("simplex a=2lP", v4*16), ("simplex a=5lP", v4*625)):
    N = Vp/v
    dV = math.sqrt(Vp*v)
    kap = tgt*dV
    print("  %-16s %12.3e %14.5e %16.5f" % (lab, N, dV, kap))

print("  kappa 的理论候选:")
for lab, k in (("1 (Sorkin orig)", 1.0), ("2 (two-sided)", 2.0),
               ("sqrt(4pi)", math.sqrt(4*math.pi)), ("2pi", 2*math.pi),
               ("8pi", 8*math.pi), ("16pi^2", 16*math.pi*math.pi)):
    print("    %-16s %8.4f" % (lab, k))

print("="*80)
print("[4] 一个方程两个未知：固定 kappa=2.0223, 换 v 看 R 怎么动")
kap = 2.0223
need = kap/tgt
print("  sqrt(V*v) = %.6e" % need)
for lab, v in (("Planck-cube 1", 1.0), ("simplex a=lP", v4), ("simplex a=2lP", v4*16)):
    Vv = need*need/v
    R = lP*Vv**0.25
    print("  %-16s: V=%.4e  R=%.4e m  R/R_H=%.4f" % (lab, Vv, R, R/RH))

print("="*80)
print("[5] 另一条入口：level 量子化  LAM*lP^2 = 1/(16 k^2)")
k = 1.0/(4.0*math.sqrt(tgt))
print("  k = %.5e   1/k = %.3e   形变偏离 1 的相对量 pi/k = %.2e"
      % (k, 1.0/k, math.pi/k))

print("="*80)
print("[6] 判决摘要")
print("  (1) 2.02 = 3*Omega_L: 恒等，无判别力")
print("  (2) 4-simplex 只进 v，与 V 退化：不能单独给 Lambda")
print("  (3) level 路线要 k~1e60: 形变 1e-60")
print("  (4) a 是装配框架量 (M6d-4 18.5) => a<->lP 的桥不存在")
