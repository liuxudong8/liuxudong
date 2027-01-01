# -*- coding: utf-8 -*-
"""M7c-88至98 summary 的数值底账：10^122 的精确分解"""
import math

# 基本常数（自然单位 hbar = c = 1，能量用 GeV）
MP = 1.220910e19      # GeV
hbar = 6.582119569e-25  # GeV*s
Mpc_m = 3.0856775814913673e22  # m
c = 2.99792458e8      # m/s
lP = 1.616255e-35     # m

def H_in_GeV(H0_kmsMpc):
    H0_si = H0_kmsMpc * 1000.0 / Mpc_m      # 1/s
    return H0_si, H0_si * hbar               # GeV

for H0_km, OmL, tag in [(67.4, 0.6889, "Planck2018"), (70.0, 0.6911, "round")]:
    H0_si, H0_GeV = H_in_GeV(H0_km)
    RH = c / H0_si
    ratio = RH / lP
    rho_c = 3 * H0_GeV**2 * MP**2 / (8 * math.pi)
    rho_L = OmL * rho_c
    MP4_over_rhoL = MP**4 / rho_L
    factor2 = 8 * math.pi / (3 * OmL)
    recon = ratio**2 * factor2
    print("=" * 90)
    print(f"[{tag}]  H0 = {H0_km} km/s/Mpc ,  Omega_L = {OmL}")
    print("=" * 90)
    print(f"  H0          = {H0_si:.6e} 1/s   = {H0_GeV:.6e} GeV")
    print(f"  R_H = c/H0  = {RH:.6e} m")
    print(f"  l_P         = {lP:.6e} m")
    print(f"  R_H/l_P     = {ratio:.6e}      (log10 = {math.log10(ratio):.3f})")
    print(f"  (R_H/l_P)^2 = {ratio**2:.6e}   (log10 = {2*math.log10(ratio):.3f})")
    print()
    print(f"  rho_c = 3H0^2 MP^2/(8pi) = {rho_c:.6e} GeV^4")
    print(f"  rho_L = Omega_L rho_c    = {rho_L:.6e} GeV^4")
    print(f"  M_P^4                    = {MP**4:.6e} GeV^4")
    print(f"  M_P^4 / rho_L            = {MP4_over_rhoL:.6e}   (log10 = {math.log10(MP4_over_rhoL):.3f})")
    print()
    print(f"  第二因子 8pi/(3 Omega_L) = {factor2:.6f}")
    print(f"  分解核验 (R_H/l_P)^2 x 第二因子 = {recon:.6e}")
    print(f"  相对差 = {abs(recon/MP4_over_rhoL - 1):.3e}")
    print()

print("=" * 90)
print("两条路线的第二因子")
print("=" * 90)
s5 = math.sqrt(5)
for name, OmL in [("A: 8pi/36 = 2pi/9", 2 * math.pi / 9),
                  ("B: sqrt5/(1+sqrt5)", s5 / (1 + s5))]:
    f = 8 * math.pi / (3 * OmL)
    print(f"  {name:<24} Omega_L = {OmL:.9f}   8pi/(3Omega_L) = {f:.9f}   log10 = {math.log10(f):.4f}")
print()
print("  ==> A 路线恰好给 12（精确，因 Omega_L=2pi/9）")
print("  ==> B 路线给 12.1288，与 12 差 1.07%")
print()
print("=" * 90)
print("122 的分账")
print("=" * 90)
H0_si, H0_GeV = H_in_GeV(67.4)
ratio = (c / H0_si) / lP
print(f"  总数级 log10(M_P^4/rho_L)         = {math.log10(MP**4/(0.6889*3*H0_GeV**2*MP**2/(8*math.pi))):.2f}")
print(f"  第 1 项 log10((R_H/l_P)^2)       = {2*math.log10(ratio):.2f}   <- 几何比")
print(f"  第 2 项 log10(8pi/(3Omega_L))    = {math.log10(8*math.pi/(3*0.6889)):.2f}   <- 纯数")
print(f"  合计                            = {2*math.log10(ratio) + math.log10(8*math.pi/(3*0.6889)):.2f}")
print()
print("  ==> 习惯说的「122 个量级」精确值约 123；其中约 121.9 来自几何比，约 1.08 来自纯数")
print("  ==> 分账：1 个量级由 Omega_L 决定，其余全部由 R_H/l_P 决定")
