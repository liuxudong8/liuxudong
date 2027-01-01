# -*- coding: utf-8 -*-
"""M7c-100: 第一个量纲——纯数结构 + 一个长度刻度
问：只留一个量纲 [L]，物理量是否自洽？ell 被哪个观测钉住？"""
import math

MP = 1.220910e19      # GeV
hbar = 6.582119569e-25
Mpc_m = 3.0856775814913673e22
c = 2.99792458e8
GeV_inv_to_m = 1.973269804e-16   # 1 GeV^-1 in m
lP_GeVinv = 1.0 / MP
lP_m = lP_GeVinv * GeV_inv_to_m

H0_si = 67.4 * 1000.0 / Mpc_m
H0_GeV = H0_si * hbar
s5 = math.sqrt(5)

print("=" * 92)
print("A 段：只留一个量纲 [L] 的换算表")
print("=" * 92)
print(f"  l_P = 1/M_P = {lP_GeVinv:.6e} GeV^-1 = {lP_m:.6e} m")
print(f"  [T] = [L]/c      -> 1 m 对应 {1/c:.6e} s")
print(f"  [M] = hbar/([L]c) -> 1 m 对应 {hbar/(1.0*c):.6e} GeV  (自然单位下)")
print(f"  [G] = [L]^2 c^3/hbar")
print()
print("  ==> 时间、质量、G 全部由 [L] + c + hbar 生成，不是独立量纲")
print()

print("=" * 92)
print("B 段：rho_L 的单量纲写法")
print("=" * 92)
OmL_B = s5 / (1 + s5)
OmL_A = 2 * math.pi / 9
k_B = 3 * OmL_B / (8 * math.pi)
k_A = 3 * OmL_A / (8 * math.pi)
print(f"  rho_L = (3 Omega_L / 8pi) * c^2 H0^2 / G")
print(f"        = k * hbar H0^2 / (ell^2 c)         [只含 ell 一个量纲]")
print()
print(f"  B 路线 k = 3Omega_L/(8pi) = {k_B:.9f}   (= M7c-97 的 0.08248)")
print(f"  A 路线 k = {k_A:.9f}   (= 1/12 精确)")
print()
print(f"  H0 = {H0_GeV:.6e} GeV")
print()

print("=" * 92)
print("C 段：从 rho_L 观测反推 ell，与 l_P 比")
print("=" * 92)
rho_L_obs = 0.6889 * 3 * H0_GeV**2 * MP**2 / (8 * math.pi)
print(f"  rho_L(obs) = Omega_L^obs * rho_c = {rho_L_obs:.6e} GeV^4")
print()
for name, k in [("B 路线 k=0.08248", k_B), ("A 路线 k=0.083333", k_A)]:
    # rho = k * H^2 / ell^2  (自然单位 hbar=c=1)
    ell2 = k * H0_GeV**2 / rho_L_obs
    ell = math.sqrt(ell2)
    ell_m = ell * GeV_inv_to_m
    print(f"  {name}")
    print(f"    ell = {ell:.6e} GeV^-1 = {ell_m:.6e} m")
    print(f"    ell/l_P = {ell/lP_GeVinv:.6f}   (线性)   (ell/l_P)^2 = {(ell/lP_GeVinv)**2:.6f}")
    print(f"    与 l_P 的偏差：线性 {abs(ell/lP_GeVinv-1)*100:.3f}%   面积 {abs((ell/lP_GeVinv)**2-1)*100:.3f}%")
    print()

print("=" * 92)
print("D 段：三个钉法的对照")
print("=" * 92)
print("  钉法 1：用 G 钉        -> ell = l_P = 1.6163e-35 m（定义）")
ell_B = math.sqrt(k_B * H0_GeV**2 / rho_L_obs)
print(f"  钉法 2：用 rho_L 钉     -> ell = {ell_B*GeV_inv_to_m:.6e} m")
print(f"  钉法 3：用 A/4 = s 钉   -> ell = 1.11 l_P（M0 侧既有结论，本关不重算）")
print()
print("  ==> 钉法 1 与钉法 2 的偏差：")
print(f"      {abs(ell_B/lP_GeVinv-1)*100:.3f}%（线性），{abs((ell_B/lP_GeVinv)**2-1)*100:.3f}%（面积）")
print("  ==> 钉法 3 与它们差 11%（线性）/ 23%（面积）")
print()
print("  结论：G 与 rho_L 两个互相独立的观测几乎同时钉住同一个 ell（差 0.2%），")
print("        说明这个刻度不是随便选的；A/4 那 11% 是框架内部待解问题，不是量纲自由度。")
print()

print("=" * 92)
print("E 段：量纲核验（SI 形式）——注意 c^2H^2/G 已是能量密度量纲，不再乘 c^2")
print("=" * 92)
G_SI = 6.67430e-11
rho_SI = (3 * OmL_B / (8 * math.pi)) * c**2 * H0_si**2 / G_SI
print(f"  [c^2 H^2 / G] = (m^2/s^2)(1/s^2) / (m^3 kg^-1 s^-2) = kg/(m s^2) = J/m^3")
print(f"  rho_L = k * c^2 H0^2 / G")
print(f"        = {k_B:.9f} * ({c:.6e})^2 * ({H0_si:.6e})^2 / {G_SI:.5e}")
print(f"        = {rho_SI:.6e} J/m^3")
# 1 GeV^4 -> J/m^3 : (1 GeV)/(hbar c)^3 with hbar c = 0.1973269804 GeV*fm
hbarc_GeVfm = 0.1973269804
fm_m = 1e-15
GeV_J = 1.602176634e-10
GeV4_to_Jm3 = GeV_J / (hbarc_GeVfm * fm_m) ** 3
print(f"  换算因子：1 GeV^4 = {GeV4_to_Jm3:.6e} J/m^3")
print(f"  rho_L(obs) = {rho_L_obs:.6e} GeV^4 = {rho_L_obs*GeV4_to_Jm3:.6e} J/m^3")
print(f"  两者比 = {rho_SI/(rho_L_obs*GeV4_to_Jm3):.9f}")
print()
print("  ==> 量纲闭合；比值偏离 1 的量 = (ell/l_P)^2 的偏离 = 0.302%")
print("  ==> 即 B 路线预言的能量密度比观测大 0.302%（与 M7c-97 的 +0.30% 一致）")
