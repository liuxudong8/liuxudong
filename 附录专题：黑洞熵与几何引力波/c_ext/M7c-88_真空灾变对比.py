"""
M7c-88：真空灾变的 10^122——经典公式与框架公式的对比
只做精确算术与代数改写，不做判据（判据见专档）。
"""
import math

# ---- 基本常数（明确约定：非约化普朗克质量 M_P = 1/sqrt(G)，不是 sqrt(8pi) 的那个）----
GeV = 1.0
MP_GeV = 1.220890e19          # 非约化普朗克质量
MP_red = 2.435323e18          # 约化（仅用于对照，不参与主计算）
lP_m = 1.616255e-35           # 普朗克长度
c = 2.99792458e8
hbar_c_GeVm = 0.1973269804e-9  # GeV*m
hbar_GeVs = 6.582119569e-25    # GeV*s
H0_Planck = 67.4              # km/s/Mpc
H0_SHOES = 73.0
Mpc_m = 3.0856775814913673e22

def H0_to_GeV(H0_kmsMpc):
    # H0 [km/s/Mpc] -> [s^-1] -> GeV  (用 hbar，不是 hbar*c)
    return H0_kmsMpc * 1e3 / Mpc_m * hbar_GeVs

OmegaL_Planck = 0.6889
OmegaL_err = 0.0056

print("=" * 84)
print("[0] 约定与常数")
print(f"  M_P（非约化，= 1/sqrt(G)） = {MP_GeV:.6e} GeV")
print(f"  M_P^4                      = {MP_GeV**4:.6e} GeV^4")
print(f"  l_P = {lP_m:.6e} m     c = {c:.6e} m/s")
print(f"  Omega_Lambda = {OmegaL_Planck} +/- {OmegaL_err}  (Planck 2018)")
print("=" * 84)

# ---- [1] 经典公式 A：量子场论零点能（硬截断 M_P）----
print("\n[1] 经典公式（真空零点能）")
print("    rho_vac = sum_i g_i * (1/2) * Int_0^{Lambda_UV} d^3k/(2pi)^3 * sqrt(k^2+m^2)")
print("    取 Lambda_UV = M_P，质量忽略：")
print("    rho_vac = N_eff * M_P^4 / (16 pi^2)")
N_eff_SM = 4 + 4*3*2*2  # 粗略：光子2 + 规范玻色子 + 费米子；只列量级
print(f"    （N_eff 取标准模型量级 ~ O(100)，下面先给 N_eff=1 的裸值）")
rho_vac_bare = MP_GeV**4 / (16*math.pi**2)
print(f"    N_eff=1:  rho_vac = {rho_vac_bare:.6e} GeV^4")
print(f"    若直接取 M_P^4（忽略 16pi^2）: {MP_GeV**4:.6e} GeV^4")
print(f"    两者差 16pi^2 = {16*math.pi**2:.3f}  <- 这就是文献里 10^120 与 10^122 的来源")

# ---- [2] 经典公式 B：观测的暗能量密度 ----
print("\n[2] 经典公式（观测）")
for H0, lbl in ((H0_Planck, "Planck H0=67.4"), (H0_SHOES, "SH0ES H0=73.0")):
    Hg = H0_to_GeV(H0)
    rho_crit = 3 * Hg**2 * MP_GeV**2 / (8*math.pi)
    rho_L = OmegaL_Planck * rho_crit
    print(f"    {lbl}: H0 = {Hg:.4e} GeV")
    print(f"      rho_crit = 3H0^2 M_P^2/(8pi) = {rho_crit:.6e} GeV^4")
    print(f"      rho_Lambda = Omega_L * rho_crit = {rho_L:.6e} GeV^4")
    print(f"      折成能量标度: {(rho_L)**0.25*1e6:.4e} meV")

Hg = H0_to_GeV(H0_Planck)
rho_crit = 3 * Hg**2 * MP_GeV**2 / (8*math.pi)
rho_L = OmegaL_Planck * rho_crit

# ---- [3] 比值 ----
print("\n[3] 灾难的比值（用 Planck H0）")
r_bare = MP_GeV**4 / rho_L
r_16pi2 = rho_vac_bare / rho_L
print(f"    M_P^4 / rho_Lambda              = {r_bare:.4e}  = 10^{math.log10(r_bare):.3f}")
print(f"    [M_P^4/(16pi^2)] / rho_Lambda   = {r_16pi2:.4e}  = 10^{math.log10(r_16pi2):.3f}")
print(f"    -> 常说的「10^122」对应 M_P^4；「10^120」对应带 16pi^2 的版本")

# ---- [4] 关键改写：10^122 就是全息熵 ----
print("\n[4] 精确改写：10^122 不是「巨大的数」，是全息熵")
RH = c / (Hg * c / hbar_c_GeVm)   # R_H = c/H0，H0 已换成 GeV，用自然单位 c=1 时 R_H=1/H0
RH_m = c / (H0_Planck * 1e3 / Mpc_m)
SH = math.pi * (RH_m / lP_m)**2
print(f"    R_H = c/H0 = {RH_m:.4e} m")
print(f"    S_H = A_H/(4 l_P^2) = pi (R_H/l_P)^2 = {SH:.4e}  = 10^{math.log10(SH):.3f}")
print(f"    M_P^4/rho_Lambda = {r_bare:.4e}")
print(f"    比值 (M_P^4/rho_L) / S_H = {r_bare/SH:.6f}")
coef = 8/(3*OmegaL_Planck)
print(f"    代数恒等式 8/(3 Omega_L) = {coef:.6f}")
print(f"    -> 恒等式验证：M_P^4/rho_L = S_H * 8/(3 Omega_L)，两边相对差 {abs(r_bare/SH/coef-1):.2e}")

# ---- [5] 框架侧：G+n 模式的三种写法，各自的 count ----
print("\n[5] 框架侧（G+n 模式）三种写法的纯数与锚")
print("  写法 A：rho_L = kappa * M_P^4")
kappa_A = rho_L / MP_GeV**4
print(f"    kappa = {kappa_A:.4e} = 10^{math.log10(kappa_A):.3f}")
print(f"    -> 需要纯数 10^-123 量级；任何有限代数组合（phi^a, 5^b, 120^c）都要 a,b,c ~ 数百")
print(f"       示例：phi^-a = 10^-123 需 a = {123/math.log10((1+5**0.5)/2):.1f}")
print(f"       -> 这不是「配一个纯数」，是「把答案写进指数」；G+n 模式在此失效")

print("\n  写法 B：rho_L = kappa * M_P^2 H0^2")
kappa_B = rho_L / (MP_GeV**2 * Hg**2)
print(f"    kappa = {kappa_B:.6f}   1/kappa = {1/kappa_B:.4f}")
print(f"    代数：kappa = 3 Omega_L/(8pi)，与 H0 无关（H0 在两边约掉）")
print(f"    3Omega_L/(8pi) = {3*OmegaL_Planck/(8*math.pi):.6f}  核对差 {abs(kappa_B/(3*OmegaL_Planck/(8*math.pi))-1):.2e}")
print(f"    -> kappa 是量级 1，可给；但锚 M_P^2 H0^2 含 H0（外部），count = 2")

print("\n  写法 C：全息形式 rho_L = rho_P / S_H（S_H 为全息熵）")
print(f"    rho_P/S_H = {MP_GeV**4/SH:.6e} GeV^4")
print(f"    rho_L     = {rho_L:.6e} GeV^4")
print(f"    比值 = {rho_L/(MP_GeV**4/SH):.6f} = 3Omega_L/8 = {3*OmegaL_Planck/8:.6f}")
print(f"    -> 这是恒等式改写，不是预言")

# ---- [6] 1/12 这个候选：误差有多宽 ----
print("\n[6] 候选 kappa = 1/12（十二面体面数）")
print(f"    1/kappa_B = {1/kappa_B:.4f}   与 12 差 {(1/kappa_B/12-1)*100:+.3f}%")
dOm_rel = OmegaL_err/OmegaL_Planck
print(f"    Omega_L 相对误差 = {dOm_rel*100:.3f}%  ->  1/kappa 的不确定度 = +/-{1/kappa_B*dOm_rel:.4f}")
sigma = (1/kappa_B - 12)/(1/kappa_B*dOm_rel)
print(f"    12 距离名义值 = {1/kappa_B-12:.4f} = {sigma:.2f} sigma")

print("\n    用其他 Omega_L 取值对照：")
for om, lbl in ((0.6845, "DESI 2024 DR1 (w=-1)"), (0.704, "DESI+CMB+SNe 上端"), (0.67, "低端")):
    k = 3*om/(8*math.pi)
    print(f"      {lbl:24s} Omega_L={om:.4f}  ->  1/kappa = {1/k:.4f}")

# ---- [7] 与 G 那关的对照：同一多面体，两个不同的量 ----
print("\n[7] 与 M7c-87 的对照（同一多面体，两个不同的量）")
x_geo = math.sqrt(5+5**0.5)
print(f"    G 公式用的是十二面体的「面外接圆」: sqrt(5+sqrt5) = {x_geo:.9f}")
print(f"    真空能这里出现的是十二面体的「面数」: 12")
print(f"    两者都是十二面体的属性，但一个是长度尺度、一个是组合计数，互不蕴含")
