"""
M7c-89：真空灾变的消解——从 10^122 到 0.0822
关键：同构成立后，判「哪个量基本」看有无独立定义；再看形式的哪一部分被界锁住。
"""
import math

MP = 1.220890e19
lP = 1.616255e-35
c = 2.99792458e8
Mpc = 3.0856775814913673e22
hbar_GeVs = 6.582119569e-25
H0 = 67.4
OmL = 0.6889
OmL_err = 0.0056

Hg = H0 * 1e3 / Mpc * hbar_GeVs          # GeV
RH = c / (H0 * 1e3 / Mpc)                 # m
rho_crit = 3 * Hg**2 * MP**2 / (8*math.pi)
rho_L = OmL * rho_crit
SH = math.pi * (RH/lP)**2

print("=" * 82)
print("[1] 恒等式复核：M_P^4/rho_L = S_H * 8/(3*OmL)")
lhs = MP**4 / rho_L
print(f"    M_P^4/rho_L = {lhs:.6e} = 10^{math.log10(lhs):.3f}")
print(f"    S_H         = {SH:.6e} = 10^{math.log10(SH):.3f}")
print(f"    8/(3*OmL)   = {8/(3*OmL):.6f}")
print(f"    乘积        = {SH*8/(3*OmL):.6e}   相对差 {abs(lhs/(SH*8/(3*OmL))-1):.2e}")

print("\n[2] 换半径会怎样：证明恒等式只对 R_H=1/H0 精确")
for nm, R in (("R_H = c/H0", RH), ("可观测宇宙 46.5 Gly", 46.5e9*9.4607e15),
              ("c*t0 (13.8 Gyr)", c*13.8e9*3.1557e7)):
    S = math.pi * (R/lP)**2
    print(f"    {nm:22s} S = {S:.4e}  与 8.77e122/3.87 之比 = {(S/(lhs/(8/(3*OmL)))):.4f}")

print("\n[3] 形式骨架被 Bekenstein 界锁到什么程度")
# Bekenstein: E <= M_P^2 * R  (自然单位), rho = E/(4pi R^3/3)
rho_bound = 3 * MP**2 / (4*math.pi*RH**2) * (Hg/ (1/RH*c/hbar_GeVs) if False else 1) / (1/RH*c/hbar_GeVs) if False else 3*MP**2*Hg**2/(4*math.pi)
print(f"    Bekenstein 界（R=R_H、球体积）：rho_bound = 3 M_P^2 H0^2/(4pi) = {rho_bound:.6e}")
print(f"    实测 rho_L = {rho_L:.6e}")
print(f"    占比 = {rho_L/rho_bound:.6f}  = OmL/2 = {OmL/2:.6f}")
print(f"    -> 实测值是界的 {rho_L/rho_bound*100:.1f}%，同量级但未饱和")
print(f"    -> 界锁住的是「骨架 M_P^2 H0^2」，锁不住系数")

print("\n[4] 系数 rho_L/(M_P^2 H0^2) 精确等于 3*OmL/(8pi)")
k = rho_L/(MP**2*Hg**2)
print(f"    rho_L/(M_P^2H0^2) = {k:.8f}")
print(f"    3*OmL/(8pi)       = {3*OmL/(8*math.pi):.8f}   相对差 {abs(k/(3*OmL/(8*math.pi))-1):.2e}")
print(f"    -> 系数完全由 OmL 决定，不含 H0")

print("\n[5] 净结果：一个 10^122 的失配变成了一个 0.0822 的系数")
print(f"    旧提法：rho_L/rho_P = {rho_L/MP**4:.3e}   <- 需要解释 123 个数量级")
print(f"    新提法：rho_L/(M_P^2H0^2) = {k:.4f}       <- 需要解释 1 个量级")
print(f"    压缩比 = {math.log10(MP**4/rho_L)/1:.0f} 个数量级被吸收进 S_H")
print(f"    而 S_H = {SH:.3e} 是「视界有多少个 4l_P^2 单元」——一个构型规模数，不是一个常数失配")

print("\n[6] 若 kappa 精确等于 1/12 需要 OmL 是多少")
Om_needed = 8*math.pi/(3*12)
print(f"    1/kappa = 12  <->  OmL = 8pi/(3*12) = {Om_needed:.6f}")
print(f"    实测 OmL = {OmL:.4f} +/- {OmL_err:.4f}")
print(f"    差 {Om_needed-OmL:+.6f} = {(Om_needed-OmL)/OmL_err:+.2f} sigma")
print(f"    -> 要 12 成立，OmL 须为 {Om_needed:.4f}，与实测差 {abs(Om_needed-OmL)/OmL_err:.2f} sigma")

print("\n[7] 可判性检查：这个形式与 LambdaCDM 是否可区分")
print(f"    形式给出：rho_L = (3OmL/8pi) M_P^2 H0^2，若 rho_L 为常数（w=-1）")
print(f"    -> OmL * H0^2 = const，这正是 LambdaCDM 的内容")
print(f"    -> 两者不可区分。除非 OmL 本身被独立给出")
