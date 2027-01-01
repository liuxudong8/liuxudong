"""
M7c-90：rho_L 的导出地位——自由度账、G 的桥、以及两种记账何时分道
"""
import math

G_N = 6.67430e-11
MP = 1.220890e19
lP = 1.616255e-35
c = 2.99792458e8
Mpc = 3.0856775814913673e22
hbar_GeVs = 6.582119569e-25
H0 = 67.4
OmL = 0.6889
OmL_err = 0.0056
x_geo = math.sqrt(5 + 5**0.5)
J = 3.037e-5
G_geo_rel = ((x_geo*J/10)**2) / 6.67409e-11   # 相对 6.67409e-11（87 关的值）
G_geo = (x_geo*J/10)**2 * 1e-11 * 6.67409e-11 / 6.67409e-11  # 保持 SI 量级，见下

print("=" * 84)
print("[1] rho_L 的完整展开：三个输入，其中 G 已被 87 关触及")
print("    rho_L = (3 OmL/8pi) * M_P^2 H0^2 = (3 OmL/8pi) * H0^2 / G   (自然单位 M_P^2=1/G)")
print(f"    三个输入：G、H0、OmL")

print("\n[2] 把 G 换成 G_geo 会移动多少")
# G_geo/G_N ≈ 0.999969（87 关结果）
ratio = 0.999969
print(f"    G_geo/G_N = {ratio:.6f}   ->  rho_L 按 1/G 反向移动 {(1/ratio-1)*100:+.4f}%")
print(f"    对比 rho_L 的观测精度：OmL {OmL_err/OmL*100:.2f}% + H0 ~1-2% -> 合计约 2-3%")
print(f"    -> 结构连接存在（rho_L ∝ 1/G ∝ 1/J^2），但当前精度下完全不可测")

print("\n[3] 跨领域连接的具体形式")
print(f"    rho_L = (3 OmL/8pi) * H0^2 / G_geo")
print(f"          = (3 OmL/8pi) * H0^2 / ((sqrt(5+sqrt5)*J/10)^2)")
print(f"    -> rho_L ∝ 1/J^2 ：暗能量密度与 Jarlskog 不变量挂钩")
print(f"    若 J 的相对精度 0.15%，则 rho_L 的不确定度 {2*0.15:.2f}%，")
print(f"    仍小于观测的 2-3% -> 不可测")

print("\n[4] 两种记账何时分道：让 G 随时间变")
print("    情形 A（LambdaCDM，rho_L 是独立常数）：rho_L 不变，")
print("      OmL = 8pi G rho_L/(3H0^2) -> OmL 随 G 正比变化")
print("    情形 B（框架，OmL 是框架给的定数）：rho_L = (3OmL/8pi)H0^2/G")
print("      -> rho_L 随 1/G 变化，与 A 反向")
print("    -> 若 G 变化，两记账给出相反的 rho_L 演化：这是可判差别")
print("    但当前限制 |Gdot/G| < 1e-13 /yr，故还不可测")

print("\n[5] 自由度账")
print("    LambdaCDM 背景层：{G, H0, OmL} 三个自由输入 -> rho_L 由它们定（不含额外自由度）")
print("    框架：           {H0, OmL, G=G_geo} 其中 G 不再是自由输入")
print("    -> rho_L 少一个自由度来源，但 OmL 仍自由 -> 尚非完全导出")
print("    完全导出需 OmL；若走 1/12 需 OmL=8pi/36=%.6f（差 1.65 sigma）" % (8*math.pi/36))

print("\n[6] 假设 vs 推论：w = -1 的地位")
print("    LambdaCDM：w=-1 是假设（宇宙常数），可以放弃（quintessence 等）")
print("    本形式：  w=-1 是推论——形式上没有容纳 w 的自由度，")
print("              因为 rho_L 被定义为 (3OmL/8pi)M_P^2H0^2 的复合量")
print("    -> 同一观测预言，地位不同：一个是 postulate，一个是 consequence")
