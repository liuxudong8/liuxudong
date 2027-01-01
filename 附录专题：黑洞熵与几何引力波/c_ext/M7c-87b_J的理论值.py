"""
M7c-87b：判据方向的纠正——不反解，正算；并量化 J 的理论精度是否够用

上一关（M7c-87）用实验 J 反解 x*，本质是把上层的精度缺陷算成基础层的否定。
正确判据形式：x 是几何精确数，J 须用理论值，正算 G_pred，与 G_N 比。
本脚本：① 用夸克篇角度算 J_th；② 正算 G_pred 与偏差；③ 反解「要命中需 J=多少」；
       ④ J 的精度需求与各角度敏感度。
"""
import math

G_N = 6.67430e-11
G_N_err = 0.00015e-11          # CODATA: 6.67430(15)e-11
x_geo = math.sqrt(5 + math.sqrt(5))

print("=" * 80)
print(f"几何因子 x = sqrt(5+sqrt5) = {x_geo:.12f}   (精确代数数)")
print(f"G_N = {G_N:.6e}   实验相对不确定度 = {G_N_err/G_N*100:.4f}%")
print("=" * 80)

# ---- ① 用夸克篇（关于夸克混合角和质量间隙问题3）给出的角度算 J_th ----
th12 = 13.02
th23 = 2.37
th13 = 0.209
gam = 66.8
s = lambda d: math.sin(math.radians(d))
c = lambda d: math.cos(math.radians(d))

J_th = c(th12) * c(th13)**2 * c(th23) * s(th12) * s(th13) * s(th23) * s(gam)

print("\n[①] 由老稿角度正算 J_th")
print(f"  theta12={th12}deg  theta23={th23}deg  theta13={th13}deg  gamma={gam}deg")
print(f"  J_th = c12*c13^2*c23*s12*s13*s23*sin(gamma) = {J_th:.6e}")

# ---- ② 正算 G_pred ----
G_pred = (x_geo * J_th / 10) ** 2
dev = (G_pred / G_N - 1) * 100
print("\n[②] 正算 G_pred（x 精确，J 用理论值）")
print(f"  G_pred = (x*J_th/10)^2 = {G_pred:.6e}")
print(f"  偏差 = {dev:+.4f}%   (G_N 实验误差窗口 ±{G_N_err/G_N*100:.4f}%)")
print(f"  -> {'落在实验窗口内' if abs(dev) < G_N_err/G_N*100 else '落在实验窗口外'}")

# ---- ③ 反解：要精确命中 G_N，J 必须是多少 ----
J_star = 10 * math.sqrt(G_N) / x_geo
print("\n[③] 反解：x 精确时，要命中 G_N 需要 J = ?")
print(f"  J* = 10*sqrt(G_N)/x = {J_star:.6e}")
print(f"  J_th = {J_th:.6e}   与 J* 差 {(J_th/J_star-1)*100:+.4f}%")

# ---- ④ 实验 J 与理论 J 的对照 ----
print("\n[④] 实验 J（PDG）与理论 J 的对照")
for name, jv in (("PDG 中心", 3.05e-5), ("PDG 下界", 2.85e-5), ("PDG 上界", 3.25e-5)):
    print(f"  {name:8s} J={jv:.3e}  ->  G_pred={(x_geo*jv/10)**2:.6e}  偏差 {((x_geo*jv/10)**2/G_N-1)*100:+.4f}%")
print(f"  PDG 相对不确定度 = {0.20e-5/3.05e-5*100:.2f}%  <- 比 0.01% 容差宽 660 倍")

# ---- ⑤ 各角度对 J 的敏感度（决定 J_th 自身精度）----
print("\n[⑤] J_th 的精度受角度给位限制（角度只到 0.01deg）")
print(f"{'角度':10s} {'J(原值)':>13s} {'J(+0.01deg)':>14s} {'J(-0.01deg)':>14s} {'dJ/J 上':>9s} {'dJ/J 下':>9s}")
def Jf(a12, a23, a13, ag):
    return c(a12) * c(a13)**2 * c(a23) * s(a12) * s(a13) * s(a23) * s(ag)
for nm, idx in (("theta12", 0), ("theta23", 1), ("theta13", 2), ("gamma", 3)):
    args = [th12, th23, th13, gam]
    up = list(args); up[idx] += 0.01
    dn = list(args); dn[idx] -= 0.01
    Ju = Jf(*up); Jd = Jf(*dn)
    print(f"{nm:10s} {J_th:13.6e} {Ju:14.6e} {Jd:14.6e} {(Ju/J_th-1)*100:+8.4f}% {(Jd/J_th-1)*100:+8.4f}%")

# ---- ⑥ 要判 0.01%，J 需要多精确 ----
print("\n[⑥] 判据对 J 的精度需求")
print(f"  G ~ J^2，故 G 的相对精度 = 2 倍的 J 相对精度")
print(f"  要判 G 到 0.01%，J 需精确到 {0.01/2:.4f}%")
print(f"  当前 J_th 的精度（角度 0.01deg）约 ±0.1~0.15%，差 {0.15/0.005:.0f} 倍")
print(f"  即使 J 精确，G_N 实验窗口 {G_N_err/G_N*100:.4f}% 也把判据分辨率卡在 0.0022%")

# ---- ⑦ 当前 J_th 下的「最大可容许 x 区间」----
print("\n[⑦] 在 J_th 的精度带内，x* 会漂到哪")
for jl, jlab in ((J_th*0.9985, "J_th -0.15%"), (J_th, "J_th"), (J_th*1.0015, "J_th +0.15%")):
    xs = 10 * math.sqrt(G_N) / jl
    print(f"  {jlab:12s} J={jl:.6e}  x*={xs:.6f}  与 sqrt(5+sqrt5) 差 {(x_geo/xs-1)*100:+.4f}%")

print("\n[结论] J 的理论精度（~0.15%）比判据所需（0.005%）粗 30 倍，")
print("        故本关的命中/落选在基础层不可判；须待 J 精确化后重判。")
