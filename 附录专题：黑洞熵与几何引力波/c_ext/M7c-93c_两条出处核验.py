"""
M7c-93c：两条出处的独立核验 + G 与 Omega_m 是否共享 D^2
判据：① 两条出处是否独立成立；② G·Omega_m 的关系是"新预言"还是"代数重排"。
"""
import math
P = math.pi
s5 = math.sqrt(5)
phi = (1+s5)/2

print("=" * 96)
print("一、出处 A：sin18° = -cos108°，108° = 十二面体顶点棱间夹角")
print("=" * 96)
# 十二面体顶点三棱的单位向量，夹角应为 108°
# 用正五边形内角验证
print(f"  正五边形内角 = 108°（精确）")
print(f"  cos108° = {math.cos(math.radians(108)):.15f}")
print(f"  -phi/2  = {-phi/2:.15f}")
print(f"  差      = {abs(math.cos(math.radians(108)) - (-phi/2)):.2e}")
print(f"  sin18°  = {math.sin(math.radians(18)):.15f}")
print(f"  差      = {abs(math.sin(math.radians(18)) - (-math.cos(math.radians(108)))):.2e}")
print()
print("  出处 A 的强度：M7a-7h §1 实测 60 个棱间夹角全部 108.000000000°（散布 8.99e-15）")
print("  => 108° 是十二面体最本质的角（顶点角），不是导出角")
print()

print("=" * 96)
print("二、出处 B：D^2(5) = 5+sqrt5，SU(2) level 3 总量子维数平方")
print("=" * 96)
def d2_num(r):
    th = P / r
    st = math.sin(th)
    return sum((math.sin(n * th) / st) ** 2 for n in range(1, r))
print(f"{'r':>3} {'D^2':>18} {'代数识别':>16}")
for r in range(3, 10):
    v = d2_num(r)
    tag = ""
    for tv, nm in ((2,"2"),(4,"4"),(5+s5,"5+sqrt5"),(12,"12"),(9,"9"),(6*s5,"6sqrt5")):
        if abs(v-tv) < 1e-9: tag = nm; break
    if not tag: tag = f"≈{v:.6f}"
    print(f"{r:>3} {v:>18.12f} {tag:>16}")
print(f"\n  D^2(5) = {d2_num(5):.15f}   5+sqrt5 = {5+s5:.15f}   差 = {abs(d2_num(5)-(5+s5)):.2e}")
print(f"  D(5) = sqrt(5+sqrt5) = {math.sqrt(5+s5):.15f}")
print("  => D(5) 正是 G 公式里的几何因子")
print()

print("=" * 96)
print("三、Omega_m 的两个写法与出处对应")
print("=" * 96)
Om = s5/(5+s5)
print(f"  Omega_m = sin18°            = {math.sin(math.radians(18)):.15f}   [角读法]")
print(f"  Omega_m = (sqrt5-1)/4       = {(s5-1)/4:.15f}   [代数，分母 4 无出处]")
print(f"  Omega_m = 1/(2phi)          = {1/(2*phi):.15f}   [黄金比，2 有出处(双向)]")
print(f"  Omega_m = -cos108°          = {-math.cos(math.radians(108)):.15f}  [出处 A: 十二面体顶点角]")
print(f"  Omega_m = sqrt5/D^2(5)      = {Om:.15f}  [出处 B: D^2 是 G 的因子]")
print(f"  全部互差 < 1e-15：{max(abs(math.sin(math.radians(18))-Om), abs((s5-1)/4-Om), abs(1/(2*phi)-Om)):.2e}")
print()

print("=" * 96)
print("四、G 与 Omega_m 共享 D^2 —— 但这是恒等式还是新预言？")
print("=" * 96)
G_N = 6.67430e-11
J   = 3.037e-5
D2  = 5 + s5
G_geo = D2 * J**2 / 100
print(f"  G_geo = D^2(5)*J^2/100 = {G_geo:.6e}   (G_N = {G_N:.6e})")
print(f"  G_geo/G_N = {G_geo/G_N:.8f}")
print()
print(f"  Omega_m = sqrt5/D^2 = {Om:.12f}")
print(f"  G_geo * Omega_m = D^2*J^2/100 * sqrt5/D^2 = sqrt5*J^2/100")
lhs = G_geo * Om
rhs = s5 * J**2 / 100
print(f"    lhs = {lhs:.12e}")
print(f"    rhs = {rhs:.12e}")
print(f"    差  = {abs(lhs-rhs):.2e}   -> 0，因为 D^2 约掉了")
print()
print("  => 这不是新预言，是代数重排：G_geo 本来就用 G_N 和 J 反解出 D^2，")
print("     再乘 Omega_m=sqrt5/D^2 必然约掉。无新信息。")
print()
print("  但有一条有信息量的：G 与 Omega_m 不是独立的，共享同一个因子 D^2(5)。")
print(f"     若 Omega_m 取理论值 {Om:.9f}（而非实测 0.3111）：")
print(f"     G_N*Omega_m^theo = {G_N*Om:.12e}")
print(f"     sqrt5*J^2/100    = {rhs:.12e}")
print(f"     比值             = {G_N*Om/rhs:.8f}   (差 {abs(G_N*Om/rhs-1)*100:.4f}%)")
print()
print("  注意：此比值≈1 完全由 G_geo≈G_N 传递而来，不是独立检验。")
print()

print("=" * 96)
print("五、M6d-6 的候选窗口（确认 (sqrt5-1)/4 没进表）")
print("=" * 96)
print("  M6d-6_alpha_algscan.py 的 add() 有窗口 0.40 < v < 0.72")
for nm, v in [("1/phi", 1/phi), ("1/(2phi)", 1/(2*phi)), ("(sqrt5-1)/4", (s5-1)/4),
              ("cos(2pi/5)", math.cos(2*P/5)), ("(5-sqrt5)/8", (5-s5)/8),
              ("1/D5", 1/math.sqrt(5+s5))]:
    print(f"    {nm:14s} = {v:.6f}   {'进表' if 0.40 < v < 0.72 else '被窗口过滤'}")
print("  => 0.309 一族全部落在窗口外，(sqrt5-1)/4 在 M6d-6 里不是被采用的候选，")
print("     只是写进代码后立刻被过滤。不构成出处。")
