"""
M7c-91：Omega_L 的候选普查
先从定义看清：Omega_L = 8pi G rho_L/(3H^2)
  Omega_L = 8pi/36  <->  rho_L = M_P^2 H^2/12  <->  Omega_L:Omega_m = 1:2 （8pi/36 时 Omega_m=0.30187）
然后普查所有"有来源"的候选，看哪个真站得住。
判据：Omega_L = 0.6889 +/- 0.0056，算每个候选的 sigma。
"""
import math

Om_obs = 0.6889
Om_err = 0.0056
Om_m_obs = 1 - Om_obs

s5 = math.sqrt(5)
phi = (1+s5)/2
pi = math.pi

def sig(v):
    return (v - Om_obs)/Om_err

# ---------- 候选集合：每条都必须写出来源 ----------
cands = []
def add(name, v, src):
    cands.append((name, v, src))

# A. 比例形式 sqrt5:1 与 phi 相关
add("sqrt5/(1+sqrt5)", s5/(1+s5), "Omega_L:Omega_m = sqrt5:1")
add("1-1/(1+sqrt5)", 1-1/(1+s5), "同上，等价写法")
add("(5-sqrt5)/4", (5-s5)/4, "= 1 - sin18deg，正五边形外角半角")
add("1-sin18", 1-math.sin(math.radians(18)), "同上")
add("phi/(1+phi)", phi/(1+phi), "= 1/phi，黄金比分割")
add("1/phi", 1/phi, "黄金比倒数")

# B. 8pi/n 形式（n 取柏拉图多面体组合数及其倍数）
for n in (12, 18, 20, 24, 30, 36, 40, 48, 60, 72, 96, 120):
    add(f"8pi/{n}", 8*pi/n, f"立体角 8pi 除以 {n}")

# C. 4pi/n、2pi/n
for n in (9, 12, 18, 20, 24, 30, 36):
    add(f"2pi/{n}", 2*pi/n, f"半圈 2pi 除以 {n}")
    add(f"4pi/{n}", 4*pi/n, f"立体角 4pi 除以 {n}")

# D. 柏拉图多面体组合数直接比
add("11/16", 11/16, "无明确来源，仅作对照")
add("20/29", 20/29, "V=20 与 29 的比（29 无来源）")
add("7/10", 0.70, "常见整数比")
add("2/3", 2/3, "整数比")
add("5/7", 5/7, "整数比")
add("12/17", 12/17, "F=12 与 17 的比（17 无来源）")
add("(V+F)/(V+E+F)", (20+12)/(20+30+12), "十二面体 VFE 组合比")
add("(V+F-1)/(V+E+F)", (20+12-1)/(20+30+12), "同上减 1")
add("E/(V+F+E-2)", 30/(20+12+30-2), "棱数比总数")
add("F/(V+F)", 12/32, "面数占顶点+面")
add("(F+1)/(V+F+1)", 13/33, "偏移 1")

# E. π 与组合数的乘积/商
add("pi/4", pi/4, "圆内接正方形面积比")
add("pi/(pi+2)", pi/(pi+2), "全纯/几何")
add("sqrt(pi)/2", math.sqrt(pi)/2, "高斯积分系数")
add("3/(4+1/pi)", 3/(4+1/pi), "无明确来源，对照")
add("(4pi/3)/(2pi)", (4*pi/3)/(2*pi), "球体积/球面积（半径1）= 2/3")

# F. sqrt(5±sqrt5) 相关
add("sqrt(5+sqrt5)/pi", math.sqrt(5+s5)/pi, "十二面体面外接圆因子除 pi")
add("sqrt(5-sqrt5)/2.4", math.sqrt(5-s5)/2.4, "对照")
add("1-sqrt(5-sqrt5)/5.36", 1-math.sqrt(5-s5)/5.36, "对照")

# G. 直接按 kappa 家族：Omega_L = 3*kappa*8pi/... 等价于 rho_L = M_P^2 H^2/n
for n in (10, 11, 12, 13, 14, 15, 16, 18, 20):
    v = 8*pi/(3*n)
    add(f"1/{n} 体积份额 (rho=M_P^2H^2/{n})", v, f"rho_L = M_P^2 H^2/{n}")

# ---------- 排序 ----------
cands.sort(key=lambda t: abs(sig(t[1])))
print("=" * 96)
print(f"目标 Omega_L = {Om_obs} +/- {Om_err}   (Omega_m = {Om_m_obs:.4f})")
print("=" * 96)
print(f"{'候选':34s} {'值':>10s} {'偏差':>10s} {'sigma':>8s}  来源")
print("-" * 96)
for nm, v, src in cands:
    print(f"{nm:34s} {v:10.6f} {v-Om_obs:+10.5f} {sig(v):+8.2f}  {src}")

print("-" * 96)
print("\n[统计]")
for thr in (0.5, 1.0, 2.0, 3.0):
    cnt = sum(1 for nm, v, s in cands if abs(sig(v)) <= thr)
    print(f"  |sigma| <= {thr:.1f} 的候选数 = {cnt:2d} / {len(cands)}")

best = min(cands, key=lambda t: abs(sig(t[1])))
print(f"\n  最接近者：{best[0]} = {best[1]:.6f}   sigma = {sig(best[1]):+.2f}")
print(f"  1/12 路线 (8pi/36 = {8*pi/36:.6f})  sigma = {sig(8*pi/36):+.2f}")

print("\n[核对] 若 Omega_L = sqrt5/(1+sqrt5)，则")
print(f"   Omega_m = 1/(1+sqrt5) = {(1)/(1+s5):.6f}  = (sqrt5-1)/4 = {(s5-1)/4:.6f} = sin18deg = {math.sin(math.radians(18)):.6f}")
print(f"   实测 Omega_m = {Om_m_obs:.4f} +/- {Om_err:.4f}   sigma = {(1/(1+s5)-Om_m_obs)/Om_err:+.2f}")
print(f"   比 Omega_L:Omega_m = sqrt5:1 = {s5:.6f}:1")
