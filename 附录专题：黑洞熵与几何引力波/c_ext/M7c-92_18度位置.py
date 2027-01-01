"""
M7c-92：18 度在框架的角度表里本来有没有位置
判据纯离散：18° 是否作为某个自然构造的直接产物出现，
而不是"某角除以某个整数"或"取余角"得来的。
"""
import math
d = math.degrees
r = math.radians
s5 = math.sqrt(5)
phi = (1+s5)/2

rows = []
def add(deg, name, kind, exact=""):
    rows.append((deg, name, kind, exact))

# ---------- 柏拉图多面体固有角 ----------
# 正四面体
add(d(math.acos(1/3)), "正四面体二面角", "固有", "arccos(1/3)")
add(60.0, "正四面体面内角", "固有", "60")
# 立方体
add(90.0, "立方体二面角", "固有", "90")
add(d(math.atan(s5-1)), "立方体体对角线与棱", "固有", "arctan(sqrt2)")
# 八面体
add(d(math.acos(-1/3)), "八面体二面角", "固有", "arccos(-1/3)")
add(60.0, "八面体面内角", "固有", "60")
# 十二面体
add(d(math.acos(-1/s5)), "十二面体二面角", "固有", "arccos(-1/sqrt5)")
add(108.0, "十二面体面内角", "固有", "108")
add(72.0, "正五边形中心角/外角", "固有", "72")
add(36.0, "正五边形半中心角", "固有", "36")
add(36.0, "正五边形对角线与边夹角", "固有", "36")
add(144.0, "十二面体顶点立体角(折算)", "固有", "144")
# 二十面体
add(d(math.acos(-s5/3)), "二十面体二面角", "固有", "arccos(-sqrt5/3)")
add(60.0, "二十面体面内角", "固有", "60")
add(180.0 - d(math.acos(-s5/3)), "二十面体棱中面角", "固有", "180-138.19")
add(120.0, "二十面体顶点立体角(折算)", "固有", "120")

# ---------- A5 转动角（十二/二十面体的对称群） ----------
add(72.0, "A5 五重轴转角", "对称群", "2pi/5")
add(120.0, "A5 三重轴转角", "对称群", "2pi/3")
add(180.0, "A5 二重轴转角", "对称群", "pi")

# ---------- sqrt5 派生角 ----------
add(d(math.acos(1/phi)), "arccos(1/phi)", "sqrt5派生", "51.827")
add(d(math.atan(1/phi)), "arctan(1/phi)", "sqrt5派生", "31.717")
add(d(math.asin(1/s5)), "arcsin(1/sqrt5)", "sqrt5派生", "26.565")
add(d(math.acos(1/s5)), "arccos(1/sqrt5)", "sqrt5派生", "63.435")
add(d(math.atan(2)), "arctan2", "sqrt5派生", "63.435")
add(d(math.asin(1/3)), "arcsin(1/3)", "sqrt5派生", "19.471")

# ---------- 由固有角"再取半/取余"得到的导出角 ----------
base = [(108,"面内角108",108),(72,"中心角72",72),(36,"半中心角36",36),
        (144,"顶点立体角144",144),(60,"面内角60",60)]
for v,nm,nv in base:
    add(nv/2, f"{nm} / 2", "导出(除2)", "")
    add(nv/4, f"{nm} / 4", "导出(除4)", "")
    add(180-nv, f"180 - {nm}", "导出(取余)", "")
    add(90-nv, f"90 - {nm}", "导出(余角)", "")

# ---------- 判 18 度 ----------
TARGET = 18.0
print("="*92)
print(f"目标角 = {TARGET}°   判据：是否作为「固有」角直接出现")
print("="*92)
print(f"{'角度':>12s} {'差':>10s} {'类别':14s} {'名称':34s} 精确形式")
print("-"*92)
hits = []
for deg, nm, kind, ex in sorted(rows, key=lambda t: abs(t[0]-TARGET))[:18]:
    diff = deg - TARGET
    mark = ""
    if abs(diff) < 1e-9: mark = "  <<< 精确命中"; hits.append((nm,kind,ex,deg))
    elif abs(diff) < 1e-6: mark = "  <<< 数值命中"; hits.append((nm,kind,ex,deg))
    elif abs(diff) < 0.05: mark = "  (接近)"
    print(f"{deg:12.6f} {diff:+10.6f} {kind:14s} {nm:34s} {ex}{mark}")

print("-"*92)
print(f"\n[判决] 18° 命中 {len(hits)} 处")
for nm,kind,ex,deg in hits:
    print(f"   类别={kind}  名称={nm}  ({deg:.6f}°, {ex})")

innate = [h for h in hits if h[1] in ("固有","对称群")]
print(f"\n  其中属于「固有」或「对称群」的：{len(innate)} 处")
if innate:
    for nm,kind,ex,deg in innate:
        print(f"     {kind}: {nm}")
else:
    print("     ——无。18° 不是任何柏拉图多面体的固有角，也不是 A5 的转动角。")

print("\n" + "="*92)
print("[关键核对] sin18° = cos72° 的几何来源")
print("="*92)
print(f"  sin18°   = {math.sin(r(18)):.12f}  = (sqrt5-1)/4 = {(s5-1)/4:.12f}")
print(f"  cos72°   = {math.cos(r(72)):.12f}")
print(f"  两者差   = {abs(math.sin(r(18))-math.cos(r(72))):.2e}")
print(f"  1/(2phi) = {1/(2*phi):.12f}")
print(f"  cos36°   = {math.cos(r(36)):.12f}  = phi/2 = {phi/2:.12f}   <- 正五边形边心距/外接圆半径")
print(f"  cos72°   = {math.cos(r(72)):.12f}  <- 正五边形「相邻顶点中心角的余弦」")
print()
print("  => Omega_m = sin18deg 的干净写法只有一条：")
print("     Omega_m = cos72deg = cos(正五边形中心角)")
print("     即：72 度在表里（固有），但「取余弦」这一步是外加操作，不是几何的直接产物。")

print("\n" + "="*92)
print("[反向核对] Omega_L = 0.690983 能对应表里哪个角")
print("="*92)
OmL = (5-s5)/4
print(f"  Omega_L = (5-sqrt5)/4 = {OmL:.12f}")
print(f"  arccos(Omega_L) = {d(math.acos(OmL)):.6f}°   <- 不干净")
best = min(rows, key=lambda t: abs(t[0]-d(math.acos(OmL))))
print(f"  最接近的表内角：{best[1]} = {best[0]:.6f}°  差 {abs(best[0]-d(math.acos(OmL))):.4f}°  -> 不命中")
print(f"  但 Omega_L = 1 - sin18° 精确成立：{1-math.sin(r(18)):.12f}")
print("  => Omega_L 没有独立的角度身份，它完全由 Omega_m = sin18° 通过 Omega_m+Omega_L=1 决定。")
