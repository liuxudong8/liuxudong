"""
M7c-93：Omega_m = sin18° 的代数身份普查
上一关（92）走偏在"角"这个层面。本关换判据：
不是问"18° 在不在角度表里"，而是问"这个数的各种代数写法里，
哪一种的构件在框架里已经有先例"。
"""
import sympy as sp

x = sp.symbols('x')
s5 = sp.sqrt(5)
phi = (1 + s5) / 2

# 目标数
target = sp.nsimplify(sp.sin(sp.pi/10))   # sin18°
print("=" * 100)
print(f"目标  Omega_m = sin18° = {sp.nsimplify(sp.sin(sp.pi/10))} = {float(sp.sin(sp.pi/10)):.15f}")
print("=" * 100)

# ---------- 一、等价形式（全部用 sympy 精确验证） ----------
forms = [
    ("sin18°",              sp.sin(sp.pi/10),            "角"),
    ("cos72°",              sp.cos(2*sp.pi/5),           "角"),
    ("(sqrt5-1)/4",         (s5-1)/4,                    "代数"),
    ("1/(2phi)",            1/(2*phi),                   "黄金比倒数的一半"),
    ("(phi-1)/2",           (phi-1)/2,                   "对角线超出量的一半"),
    ("cos36° - 1/2",        sp.cos(sp.pi/5) - sp.Rational(1,2), "边心距比减半"),
    ("1/(1+sqrt5)",         1/(1+s5),                    "边长/(边长+对角线)"),
    ("边长/(2*对角线)",      1/(2*phi),                    "正五边形棱长比"),
    ("sqrt5/4 - 1/4",       s5/4 - sp.Rational(1,4),     "代数"),
    ("(3-sqrt5)/(2*(3-sqrt5)) 型", None,                 "占位"),
    ("1/(2phi) 的连分数",     None,                       "占位"),
    ("(sqrt(5+sqrt5)/sqrt5)^2 反推", None,               "占位"),
]

print("\n" + "=" * 100)
print("一、等价形式（sympy 精确核验，差必须为 0）")
print("=" * 100)
print(f"{'形式':26s} {'精确值':>22s} {'与目标差':>12s} {'数值':>12s}  类别")
print("-" * 100)
ok = []
for nm, val, kind in forms:
    if val is None:
        continue
    diff = sp.simplify(val - sp.sin(sp.pi/10))
    dnum = float(sp.N(diff, 30))
    flag = "0" if abs(dnum) < 1e-25 else f"{dnum:.2e}"
    print(f"{nm:26s} {str(sp.nsimplify(val))[:22]:>22s} {flag:>12s} {float(val):12.9f}  {kind}")
    if abs(dnum) < 1e-25:
        ok.append((nm, sp.nsimplify(val), kind))

print(f"\n  精确成立的等价形式：{len(ok)} 条")

# ---------- 二、构件是否在框架里有先例 ----------
print("\n" + "=" * 100)
print("二、每种形式的构件清单（这些构件在框架里出现过没有）")
print("=" * 100)

# 框架里已知的量（来自 M7c-87 的 G 公式与几何）
known = {
    "sqrt5":      (s5,          "十二/二十面体的 √5；G 公式 √(5+√5) 内部含之"),
    "phi":        (phi,         "正五边形对角线/边长 = φ"),
    "5":          (5,           "正五边形边数；G 公式中 5 = 每面边数"),
    "2":          (2,           "G 公式中 10 = 5×2，「双向传播」"),
    "4":          (4,           "G 公式分母 100 = 10^2 的组成部分"),
    "sqrt(5+sqrt5)": (sp.sqrt(5+s5), "G 公式的几何因子（= 十二面体面外接圆半径×√10）"),
    "sqrt(5-sqrt5)": (sp.sqrt(5-s5), "√(5-√5)·φ = √(5+√5) 恒等式的另一半"),
}

comp_list = {
    "sin18°":           ["(角，无构件)"],
    "cos72°":           ["(角，无构件)"],
    "(sqrt5-1)/4":      ["sqrt5", "1", "4"],
    "1/(2phi)":         ["2", "phi"],
    "(phi-1)/2":        ["phi", "2"],
    "cos36° - 1/2":     ["sqrt5", "2"],
    "1/(1+sqrt5)":      ["sqrt5", "1"],
    "边长/(2*对角线)":    ["2", "phi"],
    "sqrt5/4 - 1/4":    ["sqrt5", "4"],
}
for nm, val, kind in ok:
    comps = comp_list.get(nm, [])
    print(f"\n  {nm}  =  {sp.nsimplify(val)}   [{kind}]")
    if not comps:
        print("      构件：无（纯角，框架不产生角的正弦/余弦）")
        continue
    for c in comps:
        if c in known:
            v, note = known[c]
            print(f"      构件 {c:8s} 已在框架内  —— {note}")
        elif c in ("1",):
            print(f"      构件 1        平凡")
        elif c in ("2",):
            v, note = known["2"]
            print(f"      构件 2        已在框架内  —— {note}")
        elif c in ("4",):
            print(f"      构件 4        框架内作为 100=10^2 的一部分出现，独立出现无先例")
        else:
            print(f"      构件 {c:8s} 无先例")

# ---------- 三、关键结构：分母 1+sqrt5 = 2phi ----------
print("\n" + "=" * 100)
print("三、关键结构：分母 1+√5 = 2φ，即「2×(对角线/边长)」")
print("=" * 100)
print(f"  1+sqrt5        = {float(1+s5):.12f}")
print(f"  2*phi          = {float(2*phi):.12f}")
print(f"  差             = {float(sp.simplify((1+s5)-2*phi)):.2e}   -> 精确相等")
print()
print("  => Omega_m = 1/(1+sqrt5) = 边长/(边长+对角线) = 边长/(2*对角线)")
print(f"     Omega_m     = {float(1/(1+s5)):.12f}")
print(f"     Omega_L     = 1 - Omega_m = {float(1-1/(1+s5)):.12f}")
print(f"     Omega_L:Omega_m = sqrt5 = {float(s5):.12f}")
print()
print("  分解结构：把「2×对角线」分成两段")
print(f"     第一段 = 边长            -> 权重 {float(1/(2*phi)):.12f}   = Omega_m")
print(f"     第二段 = 2×对角线 - 边长  -> 权重 {float((2*phi-1)/(2*phi)):.12f}   = Omega_L")
print(f"     校验 2*phi-1 = sqrt5 ?  {float(sp.simplify(2*phi-1-s5)):.2e}  -> 精确")
print(f"     两段和 = 2*对角线 ?       {(1)+(2*phi-1):.12f} vs {float(2*phi):.12f}")

# ---------- 四、G 的因子与这个数有没有代数关系 ----------
print("\n" + "=" * 100)
print("四、G 公式的因子 √(5+√5) 与 Omega_m 有没有代数关系")
print("=" * 100)
g_fac = sp.sqrt(5+s5)
print(f"  sqrt(5+sqrt5)       = {float(g_fac):.12f}")
print(f"  用 phi 表示：5+sqrt5 = 4+2phi = 2(2+phi)")
print(f"     校验 5+sqrt5 - 2*(2+phi) = {float(sp.simplify(5+s5-2*(2+phi))):.2e}")
print(f"  => sqrt(5+sqrt5) = sqrt(2*(2+phi))")
print()
Om = 1/(2*phi)
for expr_nm, expr in [
    ("g_fac * Om",        g_fac*Om),
    ("g_fac / Om",        g_fac/Om),
    ("g_fac^2 * Om",      g_fac**2*Om),
    ("g_fac^2 / Om",      g_fac**2/Om),
    ("g_fac * Om^2",      g_fac*Om**2),
    ("Om / (g_fac^2)",    Om/g_fac**2),
]:
    print(f"  {expr_nm:20s} = {float(expr):.12f}   最简 = {sp.nsimplify(sp.simplify(expr))}")
print()
print("  判断：以上组合是否给出「干净」的数（有理数或 sqrt5 的多项式的简单形式）？")
