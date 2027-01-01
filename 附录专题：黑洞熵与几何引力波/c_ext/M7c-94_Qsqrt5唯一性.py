"""
M7c-94：Q(sqrt5) 的唯一性普查
两问：
  A) 3D 五种柏拉图多面体里，哪些量落在 Q(sqrt5)？
  B) SU(2)_k 里，D^2 落在 Q(sqrt5) 的 r 有哪些？r=5 是「最小」还是「唯一」？
判据：代数域（不是数值精度）。次数 2 且判别式含 5 -> 落在 Q(sqrt5)。
"""
import sympy as sp

x = sp.symbols('x')
s5 = sp.sqrt(5)
phi = (1+s5)/2

print("=" * 104)
print("A) 五种柏拉图多面体的代数域（边长 = 1）")
print("=" * 104)

solids = [
    ("正四面体", {
        "体积":        sp.sqrt(2)/12,
        "二面角 cos":  sp.Rational(1,3),
        "外接球R":     sp.sqrt(6)/4,
        "内切球r":     sp.sqrt(6)/12,
    }),
    ("立方体", {
        "体积":        1,
        "二面角 cos":  0,
        "外接球R":     sp.sqrt(3)/2,
        "内切球r":     sp.Rational(1,2),
    }),
    ("正八面体", {
        "体积":        sp.sqrt(2)/3,
        "二面角 cos":  -sp.Rational(1,3),
        "外接球R":     sp.sqrt(2)/2,
        "内切球r":     sp.sqrt(6)/6,
    }),
    ("正十二面体", {
        "体积":        (15+7*s5)/4,
        "二面角 cos":  -1/s5,
        "外接球R":     sp.sqrt(3)*(1+s5)/4,
        "内切球r":     sp.sqrt(250+110*s5)/20,
    }),
    ("正二十面体", {
        "体积":        5*(3+s5)/12,
        "二面角 cos":  -s5/3,
        "外接球R":     sp.sqrt(10+2*s5)/4,
        "内切球r":     s5*sp.sqrt(3)*(3+s5)/12,
    }),
]

def field_of(v):
    """返回 (次数, 判别式/域标记)"""
    v = sp.nsimplify(sp.simplify(v))
    if v.is_rational:
        return 1, "Q"
    try:
        mp = sp.minimal_polynomial(v, x)
        deg = sp.degree(mp, x)
    except Exception:
        return None, "?"
    if deg == 1:
        return 1, "Q"
    if deg == 2:
        # 找判别式
        p = sp.Poly(mp, x)
        c = p.all_coeffs()
        # a x^2 + b x + c0
        a, b, c0 = c[0], c[1], c[2]
        disc = sp.simplify(b**2 - 4*a*c0)
        disc = sp.nsimplify(sp.radsimp(disc))
        # 提取平方自由部分
        try:
            d = sp.factorint(sp.Integer(int(round(float(disc))))) if abs(float(disc)) < 1e12 else {}
        except Exception:
            d = {}
        sqfree = 1
        for p_, e_ in d.items():
            if e_ % 2 == 1:
                sqfree *= p_
        return 2, f"Q(sqrt({sqfree}))"
    return deg, f"Q(次数{deg})"

for nm, qs in solids:
    print(f"\n  {nm}")
    for qn, v in qs.items():
        d, tag = field_of(v)
        vv = float(sp.N(v, 20))
        mark = "  <<< Q(sqrt5)" if "sqrt(5)" in tag else ""
        print(f"      {qn:10s} = {vv:>16.10f}   次数 {d}   域 {tag}{mark}")

print("\n" + "-" * 104)
print("  小结：体积落在 Q(sqrt5) 的 —— 仅正十二面体、正二十面体（一对对偶）")
print("        其余三种落在 Q、Q(sqrt2)")

print("\n" + "=" * 104)
print("B) SU(2)_k 的 D^2(r)，r = k+2，是否落在 Q(sqrt5)")
print("=" * 104)
print(f"{'r':>3} {'k':>3} {'D^2 数值':>18} {'次数':>5} {'域':>18}  落在 Q(sqrt5)?")
print("-" * 104)

q5_members = []
for r in range(3, 33):
    k = r - 2
    s = sp.sin(sp.pi/r)**2
    # s 的极小二项式，代入 s = r/(2y) => y = r/(2x)
    try:
        mp_s = sp.minimal_polynomial(s, x)
    except Exception:
        print(f"{r:>3} {k:>3}   (minpoly 失败)")
        continue
    y = sp.symbols('y')
    expr = sp.simplify(mp_s.subs(x, sp.Rational(r,2)/y))
    mp_d = sp.numer(sp.simplify(sp.together(expr)))
    mp_d = sp.Poly(mp_d, y)
    deg = sp.degree(mp_d, y)
    val = float(r/(2*float(s)))
    # 判域
    tag = "?"
    is5 = False
    if deg == 1:
        tag = "Q"
    elif deg == 2:
        c = mp_d.all_coeffs()
        a, b, c0 = c[0], c[1], c[2]
        disc = sp.simplify(b**2 - 4*a*c0)
        try:
            dfac = sp.factorint(sp.Integer(int(round(float(disc))))) if abs(float(disc)) < 1e12 else {}
        except Exception:
            dfac = {}
        sq = 1
        for p_, e_ in dfac.items():
            if e_ % 2 == 1:
                sq *= p_
        tag = f"Q(sqrt({sq}))"
        is5 = (sq == 5)
    else:
        tag = f"Q(次数{deg})"
    mark = "  <<<" if is5 else ""
    if is5:
        q5_members.append((r, k, val))
    print(f"{r:>3} {k:>3} {val:>18.12f} {deg:>5} {tag:>18}{mark}")

print("-" * 104)
print(f"\n  落在 Q(sqrt5) 的 r：{[m[0] for m in q5_members]}")
print(f"  对应 level k = r-2：{[m[1] for m in q5_members]}")
print(f"  最小的 r：{q5_members[0][0] if q5_members else None}")
print(f"  成员数：{len(q5_members)}")
if len(q5_members) > 1:
    print("\n  => r=5 是「最小的」，不是「唯一的」。")
    for r, k, val in q5_members:
        exact = sp.nsimplify(sp.Rational(r,2)/sp.sin(sp.pi/r)**2)
        print(f"     r={r:>2} (k={k:>2}): D^2 = {sp.simplify(exact)}  = {val:.12f}")
else:
    print("\n  => r=5 是唯一的。")

# 精确给出 r=10
print("\n" + "=" * 104)
print("C) r=10 的精确值核验（若它也在，唯一性即破）")
print("=" * 104)
s10 = sp.sin(sp.pi/10)**2
print(f"  sin^2(pi/10) = sin^2(18deg) = {sp.simplify(s10)} = {float(s10):.12f}")
D2_10 = sp.simplify(10/(2*s10))
print(f"  D^2(10) = 10/(2 sin^2 18deg) = {D2_10} = {float(D2_10):.12f}")
print(f"  验证 30+10sqrt5 = {30+10*s5:.12f}   差 = {abs(float(D2_10)-(30+10*float(s5))):.2e}")
print()
print("  含义：D^2(10) = 10*(3+sqrt5) ∈ Q(sqrt5)，且是 D^2(5) 的一个简单倍数关系：")
print(f"     D^2(10)/D^2(5) = {float(D2_10)/float(5+s5):.12f}")
print(f"     = 10(3+sqrt5)/(5+sqrt5) = {sp.simplify(sp.Rational(10)*(3+s5)/(5+s5))}")
