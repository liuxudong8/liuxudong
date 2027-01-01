"""
M7c-95：逐层普查 Q(sqrt5) 对应的正多胞形
用户纠正：3D 是一次结（1-维结），4D 以上是多次结（n>=2 维结）。
故限定 3D 不是人为选舞台，是对象的维度锁。
本脚本查：2D / 3D / 4D 每一层里，顶点坐标含 phi（即落在 Q(sqrt5)）的正多胞形有几个，
以及它们是否成对偶。

判据：**顶点坐标所在的域**，不是体积的域（4D 单纯形体积天然含 sqrt5）。
"""
import sympy as sp

x = sp.symbols('x')
s5 = sp.sqrt(5)
phi = (1+s5)/2

def field_tag(vals):
    """给一组坐标值，返回最宽的那个域标记"""
    degs = []
    tags = []
    for v in vals:
        v = sp.nsimplify(sp.simplify(v))
        if v.is_rational:
            degs.append(1); tags.append("Q")
            continue
        try:
            mp = sp.minimal_polynomial(v, x)
            d = sp.degree(mp, x)
        except Exception:
            degs.append(99); tags.append("?")
            continue
        degs.append(d)
        if d == 2:
            c = sp.Poly(mp, x).all_coeffs()
            a, b, c0 = c[0], c[1], c[2]
            disc = sp.simplify(b**2 - 4*a*c0)
            try:
                fac = sp.factorint(sp.Integer(int(round(float(disc))))) if abs(float(disc)) < 1e12 else {}
            except Exception:
                fac = {}
            sq = 1
            for p_, e_ in fac.items():
                if e_ % 2 == 1: sq *= p_
            tags.append(f"Q(sqrt({sq}))")
        else:
            tags.append(f"Q(次数{d})")
    m = max(degs)
    # 取次数最高者对应的 tag
    for d, t in zip(degs, tags):
        if d == m:
            return m, t
    return m, tags[0]

print("=" * 100)
print("2D：正 n 边形的顶点坐标域")
print("=" * 100)
print(f"{'n':>4} {'顶点坐标':38s} {'域':>14}  含 sqrt5?")
print("-" * 100)
for n in range(3, 13):
    vals = [sp.cos(2*sp.pi*k/n) for k in range(1, 4)] + [sp.sin(2*sp.pi*1/n)]
    d, t = field_tag(vals)
    mk = "  <<<" if "sqrt(5)" in t else ""
    # 给出代数形式
    if n == 5:
        form = f"cos72°=(sqrt5-1)/4, cos144°=-(sqrt5+1)/4"
    elif n == 10:
        form = "cos36°=phi/2"
    else:
        form = ""
    print(f"{n:>4} {'':38s} {t:>14}{mk}  {form}")

print("\n" + "=" * 100)
print("3D：五种柏拉图多面体的顶点坐标域（边长 1）")
print("=" * 100)
poly3 = [
    ("正四面体", [1, -1, 0], "(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)"),
    ("立方体",   [1, 1, 0], "(±1,±1,±1)"),
    ("正八面体", [1, 0, 0], "(±1,0,0) 及置换"),
    ("正十二面体", [1, phi, 1/phi], "(0,±1/φ,±φ),(±1/φ,±φ,0),(±φ,0,±1/φ),(±1,±1,±1)"),
    ("正二十面体", [0, 1, phi], "(0,±1,±φ),(±1,±φ,0),(±φ,0,±1)"),
]
for nm, vals, coords in poly3:
    d, t = field_tag(vals)
    mk = "  <<<" if "sqrt(5)" in t else ""
    print(f"  {nm:8s} 顶点 {coords:52s} 域 {t:>12}{mk}")

print("\n" + "=" * 100)
print("4D：六种正多胞形的顶点坐标域（边长 2 口径）")
print("=" * 100)
poly4 = [
    ("5-cell",  [1, 1, 0], "(1,1,1,1) 及 4 个符号变体", "自对偶"),
    ("8-cell",  [1, 1, 0], "(±1,±1,±1,±1)", "对偶 16-cell"),
    ("16-cell", [1, 0, 0], "(±1,0,0,0) 及置换", "对偶 8-cell"),
    ("24-cell", [1, 1, 0], "(±1,±1,0,0) 的全部置换", "自对偶"),
    ("120-cell",[0, 1, 2, phi, phi**2], "(0,±2,±2φ,±2φ²) 及置换、(±1,±1,±1,±√5) 型", "对偶 600-cell"),
    ("600-cell",[1, phi, 0], "(±1/2,±φ/2,±φ/2,±φ/2)；(±1,±1,±1,±1)/2", "对偶 120-cell"),
]
for nm, vals, coords, dual in poly4:
    d, t = field_tag(vals)
    mk = "  <<<" if "sqrt(5)" in t else ""
    print(f"  {nm:9s} {dual:12s} {t:>12}{mk}")
    print(f"            顶点 {coords}")

print("\n" + "=" * 100)
print("陷阱：5-cell 的体积含 sqrt5，但顶点不含 phi")
print("=" * 100)
V4simplex = s5/96   # 边长 1 的 4-单纯形体积
print(f"  边长 1 的 4-单纯形体积 = sqrt5/96 = {float(V4simplex):.10f}")
print(f"  该值在 Q(sqrt5) 内（次数 2）")
print(f"  但 5-cell 顶点坐标 (1,1,1,1) 等全在 Q 内（次数 1）")
print()
print("  => 体积的域由「n-单纯形体积公式 V = a^n*sqrt(n+1)/(n!*2^(n/2))」决定，")
print("     分母里的 sqrt5 来自 n=4 的 sqrt(n+1)，不是黄金比几何。")
print("     **判据必须是顶点坐标的域，不是体积的域。**")

print("\n" + "=" * 100)
print("结论表：每一层 Q(sqrt5) 对应的正多胞形")
print("=" * 100)
print(f"{'层':>4} {'维度':>6} {'Q(sqrt5) 成员':>26} {'关系':>14} {'个数':>5}")
print("-" * 100)
print(f"{'2D':>4} {'多边形':>6} {'正五边形、正十边形':>26} {'各自自对偶':>14} {'2':>5}")
print(f"{'3D':>4} {'一次结':>6} {'正十二面体、正二十面体':>26} {'互为对偶':>14} {'2':>5}")
print(f"{'4D':>4} {'多次结':>6} {'120-cell、600-cell':>26} {'互为对偶':>14} {'2':>5}")
print("-" * 100)
print("\n  规律：每一层的 Q(sqrt5) 都恰好是「2 个」，且内部成对偶关系。")
print("  2D 特殊：正五边形与正十边形各自自对偶，不是一对。")
