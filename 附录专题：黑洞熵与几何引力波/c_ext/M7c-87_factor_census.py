"""
M7c-87：G_geo 公式的因子普查
判据：在 x 使得 (x*J/10)^2 == G_N 的条件下，x* = 2.69004 附近有多少"自然因子"能命中。

严格版：只允许单一自然长度/代数数，不允许再乘除。
宽松版：允许 x 乘以或除以一个组合数 c（含 sqrt 形式），统计命中数，用来量化选择余地。
"""
import math

J = 3.037e-5
GN = 6.67430e-11
TOL = 0.01  # 命中阈值：0.01%

sqrt5 = math.sqrt(5)
phi = (1 + sqrt5) / 2
target = 10 * math.sqrt(GN) / J

print("=" * 78)
print(f"J = {J:.6e}   G_N = {GN:.6e}   容差 = {TOL}%")
print(f"反解目标因子 x* = 10*sqrt(G_N)/J = {target:.9f}")
print("=" * 78)

# ---- 严格版候选：多面体自然半径（边长 a = 1）----
poly = {
    "十二面体 外接球 R":      math.sqrt(3) * (1 + sqrt5) / 4,
    "十二面体 内切球 r":      math.sqrt(250 + 110 * sqrt5) / 20,
    "十二面体 中球 rho":      (3 + sqrt5) / 4,
    "十二面体 面外接圆 R_f":  math.sqrt((5 + sqrt5) / 10),
    "二十面体 外接球 R":      math.sqrt(10 + 2 * sqrt5) / 4,
    "二十面体 内切球 r":      math.sqrt(3) * (3 + sqrt5) / 12,
    "二十面体 中球 rho":      (1 + sqrt5) / 4,
    "二十面体 面外接圆 R_f":  1 / math.sqrt(3),
}

# ---- 严格版候选：纯代数数与组合数 ----
alg = {
    "phi":        phi,
    "sqrt(phi)":  math.sqrt(phi),
    "phi^2":      phi ** 2,
    "phi^3":      phi ** 3,
    "sqrt5":      sqrt5,
    "sqrt(5+sqrt5)": math.sqrt(5 + sqrt5),
    "sqrt(5-sqrt5)": math.sqrt(5 - sqrt5),
    "2": 2.0, "3": 3.0, "5": 5.0, "10": 10.0,
    "12": 12.0, "20": 20.0, "30": 30.0, "120": 120.0,
}

print("\n[严格版] 只允许单一因子，不再乘除")
print(f"{'因子':26s} {'x':>12s} {'G_pred':>14s} {'偏差%':>11s}  判决")
print("-" * 78)
strict_hits = []
for name, x in list(poly.items()) + list(alg.items()):
    gp = (x * J / 10) ** 2
    dev = (gp / GN - 1) * 100
    hit = abs(dev) < TOL
    if hit:
        strict_hits.append(name)
    print(f"{name:26s} {x:12.9f} {gp:14.6e} {dev:+11.4f}   {'*** 命中 ***' if hit else ''}")

print("-" * 78)
print(f"严格版命中数 = {len(strict_hits)} -> {strict_hits}")

# ---- 宽松版：允许乘除一个组合数 ----
mult = {
    "1": 1.0, "2": 2.0, "3": 3.0, "4": 4.0, "5": 5.0, "6": 6.0,
    "10": 10.0, "12": 12.0, "20": 20.0, "30": 30.0, "60": 60.0, "120": 120.0,
    "sqrt2": math.sqrt(2), "sqrt5": sqrt5, "sqrt10": math.sqrt(10),
    "phi": phi, "sqrt(phi)": math.sqrt(phi),
}

print("\n[宽松版] 允许 x 乘以或除以一个组合数 c")
print("-" * 78)
loose = []
for name, x in list(poly.items()) + list(alg.items()):
    for cname, c in mult.items():
        for op, val in (("*", x * c), ("/", x / c)):
            gp = (val * J / 10) ** 2
            dev = (gp / GN - 1) * 100
            if abs(dev) < TOL:
                loose.append((name, op, cname, val, dev))

print(f"宽松版命中数 = {len(loose)}")
seen = set()
for name, op, cname, val, dev in loose:
    print(f"  {name:24s} {op} {cname:10s} = {val:11.7f}   偏差 {dev:+.5f}%")
    seen.add(name)
print(f"  涉及的不同基础因子数 = {len(seen)} -> {sorted(seen)}")

# ---- 根因子归并：把 x/sqrt10 之类的等价关系点出来 ----
print("\n[核对] 原文因子与十二面体面外接圆半径的关系")
Rf = math.sqrt((5 + sqrt5) / 10)
print(f"  十二面体面外接圆 R_f = sqrt((5+sqrt5)/10) = {Rf:.9f}")
print(f"  R_f * sqrt(10) = {Rf * math.sqrt(10):.9f}")
print(f"  sqrt(5+sqrt5)  = {math.sqrt(5 + sqrt5):.9f}")
print(f"  两者差 {abs(Rf * math.sqrt(10) - math.sqrt(5 + sqrt5)):.2e}  <- 恒等")
print(f"\n  原文写的 sqrt(5+sqrt5)/10 = {math.sqrt(5 + sqrt5) / 10:.9f}")
print(f"  等价于 R_f/(sqrt(10)/1) ... 即 R_f * sqrt(10)/10 = R_f/sqrt(10) = {Rf / math.sqrt(10):.9f}")
