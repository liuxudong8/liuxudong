# -*- coding: utf-8 -*-
"""角度菜单测试：33.381244077 度 能不能由框架能产生的角给出"""
import math

TAU = 2 * math.pi
th = math.degrees(math.asin(24 * math.pi / 137.035999177))   # 33.381244...
print("目标 theta12 = %.9f deg   (sin=%.9f, cos=%.9f)"
      % (th, math.sin(math.radians(th)), math.cos(math.radians(th))))
print()

best = []

# (a) arccos(p/q)
for q in range(2, 121):
    for p in range(1, q):
        a = math.degrees(math.acos(p / q))
        d = abs(a - th)
        best.append((d, "arccos(%d/%d) = %.6f deg" % (p, q, a)))

# (b) pi * p/q
for q in range(1, 121):
    for p in range(1, 2 * q):
        a = 180.0 * p / q
        d = abs(a - th)
        best.append((d, "pi*%d/%d = %.6f deg" % (p, q, a)))

# (c) 正 4-多胞体的二面角（5-cell / 8-cell / 16-cell / 24-cell / 120-cell / 600-cell）
poly = [
    ("5-cell  dihedral", math.degrees(math.acos(0.25))),
    ("8-cell  dihedral", 90.0),
    ("16-cell dihedral", 120.0),
    ("24-cell dihedral", 120.0),
    ("120-cell dihedral", 144.0),
    ("600-cell dihedral", 164.4775121859),
]
for nm, a in poly:
    best.append((abs(a - th), "%s = %.6f deg" % (nm, a)))

best.sort()
print("最近 8 个候选：")
for d, s in best[:8]:
    print("   %-34s  差 %.6f deg = %.3e rad" % (s, d, math.radians(d)))
print()
# 框架自己的命中精度：相对 1e-6 -> 角度约 6e-7 rad
print("框架其他命中的精度量级：相对 1e-6  => 角度阈值约 %.2e rad (%.2e deg)"
      % (1e-6, math.degrees(1e-6)))
print("最近候选与目标之比 = %.3e rad / %.3e rad = %.1f 倍"
      % (math.radians(best[0][0]), 1e-6, math.radians(best[0][0]) / 1e-6))
print()
print("=> 若要求与框架其他命中同精度(1e-6)，这一整类角全部落空，差 %.0f 倍以上。"
      % (math.radians(best[0][0]) / 1e-6))
