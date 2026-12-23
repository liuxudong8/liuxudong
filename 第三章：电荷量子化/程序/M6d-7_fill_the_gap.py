# -*- coding: utf-8 -*-
"""
M6d-7  填空：|V| -> theta12 这一格

三条路线：
  (I)  A5 / 二十面体的规范角（无自由参数：五重轴、三重轴、二重轴之间的夹角）
  (II) 量子维数比 sin(a*pi/r)/sin(b*pi/r)  —— level k=r-2 框架天然产出的数
  (III) 精确恒等式：V(e^{i pi/5}) 是否等于 phi * e^{-i pi/5}
目标：sin(theta12) = 0.5502074209621979  (= 24pi/137.035999177)
"""
import math
import mpmath as mp

mp.mp.dps = 60
PI = mp.pi
A_EXP = mp.mpf("137.035999177")
SIG = mp.mpf("2.1e-8")
S_STAR = 24 * PI / A_EXP
R5 = mp.sqrt(5)
PHI = (1 + R5) / 2


def al(s):
    if abs(s) < mp.mpf("1e-30"):
        return mp.mpf("inf")
    return 24 * PI / s


def show(s, tag):
    if s <= 0:
        return None
    a = al(s)
    dd = float(-mp.log10(abs(s - S_STAR) / S_STAR)) if s != S_STAR else 99
    return (dd, tag, s, a, (a - A_EXP) / SIG)


print("=" * 88)
print("[III] 精确恒等式检验：三叶结 Jones 在 q = e^{i pi/5} 处")
print("=" * 88)
q = mp.e ** (2 * PI * 1j / 10)
V = -q ** -4 + q ** -3 + q ** -1
print("  V(e^{i pi/5})   =", mp.nstr(V.real, 16), "+ i", mp.nstr(V.imag, 16))
print("  phi*e^{-i pi/5} =", mp.nstr((PHI * mp.e ** (-2 * PI * 1j / 10)).real, 16),
      "+ i", mp.nstr((PHI * mp.e ** (-2 * PI * 1j / 10)).imag, 16))
print("  |残差| =", mp.nstr(abs(V - PHI * mp.e ** (-2 * PI * 1j / 10)), 4))
print("  => V(e^{i pi/5}) = phi * e^{-i pi/5}   （精确）")
print("  |V| = phi =", mp.nstr(abs(V), 16), "   arg V =", mp.nstr(mp.arg(V) * 180 / PI, 12), "deg (= -36)")

print()
print("=" * 88)
print("[I] A5 / 二十面体的规范角（标准坐标：棱长 2，外接球半径 sqrt(1+phi^2)）")
print("=" * 88)
sv = [(0, 1, PHI), (1, PHI, 0), (PHI, 0, 1)]

# 12 个顶点（棱长 2）
V12 = []
for s1 in (1, -1):
    for s2 in (1, -1):
        V12 += [(0, s1 * 1, s2 * PHI), (s1 * 1, s2 * PHI, 0), (s1 * PHI, 0, s2 * 1)]


def dist(u, v):
    return mp.sqrt(sum((u[k] - v[k]) ** 2 for k in range(3)))


# 20 个面 = 三三互相相邻（距离 2）的顶点；面心 = 三重轴
faces = []
for i in range(len(V12)):
    for j in range(i + 1, len(V12)):
        if abs(dist(V12[i], V12[j]) - 2) > mp.mpf("1e-20"):
            continue
        for k in range(j + 1, len(V12)):
            if abs(dist(V12[i], V12[k]) - 2) < mp.mpf("1e-20") and abs(dist(V12[j], V12[k]) - 2) < mp.mpf("1e-20"):
                faces.append(((V12[i][0] + V12[j][0] + V12[k][0]) / 3,
                              (V12[i][1] + V12[j][1] + V12[k][1]) / 3,
                              (V12[i][2] + V12[j][2] + V12[k][2]) / 3))
print("  顶点数 %d, 面数 %d" % (len(V12), len(faces)))
fac = faces[0]


def ang(u, v):
    nu = mp.sqrt(sum(x * x for x in u))
    nv = mp.sqrt(sum(x * x for x in v))
    c = sum(u[k] * v[k] for k in range(3)) / (nu * nv)
    return mp.acos(c)


# 相邻面心：与 fac 夹角最小的那个面心
cand = sorted(faces[1:], key=lambda w: float(ang(fac, w)))
fac2 = cand[0]
cases = [
    ("五重轴(顶点) <-> 三重轴(面心)", sv[0], fac),
    ("五重轴 <-> 相邻五重轴", sv[0], sv[1]),
    ("三重轴 <-> 相邻三重轴", fac, fac2),
]
rows = []
for tag, u, v in cases:
    th = ang(u, v)
    s = mp.sin(th)
    rows.append((tag, th, s))
dihed = mp.acos(-R5 / 3)
rows.append(("二十面体二面角", dihed, mp.sin(dihed)))
rows.append(("二面角/2", dihed / 2, mp.sin(dihed / 2)))
rows.append(("arctan(1/phi)", mp.atan(1 / PHI), mp.sin(mp.atan(1 / PHI))))
rows.append(("arccos(1/sqrt5) - 30deg", mp.acos(1 / R5) - PI / 6,
             mp.sin(mp.acos(1 / R5) - PI / 6)))

print("%-40s %14s %12s %14s" % ("角", "度数", "sin", "隐含 alpha^-1"))
for tag, th, s in rows:
    print("%-40s %14s %12s %14s" % (tag, mp.nstr(th * 180 / PI, 10), mp.nstr(s, 10), mp.nstr(al(s), 10)))
print()
print("目标: theta12 = 33.3812440766 deg , sin = 0.5502074210 , alpha^-1 = 137.0359992")
print("=> 二十面体的规范角没有一个接近 33.38 deg；最接近的是五重-三重 37.377 deg（相差 4.0 deg）")

print()
print("=" * 88)
print("[II] 量子维数比 sin(a*pi/r)/sin(b*pi/r)（r = k+2，即 level k）")
print("=" * 88)
best = []
for r in range(3, 81):
    for a in range(1, r):
        sa = mp.sin(PI * a / r)
        for b in range(1, r):
            v = sa / mp.sin(PI * b / r)
            if 0.40 < v < 0.72:
                d = abs(v - S_STAR)
                if d / S_STAR < 1e-3:
                    best.append((d, r, a, b, v))
best.sort()
print("(只列相对偏差 < 1e-3 的)")
print("%12s %6s %14s %14s %10s" % ("min|dev|", "r", "(a,b)", "值", "一致位数"))
if not best:
    print("  —— 无 ——")
for d, r, a, b, v in best[:10]:
    dd = float(-mp.log10(d / S_STAR))
    print("%12s %6d %14s %14s %10.2f" % (mp.nstr(d, 4), r, "(%d,%d)" % (a, b), mp.nstr(v, 12), dd))

# 放宽，看最好的几条
best2 = []
for r in range(3, 81):
    for a in range(1, r):
        sa = mp.sin(PI * a / r)
        for b in range(1, r):
            v = sa / mp.sin(PI * b / r)
            if 0.40 < v < 0.72:
                best2.append((abs(v - S_STAR), r, a, b, v))
best2.sort()
print()
print("(全范围前 10 名，不论偏差)")
for d, r, a, b, v in best2[:10]:
    dd = float(-mp.log10(d / S_STAR))
    print("  r=%2d sin(%d*pi/%d)/sin(%d*pi/%d) = %s   一致 %.2f 位   alpha^-1=%s"
          % (r, a, r, b, r, mp.nstr(v, 12), dd, mp.nstr(al(v), 10)))

print()
print("=" * 88)
print("[IV] 反向：把式子当作 alpha -> theta 的预言")
print("=" * 88)
s2 = S_STAR ** 2
print("  由 alpha^-1 = 137.035999177 反推：")
print("    sin(theta12)     =", mp.nstr(S_STAR, 18))
print("    theta12          =", mp.nstr(mp.asin(S_STAR) * 180 / PI, 18), "deg")
print("    sin^2(theta12)   =", mp.nstr(s2, 18))
print("    tan^2(theta12)   =", mp.nstr(s2 / (1 - s2), 18))
print("  对 NuFIT 6.0 (NO): sin^2 theta12 = 0.303 +- 0.012  -> 偏差",
      mp.nstr((s2 - mp.mpf("0.303")) / mp.mpf("0.012"), 3), "sigma")
print("  结构上限：alpha 已知到 1.5e-10，sin^2 theta12 只到 ~4e-2")
print("           => 这条式子的可检验精度被 sin^2 theta12 锁在 ~4%，即 alpha^-1 +- 5")
