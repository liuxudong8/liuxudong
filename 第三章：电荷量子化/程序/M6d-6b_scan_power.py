# -*- coding: utf-8 -*-
"""
M6d-6b  "找闭式"这个判据有没有鉴别力？
(1) Q(sqrt5) 的匹配精度如何随分母上限 C 变化 -> 若 dev ~ 1/C 就是稠密性，不是结构
(2) 小高度 (|a|,|b|,c <= 20) 的 Q(sqrt5) 里，最好只到几位？
(3) 顺带核实：三叶结 Jones 在 q=e^{i pi/5} 处的模是否恰为 phi
"""
import math
import mpmath as mp

mp.mp.dps = 60
PI = mp.pi
A_EXP = mp.mpf("137.035999177")
SIG = mp.mpf("0.0000000021")
S_STAR = 24 * PI / A_EXP
R5 = mp.sqrt(5)
PHI = (1 + R5) / 2

r5f = math.sqrt(5.0)
sf = float(S_STAR)


def scan(B, C):
    best = None
    for c in range(1, C + 1):
        cs = c * sf
        for b in range(-B, B + 1):
            r = cs - b * r5f
            a = round(r)
            res = abs(r - a)
            if best is None or res < best[0]:
                best = (res, a, b, c)
    return best


print("=" * 86)
print("[1] 匹配精度 vs 分母上限 C   (s* = 24pi/137.035999177 = %s)" % mp.nstr(S_STAR, 16))
print("=" * 86)
print("%6s %14s %22s %10s %14s" % ("C", "min|dev|", "(a,b,c)", "一致位数", "隐含 alpha^-1 偏差(sigma)"))
rows = []
for C in (5, 10, 20, 50, 100, 200, 400, 800):
    res, a, b, c = scan(C, C)
    val = (mp.mpf(a) + mp.mpf(b) * R5) / mp.mpf(c)
    dev = val - S_STAR
    dd = float(-mp.log10(abs(dev) / S_STAR))
    ainv = 24 * PI / val
    sig = (ainv - A_EXP) / SIG
    rows.append((C, abs(dev), dd, sig))
    print("%6d %14s (%6d,%5d,%4d) %10.2f %14s" % (
        C, mp.nstr(abs(dev), 4), a, b, c, dd, mp.nstr(sig, 4)))
print()
print("C 每翻一倍，dev 大致减半 => dev ~ 1/C：这是 Q(sqrt5) 的稠密性，不是几何。")
print("推论：'我能找到一个闭式使 alpha^-1 对上 10 位' 永远为真（取 c ~ 1e5 即可），")
print("      所以 '有闭式' 不是判据；判据是 '闭式的系数足够小 且 被独立导出'。")

print()
print("=" * 86)
print("[2] 小高度 Q(sqrt5)（|a|,|b|,c <= 20）：A5 特征标/量子维数能给出的那种规模")
print("=" * 86)
best = []
for c in range(1, 21):
    for b in range(-20, 21):
        for a in range(-20, 21):
            v = (a + b * r5f) / c
            if 0.40 < v < 0.72:
                best.append((abs(v - sf), a, b, c, v))
best.sort()
print("%14s %22s %12s %12s %20s" % ("min|dev|", "(a,b,c)", "值", "一致位数", "隐含 alpha^-1"))
for dev, a, b, c, v in best[:12]:
    val = (mp.mpf(a) + mp.mpf(b) * R5) / mp.mpf(c)
    d = abs(val - S_STAR)
    dd = float(-mp.log10(d / S_STAR))
    print("%14s (%4d,%3d,%3d) %12.9f %12.2f %20s" % (
        mp.nstr(d, 4), a, b, c, v, dd, mp.nstr(24 * PI / val, 12)))
print()
d0 = best[0][0]
print("小高度里的最好成绩：一致 %.2f 位，alpha^-1 偏 %s sigma。"
      % (float(-mp.log10(d0 / sf)), mp.nstr((24 * PI / ((mp.mpf(best[0][1]) + mp.mpf(best[0][2]) * R5) / best[0][3]) - A_EXP) / SIG, 3)))

print()
print("=" * 86)
print("[3] 三叶结 Jones 在 q = e^{i pi/5} 与 e^{2 pi i/5} 处的模（精确值）")
print("=" * 86)
for k, tag in ((1, "e^{i pi/5}"), (2, "e^{2 pi i/5}")):
    t = mp.e ** (2 * PI * 1j * k / 10)          # e^{i pi k/5}
    V = -t ** -4 + t ** -3 + t ** -1            # 三叶结 (左手)
    mod = abs(V)
    print("  |V(%s)| = %s     |V|^2 = %s" % (tag, mp.nstr(mod, 14), mp.nstr(mod ** 2, 14)))
print()
print("  phi              =", mp.nstr(PHI, 14), "  phi^2 =", mp.nstr(PHI ** 2, 14))
print("  (7-sqrt5)/2      =", mp.nstr((7 - R5) / 2, 14))
print("  检查 |V(e^{i pi/5})| == phi ?", mp.nstr(abs(abs(mp.e ** (2 * PI * 1j / 10) ** -4
      + 0) * 0 + 0), 3) if False else mp.nstr(abs(-(mp.e ** (2 * PI * 1j / 10)) ** -4
      + (mp.e ** (2 * PI * 1j / 10)) ** -3 + (mp.e ** (2 * PI * 1j / 10)) ** -1) - PHI, 4))
print("  检查 |V(e^{2 pi i/5})|^2 == (7-sqrt5)/2 ?",
      mp.nstr(abs(abs(-(mp.e ** (4 * PI * 1j / 10)) ** -4 + (mp.e ** (4 * PI * 1j / 10)) ** -3
      + (mp.e ** (4 * PI * 1j / 10)) ** -1) ** 2 - (7 - R5) / 2), 4))
print()
for th in ("33.56",):
    s = mp.sin(mp.mpf(th) * PI / 180)
    print("  论文的 |V|=1.542 -> theta12=%s deg -> sin=%s -> alpha^-1=%s (偏 %s sigma)"
          % (th, mp.nstr(s, 10), mp.nstr(24 * PI / s, 12), mp.nstr((24 * PI / s - A_EXP) / SIG, 3)))
s56 = mp.sqrt(mp.mpf(11) / 6)
print("  若 theta12 = arccos(5/6) 精确 => sin = sqrt11/6 =", mp.nstr(s56, 10),
      "=> alpha^-1 =", mp.nstr(24 * PI / s56, 12),
      " 偏", mp.nstr((24 * PI / s56 - A_EXP) / SIG, 3), "sigma")
