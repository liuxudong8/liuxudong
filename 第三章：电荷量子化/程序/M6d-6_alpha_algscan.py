# -*- coding: utf-8 -*-
"""
M6d-6  alpha^-1 = 24*pi/sin(theta12) 的代数闭式穷举

问题：sin(theta12) 是否是一个"好看"的代数数？
     若否，"由 H3/A5 特征标严格导出 theta12" 这句话就只是 5 位拟合的修辞。

关键逻辑：A5CharQ5（H:\\lean\\work\\Windows-RH-Lean-PC3）已形式化证明
         A5 的三维不可约特征标域 = Q(sqrt5)。
         故若 sin(theta12) 来自 A5 特征标 / r=5 的量子 6j（其值全在 Q(sqrt5)），
         它必须落在 Q(sqrt5) 里。→ 直接穷举 Q(sqrt5) 即可判定。

用法：& "C:\\Program Files\\Python310\\python.exe" M6d-6_alpha_algscan.py
"""
import math
import mpmath as mp

mp.mp.dps = 60
PI = mp.pi
A_EXP = mp.mpf("137.035999177")      # CODATA 2022, alpha^-1
SIG = mp.mpf("0.0000000021")         # 其 1-sigma 绝对误差

S_STAR = 24 * PI / A_EXP             # alpha 精确命中所需的 sin(theta12)
Q_STAR = A_EXP / PI                  # = 24 / S_STAR = alpha^-1 / pi
S_OWN = mp.mpf(1) / mp.mpf("1.8175")  # 论文实际用的 z
S_TH = mp.sin(mp.mpf("33.38124") * PI / 180)   # 由 theta12=33.38124 度算

R5 = mp.sqrt(5)
PHI = (1 + R5) / 2


def alpha_of(s):
    return 24 * PI / s


def line(s, tag):
    a = alpha_of(s)
    d = a - A_EXP
    print("%-30s s=%s  alpha^-1=%s  diff=%s  sigma=%s" % (
        tag, mp.nstr(s, 14), mp.nstr(a, 14), mp.nstr(d, 5), mp.nstr(d / SIG, 5)))


def digits(x, y):
    """x 与 y 一致的十进制位数"""
    d = abs(x - y) / abs(y)
    if d == 0:
        return 99
    return float(-mp.log10(d))


print("=" * 78)
print("[0] 三个候选目标值")
print("=" * 78)
line(S_STAR, "S_STAR = 24pi/alpha_exp")
line(S_OWN, "S_OWN  = 1/1.8175")
line(S_TH, "S_TH   = sin(33.38124deg)")
print()
print("S_STAR 与 S_OWN 差      :", mp.nstr(S_STAR - S_OWN, 6),
      " 一致位数:", round(digits(S_STAR, S_OWN), 2))
print("S_STAR 与 S_TH  差      :", mp.nstr(S_STAR - S_TH, 6),
      " 一致位数:", round(digits(S_STAR, S_TH), 2))
print("把 S_STAR 换成 S_OWN 造成的 alpha^-1 偏差 =",
      mp.nstr(alpha_of(S_OWN) - A_EXP, 5), "=",
      mp.nstr((alpha_of(S_OWN) - A_EXP) / SIG, 5), "sigma")
print()
print("里数: 1.8175 = 727/400 ; 24*1.8175 = 43.62 = 2181/50 ; 2181 = 3 x 727 (727 素数)")

# ---------------------------------------------------------------- Q(sqrt5) 穷举
print()
print("=" * 78)
print("[A] Q(sqrt5) 穷举：s = (a + b*sqrt5)/c ，|a|,|b| <= B ，1 <= c <= C")
print("    对 s*、s^2、以及 tan 各做一遍（用双精度筛，最优点再用 60 位复核）")
print("=" * 78)


def q5_scan(sf, r5f, B, C):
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


def report_q5(name, s_mp, B=400, C=400):
    sf = float(s_mp)
    r5f = math.sqrt(5.0)
    res, a, b, c = q5_scan(sf, r5f, B, C)
    val = (mp.mpf(a) + mp.mpf(b) * R5) / mp.mpf(c)
    dev = val - s_mp
    print()
    print("-- %s  (B=C=%d)" % (name, B))
    print("   最接近的 Q(sqrt5) 元素: (%d + %d*sqrt5)/%d = %s"
          % (a, b, c, mp.nstr(val, 16)))
    print("   偏差 = %s   相对 = %s   一致位数 = %.2f"
          % (mp.nstr(dev, 5), mp.nstr(dev / s_mp, 4), digits(val, s_mp)))
    print("   若有精确表示，偏差应为 0；这里偏差 >> 1e-10 ⇒ 不在该高度的 Q(sqrt5) 内")


report_q5("s*  (sin theta12 本身)", S_STAR)
report_q5("s*^2  (sin^2 theta12)", S_STAR ** 2)
report_q5("tan theta12 = s*/sqrt(1-s*^2)", S_STAR / mp.sqrt(1 - S_STAR ** 2))
report_q5("s_own = 1/1.8175", S_OWN)

# ---------------------------------------------------------------- 具体好看的式
print()
print("=" * 78)
print("[B] 逐条枚举'好看'的闭式（A5/二十面体/量子维数/三角函数）")
print("=" * 78)

cands = {}


def add(name, v):
    try:
        vf = float(v)
    except Exception:
        return
    if 0.40 < vf < 0.72:
        cands.setdefault(name, mp.mpf(vf))


# A5 特征标 / 黄金比
add("1/phi", 1 / PHI)
add("phi/3", PHI / 3)
add("phi/4", PHI / 4)
add("1/(phi^2)", 1 / PHI ** 2)
add("1/(2*phi)", 1 / (2 * PHI))
add("sqrt5/4", R5 / 4)
add("1/sqrt5", 1 / R5)
add("(sqrt5-1)/4  [c5]", (R5 - 1) / 4)
add("(1+sqrt5)/4  [g5]", (1 + R5) / 4)
add("(5-sqrt5)/8", (5 - R5) / 8)
add("sqrt((5-sqrt5)/8) = sin(pi/5)", mp.sqrt((5 - R5) / 8))
add("sqrt((5+sqrt5)/8) = cos(pi/5)", mp.sqrt((5 + R5) / 8))
add("1/phi^2/... 3sqrt5-9", 3 * R5 - 9)
add("sin(2pi/5)", mp.sin(2 * PI / 5))
add("cos(2pi/5)", mp.cos(2 * PI / 5))
add("2cos(pi/5)/... =phi/1", 2 * mp.cos(PI / 5))
add("sqrt(3/10)", mp.sqrt(mp.mpf(3) / 10))
add("1/sqrt(3.3)", 1 / mp.sqrt(mp.mpf("3.3")))
add("sqrt(5)/sqrt(3.3)", R5 / mp.sqrt(mp.mpf("3.3")))

# 量子维数 r=5 (level 3): d=(1,phi,phi,1), D=sqrt(5+sqrt5)
D5 = mp.sqrt(5 + R5)
add("1/D5", 1 / D5)
add("phi/D5", PHI / D5)
add("phi^2/D5", PHI ** 2 / D5)
add("D5/... 1/(2D5)", 1 / (2 * D5))
add("sqrt(2/5)*sin(pi/5)", mp.sqrt(mp.mpf(2) / 5) * mp.sin(PI / 5))
add("S00=0.371748... +0.18", mp.sqrt(mp.mpf(2) / 5) * mp.sin(PI / 5) + mp.mpf("0.18"))

# 三角函数网格 sin/cos(k pi/n)
for n in range(3, 41):
    for k in range(1, 2 * n):
        t = PI * k / n
        add("sin(%dpi/%d)" % (k, n), mp.sin(t))
        add("cos(%dpi/%d)" % (k, n), mp.cos(t))

# Jones 相关：|V(e^{i pi/5})| = 1.542
for base, nm in ((mp.mpf("1.542"), "1.542"), (mp.mpf("1.5420"), "1.5420")):
    add("1/%s" % nm, 1 / base)
    add("1/%s^2" % nm, 1 / base ** 2)
    add("%s/... 1/(2*%s)" % (nm, nm), 1 / (2 * base))

best = sorted(cands.items(), key=lambda kv: abs(kv[1] - S_STAR))[:14]
print()
print("%-34s %-20s %-22s %-8s %-12s" % ("候选", "值", "隐含 alpha^-1", "一致位数", "sigma"))
for nm, v in best:
    a = alpha_of(v)
    print("%-34s %-20s %-22s %-8.2f %-12s" % (
        nm, mp.nstr(v, 12), mp.nstr(a, 12), digits(v, S_STAR),
        mp.nstr((a - A_EXP) / SIG, 3)))

print()
print("注：要在 1e-10 相对精度上站住（= 实验精度），需要 |s - s*| < %.1e" % float(S_STAR * mp.mpf("1.5e-10")))

# ---------------------------------------------------------------- 判决
print()
print("=" * 78)
print("[C] 判决")
print("=" * 78)
print("S_STAR 需要的 sin(theta12) =", mp.nstr(S_STAR, 18))
print("论文给的               z =", mp.nstr(S_OWN, 18), " (=1/1.8175)")
print("由 theta=33.38124deg 算 = ", mp.nstr(S_TH, 18))
print()
print("1/24pi 是精确的（= (5/30)/4pi）；整条式子的全部不确定性都在 sin(theta12)。")
print("整条式子等价于： alpha^-1 = 43.62 * pi = (2181/50) * pi")
