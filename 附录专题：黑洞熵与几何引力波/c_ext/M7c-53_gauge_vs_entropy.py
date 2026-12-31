# -*- coding: utf-8 -*-
"""
M7c-53  ln4 是熵还是标号规范项：把 4^T 换成 1，看 s_n 落不落回 0.5 线

M7c-52 给的闭式：m = P_T · 4^T · C / |Aut|。把 T=2n 代进去，raw_n 严格分解成三块：

    raw_n = P_n · 4^(2n) · Σ_i (C_i / |Aut_i|)        i 跑遍该层的所有类

（核对：n=1  2·16·1.5 = 48；n=2  4·256·2.25 = 2304；n=3  6·4096·60 = 1474560）

本关要答的一句话：把 4^(2n) 这一块拿掉，s_n 会不会落回 M0-10/M0-11 那条 ~0.5 的线？
答：不会。它落 1.0986 / 1.0986 / 1.9619（每层因子 3）。落回 0.5 线的是"把所有指数因子都
拿掉"的口径，而那条线上的 0.5 不是极限值，是"序列亚指数"取 ln/n 的小 n 读数。

执行：
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-53_gauge_vs_entropy.py
"""
import os
from fractions import Fraction as F
import itertools

from mpmath import mp, mpf, log, sqrt, pi, nstr

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-53_gauge_vs_entropy.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); _buf.append(s)

mp.dps = 30

# ---------------- 三点的实测数据（全部来自 M7c-51 / M7c-52 的既有产物） ----------------
# 每层：类数 c_n、每类的 (T, |Aut|, C)
LAYERS = {
    1: [(2, 8, 6), (2, 8, 6)],                                    # m003, m004
    2: [(4, 16, 18), (4, 16, 18)],                                # m206, m207
    3: [(6, 8, 96), (6, 4, 64), (6, 8, 44), (6, 2, 42),
        (6, 24, 66), (6, 24, 66)],                                # s955..s961 去 s959
}
C_N = {1: 2, 2: 2, 3: 6, 4: 6, 5: 15}                              # M7c-39/40 口径 A


def pieces(n):
    """raw_n 的三块：P_n, 4^T, Σ C/|Aut|"""
    T = 2 * n
    Pn = T                                   # 十个对象实测 P_T = T
    four = F(4) ** T
    S = sum(F(C, A) for (t, A, C) in LAYERS[n])
    return Pn, four, S


def raw(n):
    Pn, four, S = pieces(n)
    return Pn * four * S


def s_of(x, n):
    return log(mpf(x.numerator) / mpf(x.denominator)) / n


def main():
    P("=" * 80)
    P("M7c-53  ln4 是熵还是标号规范项")
    P("=" * 80)

    # ---------------- A
    P("")
    P("=" * 80)
    P("[A] 先把分解写对：raw_n = P_n · 4^(2n) · Σ_i (C_i/|Aut_i|)")
    P("=" * 80)
    P("")
    P("    n  T   P_n  4^T     Σ C/|Aut|        raw_n        三项分别取 ln")
    P("    -- --  ---  -----   -------------    ----------   -------------------------")
    for n in (1, 2, 3):
        Pn, four, S = pieces(n)
        r = raw(n)
        P("    %-2d %-2d  %-3d  %-6d  %-13s  %-11d  %s + %s + %s"
          % (n, 2 * n, Pn, int(four), ("%d/%d" % (S.numerator, S.denominator)),
             r.numerator, nstr(log(mpf(Pn)), 8), nstr(log(mpf(int(four))), 8),
             nstr(log(mpf(S.numerator) / mpf(S.denominator)), 8)))
    P("")
    P("    核对：raw = %d / %d / %d，与 M7c-51/52 的实测 48 / 2304 / 1474560 一致。"
      % (raw(1).numerator, raw(2).numerator, raw(3).numerator))
    P("    注意 Σ C/|Aut| 不是 c_n：n=1 是 1.5、n=2 是 2.25、n=3 是 60。")
    P("    也就是'标号口径'与'类口径'之间不是乘一个常数因子，是换一个加和项数。")

    # ---------------- B
    P("")
    P("=" * 80)
    P("[B] 实验：把 4^(2n) 换成 1，s_n 落在哪")
    P("=" * 80)
    P("")
    hdr = "    n   K1 标号全   K2 去掉4^T   K4 只数类   K5 每体(K4/2)"
    P(hdr)
    P("    --  ---------   ---------   ---------   -------------")
    for n in (1, 2, 3):
        Pn, four, S = pieces(n)
        k1 = s_of(Pn * four * S, n)
        k2 = log(mpf(Pn) * mpf(S.numerator) / mpf(S.denominator)) / n
        k4 = log(mpf(C_N[n])) / n
        P("    %-2d  %-10s  %-10s  %-9s  %s"
          % (n, nstr(k1, 8), nstr(k2, 8), nstr(k4, 8), nstr(k4 / 2, 8)))
    P("")
    P("    K2 每层因子：")
    for n in (1, 2, 3):
        Pn, four, S = pieces(n)
        x = mpf(Pn) * mpf(S.numerator) / mpf(S.denominator)
        P("      n=%d   P·Σ = %-10s   ^(1/%d) = %s" % (n, nstr(x, 8), n, nstr(x ** (mpf(1) / n), 8)))
    P("")
    P("    **判决：4^T 拿掉后 s = 1.0986 / 1.0986 / 1.9619，没有落回 0.5。**")
    P("    落回 0.5 线的是 K4（只数类）：0.6931 / 0.3466 / 0.5973。两者差 1.6～3.3 倍。")

    # ---------------- C
    P("")
    P("=" * 80)
    P("[C] 为什么 4^T 拿掉也不够：它只是四个标号因子之一")
    P("=" * 80)
    P("")
    P("    因子        乘上它改什么                     改同构类吗   是不是规范")
    P("    ----------  -----------------------------   ----------   ----------")
    P("    P_n         四面体的编号（生成顺序）            否           是")
    P("    4^(2n)      每体的角标号（2-2 分裂后的剩余）    否           是")
    P("    C           每体 b 着色的全局取值               否           是")
    P("    1/|Aut|     同一张表被重标号数到的次数         否           是")
    P("    c_n         类的个数                          是（它就数类） 否")
    P("")
    P("    数值支撑（n=1）：raw_1 = 2 类 × 24。那 24 就是同一个复形的 24 张合格表；")
    P("    它们两两同构（M7c-52 §4 的端到端复核：枚举全部 (σ,ν) 只得到 24 张、1 个同构类）。")
    P("    所以 raw_n 与 c_n 的差不是'一个常数倍'：n=1 是 ×24、n=2 是 ×1152、n=3 是 ×67584…×516096。")
    P("    这对'标号也是物理态'那条立场是坏消息 —— 冗余不是常数。")

    # ---------------- D
    P("")
    P("=" * 80)
    P("[D] 0.5 那条线是什么：两条分支，都不是 0.5 这个值")
    P("=" * 80)
    P("")
    P("    K4 五点（ln c_n / n）：")
    vals = []
    for n in (1, 2, 3, 4, 5):
        v = log(mpf(C_N[n])) / n
        vals.append(v)
    P("      " + "   ".join("n=%d: %s" % (n, nstr(v, 6)) for n, v in zip((1, 2, 3, 4, 5), vals)))
    P("")
    rho_end = (mpf(C_N[5]) / mpf(C_N[1])) ** (mpf(1) / 4)
    P("    两端几何均值 rho = (c_5/c_1)^(1/4) = (15/2)^(1/4) = %s" % nstr(rho_end, 10))
    P("    ln rho = %s   <-- 这就是 M7c-40 报的 0.5037（四点小数点后全同）" % nstr(log(rho_end), 8))
    P("")
    P("    但这只是**两端**的读数（纪律 145/149：两点可乘不许当律）。两条真正的分支是：")
    P("      分支 S（亚指数）：c_n 不指数长 -> s_class = lim ln c_n/n = 0")
    P("      分支 E（指数）：c_n ~ rho^n  -> s_class = ln rho = %s" % nstr(log(rho_end), 6))
    P("    五点无法分开这两支：ln c_n/n 在 0.35～0.69 之间非单调摆动，看不到收敛方向。")
    P("    所以'0.5 那条线'的字面意思不是'熵密度 0.5'，是'没有可分辨的指数增长'。")

    # ---------------- E
    P("")
    P("=" * 80)
    P("[E] 靶在哪：s = pi（M0-12 的桥），不是 1/4")
    P("=" * 80)
    target = pi
    k1 = s_of(raw(3), 3)
    P("")
    P("    M0-11 §3 拿 S/Vol 与 1/4 比，**M0-12 判该比较量纲不成立并撤回**（纪律 101）；")
    P("    正确的桥 s = pi (l/l_P)^2，故无参数靶是 s = pi = %s。" % nstr(pi, 10))
    P("")
    P("    口径                           s            s/pi       与靶的相对偏差")
    P("    ----------------------------   ----------   ---------   --------------")
    P("    K1 标号全（n=3）               %-12s %-11s %s%%"
      % (nstr(k1, 8), nstr(k1 / pi, 8), nstr((k1 / pi - 1) * 100, 6)))
    P("    K1 标号渐近 ln16               %-12s %-11s %s%%"
      % (nstr(2 * log(mpf(4)), 8), nstr(2 * log(mpf(4)) / pi, 8),
         nstr((2 * log(mpf(4)) / pi - 1) * 100, 6)))
    P("    K4 类口径（两端 rho）          %-12s %-11s %s%%"
      % (nstr(log(rho_end), 8), nstr(log(rho_end) / pi, 8),
         nstr((log(rho_end) / pi - 1) * 100, 6)))
    P("    K4 类口径（亚指数支）          %-12s %-11s %s%%"
      % ("0", "0", "-100"))
    P("")
    P("    换算：pi/ln16 = %s，pi/ln rho = %s"
      % (nstr(pi / (2 * log(mpf(4))), 8), nstr(pi / log(rho_end), 8)))
    P("")
    P("    即：物理上允许的口径（K4）离靶 6 倍以上；最接近靶的那个口径是 K1（差 11.75%），")
    P("    而 K1 恰恰是必须被排除的规范口径。这个'最接近'不是好消息，是嫌疑。")

    # ---------------- F
    P("")
    P("=" * 80)
    P("[F] 判决")
    P("=" * 80)
    P("    N1  raw_n 严格分解为 P_n · 4^(2n) · Σ(C_i/|Aut_i|)，三点核对无误（48/2304/1474560）。")
    P("    N2  把 4^(2n) 换成 1，s = 1.0986 / 1.0986 / 1.9619（每层因子 3），**不落 0.5**。")
    P("        所以'4^T 是规范'这个判断对，但'只去掉 4^T 就回到熵'这个动作错：")
    P("        P_n 与 Σ(C/|Aut|) 同样是标号计数，去掉一个还留三个。")
    P("    N3  落回 0.5 线的是'只数类'口径，而那条线上的 0.5 = (15/2)^(1/4) 的两端读数，")
    P("        不是极限。两支：0（亚指数）或 ln rho = 0.5037（指数），五点分不开。")
    P("    N4  判据（离散、无参数）：因子是规范的 <=> 乘它不改变同构类。四过一不过；")
    P("        唯一不过的是 c_n，而 c_n 是亚指数候选。故 ln4 是规范，不是熵。")
    P("    N5  靶是 s = pi（M0-12），不是 1/4。K4 差 6 倍以上，K1 差 11.75% 但它是规范口径。")
    P("    N6  勘误：M7c-52 §7 那句'ln16/pi 与 1/4 差 3.53 倍'复活了 M0-12 已撤的量纲比较，")
    P("        作废。正确写法：ln16/pi = 0.8825，对靶 s=pi 是 -11.75%。")


if __name__ == "__main__":
    main()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
