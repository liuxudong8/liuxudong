# -*- coding: utf-8 -*-
"""
M7c-54  c_n 的亚指数性判掉：拆成 rho_D * rho_p，看哪一条稳

M7c-53 §13 留的判据：c_n ~ (rho_cand * 0.14)^n，故 rho_cand < 7.14 即亚指数。
本关发现那个写法把变量指错了 —— 门槛不是常数 7.14，是 1/rho_D，而且 rho_D 自己就是变量。

数据（全部来自 M7c-40 §5 的普查，精确整数）：
    n       1     2      3       4        5
    c_n     2     2      6       6       15          (口径 A，M7c-39/40)
    单尖点  2    52    913   12241   144016          (普查分母)
    p_n     1   .03846 .006572 .000490 .000104

    c_n = (单尖点总数) * p_n  —— 恒等，不是拟合。

判据：rho_x^(k) = x_k^(1/k)。亚指数 <=> ln c_n/n -> 0 <=> rho_c -> 1。
      rho_c = rho_D * rho_p，两条因子各自可能很稳，乘积却在摆 —— 本关要看的是这个。

执行：
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-54_subexp.py
"""
import os
from mpmath import mp, mpf, log, sqrt, pi, nstr

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-54_subexp.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); _buf.append(s)

mp.dps = 30

C = {1: 2, 2: 2, 3: 6, 4: 6, 5: 15}              # 口径 A 类数
D = {1: 2, 2: 52, 3: 913, 4: 12241, 5: 144016}   # 单尖点、T=2n 的复形类数（普查分母）
PN = {1: '1', 2: '0.0384615', 3: '0.00657174', 4: '0.000490156', 5: '0.000104155'}
P_ = {k: mpf(v) for k, v in PN.items()}
N = [1, 2, 3, 4, 5]


def root(x, k):
    return mpf(x) ** (mpf(1) / k)


def main():
    P("=" * 80)
    P("M7c-54  c_n 的亚指数性：拆成 rho_D · rho_p")
    P("=" * 80)

    # ---------------- A
    P("")
    P("=" * 80)
    P("[A] 恒等式与三条曲线")
    P("=" * 80)
    P("")
    P("    k   T    c_n   单尖点D   p_n          rho_D     rho_p     rho_c=积   校验 c^(1/k)")
    P("    --  --   ---   -------   ----------   -------   -------   --------   -----------")
    for k in N:
        rD = root(D[k], k)
        rp = P_[k] ** (mpf(1) / k)
        rc = root(C[k], k)
        P("    %-2d  %-2d   %-3d   %-7d   %-10s   %-7s   %-7s   %-8s   %s"
          % (k, 2 * k, C[k], D[k], PN[k], nstr(rD, 6), nstr(rp, 6),
             nstr(rD * rp, 6), nstr(rc, 6)))
    P("")
    P("    校核：rho_D*rho_p 与 c^(1/k) 逐行相同（恒等，c = D*p）。")
    P("    相邻比值：")
    P("")
    P("    k    D_k/D_(k-1)    p_k/p_(k-1)    c_k/c_(k-1)")
    P("    --   -----------    -----------    -----------")
    for k in N[1:]:
        P("    %-2d   %-12s   %-12s   %s"
          % (k, nstr(mpf(D[k]) / D[k - 1], 6), nstr(P_[k] / P_[k - 1], 6),
             nstr(mpf(C[k]) / C[k - 1], 6)))

    # ---------------- B
    P("")
    P("=" * 80)
    P("[B] 门槛：亚指数要求 rho_c -> 1，即 rho_p < 1/rho_D")
    P("=" * 80)
    P("")
    P("    k   1/rho_D（门槛）   rho_p（实测）   实测/门槛")
    P("    --  ---------------   -------------   ----------")
    for k in (3, 4, 5):
        rD = root(D[k], k)
        thr = 1 / rD
        rp = P_[k] ** (mpf(1) / k)
        P("    %-2d  %-15s   %-13s   %s"
          % (k, nstr(thr, 6), nstr(rp, 6), nstr(rp / thr, 5)))
    P("")
    P("    读法：rho_p 要掉到 0.093 以下且继续掉，c_n 才是亚指数。")
    P("    实测 0.149 / 0.160，在门槛之上 1.6~1.7 倍，且**不再单调下降**")
    P("    （0.196 -> 0.187 -> 0.149 -> 0.160，最后一步回升）。")
    P("")
    P("    于是判决：**亚指数支在现有五点上不成立。** rho_c = 1.57~1.82 > 1，")
    P("    ln c_n/n 不趋于 0，s_class > 0。")

    # ---------------- C
    P("")
    P("=" * 80)
    P("[C] 稳健性：rho_D 稳、rho_p 半稳、rho_c 最不稳")
    P("=" * 80)
    P("")
    rDs = [root(D[k], k) for k in (3, 4, 5)]
    rcs = [root(C[k], k) for k in N]
    P("    rho_D（k=3,4,5）= %s / %s / %s   -> 极差 %s（占均值 %s%%）"
      % (nstr(rDs[0], 5), nstr(rDs[1], 5), nstr(rDs[2], 5),
         nstr(max(rDs) - min(rDs), 4),
         nstr((max(rDs) - min(rDs)) / (sum(rDs) / 3) * 100, 4)))
    P("    rho_c（k=1..5） = " + " / ".join(nstr(x, 5) for x in rcs)
      + "   -> 极差 " + nstr(max(rcs) - min(rcs), 4))
    P("")
    P("    这就是本关唯一的方法论收获：乘积在摆，因子不摆。")
    P("    rho_D 在 k=3,4,5 上钉在 9.70~10.77，rho_p 在 0.15~0.19，两者都是可读的数；")
    P("    它们的乘积 1.57~1.82 反而看不出趋势 —— 这是纪律 149 的正面用法：")
    P("    先拆因子，逐个看稳不稳，再乘。")

    # ---------------- D
    P("")
    P("=" * 80)
    P("[D] 后果：s_class 的值，与 A/4 的距离（靶 s = pi）")
    P("=" * 80)
    s_end = log((mpf(C[5]) / mpf(C[1])) ** (mpf(1) / 4))
    s_5 = log(mpf(C[5])) / 5
    P("")
    P("    两端读数  s = ln[(c5/c1)^(1/4)] = %s" % nstr(s_end, 10))
    P("    k=5 读数  s = ln(c5)/5         = %s" % nstr(s_5, 10))
    P("    区间      s_class in [%s, %s]" % (nstr(s_end, 6), nstr(s_5, 6)))
    P("")
    P("    靶 s = pi = %s（M0-12 的桥）：" % nstr(pi, 10))
    P("      pi / s_end = %s     相对偏差 %s%%"
      % (nstr(pi / s_end, 6), nstr((s_end / pi - 1) * 100, 6)))
    P("      pi / s_5   = %s     相对偏差 %s%%"
      % (nstr(pi / s_5, 6), nstr((s_5 / pi - 1) * 100, 6)))
    P("")
    P("    即便把 s_class 往上顶到 5 点的最大值，仍然差 5.8 倍以上；")
    P("    亚指数支（s=0）则差无穷。**两支都出局。**")

    # ---------------- E
    P("")
    P("=" * 80)
    P("[E] 判决")
    P("=" * 80)
    P("    N1  c_n = D_n * p_n 是恒等式（D 由普查给整数，p 由 M7c-40 §5 给），不是拟合。")
    P("    N2  亚指数支被否：rho_p = 0.149/0.160 vs 门槛 0.093，且已不再单调下降。")
    P("    N3  s_class in [0.5037, 0.5416]，靶 pi 差 5.80~6.24 倍 —— 结构性差距，")
    P("        不是「收敛未到」。M7c-53 §4 的「两支 0 / 0.5037」现收敛到后一支。")
    P("    N4  本关修正 M7c-53 §13 的判据方向：门槛不是常数 7.14，是 1/rho_D；")
    P("        该盯的变量是 rho_p（「全正则」的收紧速度），不是候选数的增长。")
    P("    N5  方法论：乘积不稳而因子稳，此时必须拆开报（纪律 149 的正面用法）。")
    P("    N6  A/4 在本族 + 口径 A 下收口：两支都差 >=5.8 倍。")


if __name__ == "__main__":
    main()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, "w", encoding="utf-8").write("\n".join(_buf) + "\n")
