# -*- coding: utf-8 -*-
"""
M7c-67　对账：双曲计数（本机） vs 全部三角剖分计数（文献）

路甲的第二半，且是先出结论的一半。

分子（本机全扫，M7c-66）：census 中 ntet=n 的成员数
    all[n] = 2, 9, 56, 234, 962, 3552, 12846, 44250, 150730    (n=2..10)

分母（文献）：
    [B13] Burton, "Computational topology and normal surfaces",
          Table: Bounded（带边界三角剖分，n<=9）
          https://people.smp.uq.edu.au/BenjaminBurton/papers/burton13-bounds-alenex.pdf
          B[n] = 3, 17, 156, 2308, 45046, 995920, 25225447, 695134018, 19933661871
    [B11] Burton, "Detecting genus in vertex links",
          Theorem 7: n<=10 的 closed 三角剖分总数为 2,196,546,921
          https://people.smp.uq.edu.au/BenjaminBurton/papers/burton11-genus-issac.pdf
    [P11] arXiv:1110.6080, Theorem 3.1:
          3-流形三角剖分的同构类数按 exp(Theta(n log n)) 增长，即**超指数**。

本脚本算三件事：
  (1) 占比 all[n]/B[n] 与它的衰减；
  (2) 两条 ln/n 曲线：ln all[n]/n（收敛）与 ln B[n]/n（发散）；
  (3) mu（双曲侧）与 B 的比值（组合侧）并排，判 mu 是不是组合常数。

运行：python M7c-67_ratio.py
"""

import math

# 本机全扫（M7c-66）
ALL = {2: 2, 3: 9, 4: 56, 5: 234, 6: 962, 7: 3552, 8: 12846, 9: 44250, 10: 150730}
# 文献 [B13] Table，Bounded 列（n<=9）
BOUNDED = {1: 3, 2: 17, 3: 156, 4: 2308, 5: 45046, 6: 995920,
           7: 25225447, 8: 695134018, 9: 19933661871}
CLOSED_TOTAL_LE10 = 2196546921  # [B11] Theorem 7


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def main():
    print("M7c-67　对账：双曲计数 vs 全部三角剖分计数")

    sep("A. 占比 all[n]/B[n]（Bounded，文献 [B13]）及其衰减")
    print("   n   all[n]      B[n]              all/B        每年倍数")
    prev = None
    ratios = {}
    for n in sorted(ALL):
        if n not in BOUNDED:
            print("  %2d  %7d   %-16s  %12s" % (n, ALL[n], "(文献未给)", "-"))
            continue
        r = ALL[n] / BOUNDED[n]
        ratios[n] = r
        if prev is None:
            print("  %2d  %7d   %-16d  %12.4e" % (n, ALL[n], BOUNDED[n], r))
        else:
            print("  %2d  %7d   %-16d  %12.4e     %8.3f"
                  % (n, ALL[n], BOUNDED[n], r, r / prev))
        prev = r
    print("")
    ks = sorted(ratios)
    print("  占比从 n=2 的 %.3e 掉到 n=%d 的 %.3e，共掉 %.1f 个数量级。"
          % (ratios[ks[0]], ks[-1], ratios[ks[-1]],
             math.log10(ratios[ks[0]] / ratios[ks[-1]])))

    sep("B. 两条 ln/n 曲线（**每体**口径）：双曲侧收敛，组合侧发散")
    print("   n   ln all[n]/n     ln B[n]/n     差（= ln 占比 / n）")
    for n in sorted(ALL):
        a = math.log(ALL[n]) / n
        if n in BOUNDED:
            b = math.log(BOUNDED[n]) / n
            print("  %2d  %12.4f  %12.4f  %14.4f" % (n, a, b, a - b))
        else:
            print("  %2d  %12.4f  %12s  %14s" % (n, a, "-", "-"))
    print("")
    print("  【口径】本节用 ntet 归一，得的是**每体**对数，即 ln mu 的平滑版。")
    print("          项目里的 s_n = ln W_n / n 是**每层**（n = ntet/2），恰为本节数值的 2 倍：")
    print("          s_5 = ln all[10]/5 = %.4f = 2 x %.4f。"
          % (math.log(ALL[10]) / 5, math.log(ALL[10]) / 10))
    print("  双曲侧：%.4f -> %.4f（在上升并收敛，指向 ~1.22）"
          % (math.log(ALL[2]) / 2, math.log(ALL[10]) / 10))
    print("  组合侧：%.4f -> %.4f（在上升且无界，与 exp(Theta(n log n)) 相容）"
          % (math.log(BOUNDED[1]) / 1, math.log(BOUNDED[9]) / 9))

    sep("C. mu 是不是组合常数")
    print("  ntet   mu=all[n]/all[n-1]   B[n]/B[n-1]   两者之比")
    for n in sorted(ALL):
        if (n - 1) in ALL and n in BOUNDED and (n - 1) in BOUNDED:
            mu = ALL[n] / ALL[n - 1]
            mb = BOUNDED[n] / BOUNDED[n - 1]
            print("  %4d  %19.4f  %12.4f  %10.4f" % (n, mu, mb, mu / mb))
    print("")
    print("  组合侧比值单调升（%.2f -> %.2f），无收敛迹象；"
          % (BOUNDED[2] / BOUNDED[1], BOUNDED[9] / BOUNDED[8]))
    print("  双曲侧比值自 ntet=4 起单调降（%.2f -> %.2f）。"
          % (ALL[4] / ALL[3], ALL[10] / ALL[9]))

    sep("D. 判词")
    print("  [D1] 组合侧不是指数增长，是**超指数**（[P11] Thm 3.1：exp(Theta(n log n))）。")
    print("       实测每体对数从 %.2f 升到 %.2f，仍在升。"
          % (math.log(BOUNDED[1]), math.log(BOUNDED[9]) / 9))
    print("  [D2] 双曲侧每体对数从 %.3f 升到 %.3f 后趋平（收敛）。"
          % (math.log(ALL[2]) / 2, math.log(ALL[10]) / 10))
    print("  [D3] 两者不是一个增长型。所以 mu=3.41（指数）不可能等于组合增长率（超指数）。")
    print("       => mu **不是**组合常数。")
    print("  [D4] mu 的下降由「双曲可行性率」承担：占比从 %.2e 掉到 %.2e。"
          % (ratios[ks[0]], ratios[ks[-1]]))
    print("       这个率是**几何筛选**，不是组合计数。")
    print("  [D5] 因此 s_n = ln all[2n]/n（每层）的收敛不是结构常数，")
    print("       而是「超指数组合爆炸」与「指数级几何筛选」两个因子的商在局部被压平。")
    print("       离开「双曲」这个筛选，同一族计数就发散。")


if __name__ == "__main__":
    main()
