# -*- coding: utf-8 -*-
"""
M6d-43: 线性谱 + gamma=1 下的熵系数
纯标准库。DP 求 N(J) = 长度任意、总自旋 sum j = J、含单态约束的有序态数。
"""
import math

# ---------------------------------------------------------------- §1
print("=" * 76)
print("§1  两种谱只差一个 sqrt(3)（j=1/2 穿刺的面积）")
print("=" * 76)
print("  线性: A(1/2) = 4 pi gamma l_P^2      -> S = A ln2/(4 pi gamma l_P^2)")
print("  根号: A(1/2) = 4 sqrt3 pi gamma l_P^2 -> S = A ln2/(4 sqrt3 pi gamma l_P^2)")
print("  要求 S = A/(4 l_P^2):  gamma_0 = ln2/pi = %.12f  (线性)"
      % (math.log(2) / math.pi))
print("                        gamma_0 = ln2/(pi sqrt3) = %.12f  (根号)"
      % (math.log(2) / (math.pi * math.sqrt(3))))
print("  比值 = sqrt3 = %.12f" % math.sqrt(3))
print()

# ---------------------------------------------------------------- §2 DP
# 状态 (K, s)：K = 2*(sum j) 为整数，s = 2*(融合自旋) 为整数
# 转移：加一个双倍自旋 c(=1,2,3,...)，K += c，s -> s' in [|s-c|, s+c] step 2
JMAX = 40
KMAX = 2 * JMAX
dp = [[0] * (KMAX + 1) for _ in range(KMAX + 1)]   # dp[K][s]
dp[0][0] = 1
N = [0] * (JMAX + 1)
for K in range(0, KMAX + 1):
    if any(dp[K]):
        N[K // 2] += dp[K][0] if K % 2 == 0 else 0
        for s in range(0, K + 1):
            w = dp[K][s]
            if not w:
                continue
            for c in range(1, KMAX - K + 1):
                lo, hi = abs(s - c), s + c
                for sp in range(lo, hi + 1, 2):
                    dp[K + c][sp] += w
print("=" * 76)
print("§2  有序态数的指数率 lambda(J) = ln N(J)/J")
print("=" * 76)
print("   J        N(J)              ln N/J     lam/(2pi)   达到 1/4 需 lam=2pi")
for J in range(2, JMAX + 1, 2):
    lam = math.log(N[J]) / J
    print("  %2d  %-19d  %.6f   %.6f" % (J, N[J], lam, lam / (2 * math.pi)))
lam_inf = math.log(N[JMAX]) / JMAX
print()
print("  最后一点 lambda = %.6f  (ln4 = %.6f 是'不计标号、j=1/2 主导'的粗估)" % (lam_inf, math.log(4)))
print("  S = lambda * J = (lambda/2pi) * A/(4 l_P^2)，gamma=1 时系数 = %.6f"
      % (lam_inf / (2 * math.pi)))
print("  要 S = A/(4 l_P^2) 需 lambda = 2pi = %.6f —— 差 %.3f 倍" % (2 * math.pi, 2 * math.pi / lam_inf))
print()

# ---------------------------------------------------------------- §3
print("=" * 76)
print("§3  判决：分辨不出")
print("=" * 76)
c_ord = lam_inf / (2 * math.pi)
c_crude = math.log(4) / (2 * math.pi)
print("  gamma=1 下框架给出的熵系数是一个**纯数**：")
print("    S = (lambda/2pi) * A/(4 l_P^2)，lambda = ln N(J)/J")
print("    有序计数(lambda=%.6f) -> 系数 %.6f" % (lam_inf, c_ord))
print("    粗计数  (lambda=%.6f) -> 系数 %.6f" % (math.log(4), c_crude))
print("    目标 1/4 = 0.25 落在 [%.4f, %.4f] 之内（%.4f < 0.25 < %.4f）"
      % (c_crude, c_ord, c_crude, c_ord))
print()
print("  => 计数约定带来的散布(%.4f~%.4f)比它与目标之差还大，熵层**无法判决**。" % (c_crude, c_ord))
print("     既不能说'给不出 1/4'，也不能说'给出来了'——这笔账记作[未决]，不计分。")
print()
print("  但要记下一条结构性结论（这才是本轮真正的产出）：")
print("    框架的熵系数必然是**纯数** lambda/(2pi)，与 G 无关；而 S = A/(4G) 里")
print("    1/G 是显式的。故'1/4'这一步必然要外部输入 G —— 这是 E-08（丙）")
print("    '相位里 G 精确抵消' 在熵层的同一次现形，不是新的失败。")
print()

# ---------------------------------------------------------------- §4
print("=" * 76)
print("§4  [警]")
print("=" * 76)
print("  (a) 粗计数 0.2206 与常用值 0.2375 只差 7.6%，有序计数 0.362 与 1/3 差 8.7%。")
print("      两个都'接近'某个熟悉的数，但都不是；记录以防被误采。")
print("  (b) 本 DP 计**标号序列**（穿刺可区分、编号任意）。标准 DL/Meissner 计数不计")
print("      标号、只留 j=1/2 主导，给 lambda=ln4。二者之差是模型选择，不是数值误差；")
print("      正因为差得比目标间距还大，才判'分辨不出'。")
print("  (c) lambda(J) 在 J<=40 上单调升、增量单调减（0.048 -> 0.002），外推 lambda_inf")
print("      约 2.3；要凑到 2pi=6.283 需翻 2.76 倍，与增量趋势矛盾。")

