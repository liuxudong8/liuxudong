# GRH 退役可行性侦察：无条件尾部界 E'(t0) vs N0 < 4 阈值
# 问题：去掉 GRH 后，偏和界从 |S(x)| ≤ C1 sqrt(x) log(x)^k（GRH）
#       退化到 |S(x)| ≤ C3 * x^(1 - delta(x))，delta(x) = c / sqrt(log x)
#       （de la Vallee Poussin 型零区域 Re(rho) <= 1 - c/log|t|，无条件）。
# 尾部 Mellin 积分：E'(t0) = (C3/2) * ∫_{t0}^∞ x^{-1-delta0} (logx)^2 dx, delta0 = c/sqrt(log t0)
# 判定：N0' = (M(t0) + E'(t0)) / (Ω·Reg_min) < 4  ⟺ E'(t0) < 4·Ωmin - M(t0)
import math

OMEGA_REG_MIN = 0.759291598
LPP2_ANCHOR = 0.759316500288
THRESH4 = 4.0 * OMEGA_REG_MIN  # 3.037166

# M(t0) 收敛表（G5 实测）；t0 >= 1e7 保守取 0.76121（最松，M 在锚点两侧振荡）
M_CONV = {1e3: 0.80503, 1e4: 0.79574, 1e5: 0.78285, 1e6: 0.75817, 1e7: 0.76121}

def tail_integral(T, delta):
    """∫_T^∞ x^{-1-delta} (logx)^2 dx（精确公式：不完全 Gamma 型）"""
    L = math.log(T)
    return L*L * T**(-delta)/delta + 2*L * T**(-delta)/(delta*delta) + 2 * T**(-delta)/(delta**3)

def Eprime(T, c, C3):
    delta = c / math.sqrt(math.log(T))
    return (C3/2.0) * tail_integral(T, delta)

def N0prime(T, c, C3):
    M = M_CONV.get(T, 0.76121)  # t0 >= 1e7 用保守值
    return (M + Eprime(T, c, C3)) / OMEGA_REG_MIN

# GRH 参考：E_grh(t0) = C1 * 2^{k+3}(k+2)!/(2 sqrt(t0))，C1=0.810 (k=2)
def Egrh(T, C1=0.810, k=2):
    return C1 * 2**(k+3) * math.factorial(k+2) / (2*math.sqrt(T))

print("=== GRH 参考（当前链）：E_grh(10^7) = %.4f，N0 = %.3f < 4 ✓ ===" % (Egrh(1e7), (M_CONV[1e7]+Egrh(1e7))/OMEGA_REG_MIN))

print("\n=== 无条件 E'(t0)：扫 c（零区域常数）与 C3（偏和界常数）===")
print("%-8s | %-10s | %-10s | %-12s | %-10s | %s" % ("c", "C3", "t0", "delta0", "E'(t0)", "N0' < 4?"))
results = []
for c in [0.1, 0.2, 0.3, 0.5, 1.0]:
    for C3 in [1.0, 10.0, 100.0]:
        row = []
        for k in range(7, 41, 3):  # t0 = 10^k
            T = 10.0**k
            e = Eprime(T, c, C3)
            n0 = N0prime(T, c, C3)
            row.append((k, e, n0))
            if n0 < 4.0:
                results.append((c, C3, k, e, n0))
                break
        if row and row[-1][2] >= 4.0:
            results.append((c, C3, None, row[-1][1], row[-1][2]))  # 未找到
        best = results[-1] if results and results[-1][:2] == (c, C3) else None
        if best:
            if best[2] is None:
                print("%-8s | %-10s | t0>=10^%d 仍失败 | E'=%.2e | N0'=%.2f" % (c, C3, row[-1][0], best[3], best[4]))
            else:
                print("%-8s | %-10s | t0=10^%-8d | delta0=%.4f | E'=%.4f | N0'=%.4f 最小通过" % (c, C3, best[2], c/math.sqrt(math.log(10.0**best[2])), best[3], best[4]))

print("\n=== 汇总：最小 t0 指数（N0' < 4 所需）===")
for (c, C3, k, e, n0) in results:
    if k is None:
        print("c=%.1f C3=%.0f: 10^%d 内不通过（E'=%.1e 仍 >> 阈值）" % (c, C3, 40, e))
    else:
        print("c=%.1f C3=%.0f: 最小 t0 = 10^%d（E'=%.4f, N0'=%.4f）" % (c, C3, k, e, n0))

# 关键对比：GRH 界 vs 无条件界在 x=1e7 的比值
print("\n=== 关键对比（x = 10^7）===")
print("GRH 偏和界 |S(x)| <= %.3f*sqrt(x)*log(x)^2 ≈ %.3e" % (0.810, 0.810*math.sqrt(1e7)*math.log(1e7)**2))
for c in [0.1, 0.2, 0.3, 0.5]:
    d = c/math.sqrt(math.log(1e7))
    print("无条件 |S(x)| <= C3*x^(1-%.4f)：x=1e7 时 x^%.4f = %.3e（vs GRH %.3e，比值 %.1f）" %
          (d, d, (1e7)**(1-d), 0.810*math.sqrt(1e7)*math.log(1e7)**2, (1e7)**(1-d)/(0.810*math.sqrt(1e7)*math.log(1e7)**2)))
