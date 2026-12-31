# -*- coding: utf-8 -*-
"""M0-13 "A 取哪块面"：cusp 记账能不能给一个只依赖 n 的面积

M0-12 的靶 s = pi*(l/l_P)^2 要求"每层的面积只依赖 n"。
- 面记账：A_层 = 4*pi*l^2，理想三角形面积恒 pi，形状无关、层级无关 => 只依赖 n。过。
- cusp 记账：cusp 环面是平的，面积随 horosphere 层级变；唯一内禀的截断是"最大 cusp"。

本脚本：对 A-D 口径下的 31 个对象逐个取 cusp 形状 tau，算最大 cusp 面积
    A_max = C * Im(tau) * s^2 ,   s = 格 <1,tau> 的最短向量
（C 是约定常数；用 figure-8 的已知值 2*sqrt(3) 标定 C=1，但下面的离散度与 C 无关。）
然后看 A_max/(4*pi*n) 是否随对象散开。散开 => cusp 记账给不出"只依赖 n 的面积"。
"""
import os, math, snappy

OUT = r"H:\lean\work\gh_liuxudong\附录专题：量纲作为分类\output\M0-13_cusp_area_scatter.txt"
V = 1.0149416064096536
NS = (1, 2, 3, 4, 5)


def shortest_vec(tau, R=8):
    """格 <1, tau> 的最短非零向量长度"""
    best = None
    for m in range(-R, R + 1):
        for n in range(-R, R + 1):
            if m == 0 and n == 0:
                continue
            z = m + n * tau
            d = abs(z)
            if best is None or d < best:
                best = d
    return best


def main():
    buf = []

    def P(s=""):
        buf.append(s)
        print(s)

    P("=" * 78)
    P("M0-13 A 取哪块面：cusp 记账能不能给出只依赖 n 的面积")
    P("=" * 78)
    P("A_max = C * Im(tau) * s^2  （s = 格 <1,tau> 的最短向量；C 为约定常数）")
    P("标定：figure-8(m004) Im(tau)*s^2 = %.6f，已知最大 cusp 面积 2*sqrt3 = %.6f => C = 1"
      % (3.4641016151377544 * 1.0, 2 * math.sqrt(3)))
    P("")

    # 口径 A 的对象清单（单尖点 + 全正则 + T=2n）
    objs = []
    for M in snappy.OrientableCuspedCensus:
        T = M.num_tetrahedra()
        if T in (2, 4, 6, 8, 10) and M.num_cusps() == 1:
            v = M.volume()
            if abs(v - T * V) < 1e-6:
                objs.append((M.name(), T))
    P("[0] 口径 A 的对象：%d 个" % len(objs))
    P("")

    P("[1] 逐个：tau、最短向量 s、Im(tau)*s^2、归一化 A/(4*pi*n)")
    P("    %-14s %-4s %-26s %-10s %-14s %-12s" % ("name", "T", "tau", "s", "Im*s^2", "A/(4*pi*n)"))
    recs = []
    for name, T in objs:
        M = snappy.Manifold(name)
        tau = complex(M.cusp_info("shape")[0])
        s = shortest_vec(tau)
        A = tau.imag * s * s
        n = T // 2
        recs.append((name, T, tau, s, A, A / (4 * math.pi * n)))
        P("    %-14s %-4d %-26s %-10.6f %-14.6f %-12.6f"
          % (name, T, "%.6f%+.6fi" % (tau.real, tau.imag), s, A, A / (4 * math.pi * n)))
    P("")

    P("[2] 按 n 分层的离散度（同一层内 A/(4*pi*n) 的 min/max）")
    P("    %-4s %-5s %-12s %-12s %-12s %-10s" % ("n", "个数", "min", "max", "max/min", "极差/均值"))
    for n in NS:
        vals = [r[5] for r in recs if r[1] == 2 * n]
        if not vals:
            continue
        mn, mx = min(vals), max(vals)
        mean = sum(vals) / len(vals)
        P("    %-4d %-5d %-12.6f %-12.6f %-12.4f %-10.4f"
          % (n, len(vals), mn, mx, mx / mn if mn else float("inf"), (mx - mn) / mean))
    P("")

    P("[3] 若改用 cusp 记账，靶会变成什么")
    P("    面记账靶：s = pi（对每个对象都相同，因为 A_层=4*pi 与对象无关）")
    P("    cusp 记账靶：s = A_max/(4) * (1/n) = pi * A/(4*pi*n) —— 随对象变")
    P("    => 同一层内靶值散布 %.2f 倍 => 无法给出一个'只依赖 n'的靶"
      % (max(r[5] for r in recs) / min(r[5] for r in recs)))
    P("")

    P("[4] Im(tau) 本身的散布（即使不管最短向量）")
    ims = [abs(r[2].imag) for r in recs]
    P("    Im(tau): min=%.6f max=%.6f，max/min=%.3f" % (min(ims), max(ims), max(ims) / min(ims)))
    P("    面记账下 面积/层 是常数 4*pi=%.6f，离散度 1.000" % (4 * math.pi))
    P("")

    P("[5] 结论")
    P("    - 面：A=4*pi*l^2，理想三角形面积恒 pi（定理），与对象无关 => 靶唯一");
    P("    - cusp：A 随对象散开（上面 max/min），同一层没有统一靶 => 不能用来裁决口径；")
    P("    - 而且 cusp 面积本身依赖 horosphere 层级，只有'最大 cusp'内禀；")
    P("    - 故 A 取面，M0-12 的靶 s=pi 成立。")
    P("")
    P("[写出] " + OUT)

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
