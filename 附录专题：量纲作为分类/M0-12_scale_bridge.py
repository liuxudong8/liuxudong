# -*- coding: utf-8 -*-
"""M0-12 单位桥：把 A/4 变成一个无参数的目标 s = pi*(l/l_P)^2

M0-11 §3 拿 S/Vol 与 1/4 比，量纲不成立（每体积 vs 每面积）。
正确的比较要靠面积，而这一族的面积是精确已知的：
每个面是理想三角形，(双曲)面积恰为 pi —— 与形状无关，是定理不是假设。
一层 = 2 个四面体 = 4 个面 => A_layer = 4*pi*l^2。
于是 S = A/(4 l_P^2) 给出
    s := S/层 = pi * (l/l_P)^2 ,
反解 l/l_P = sqrt(s/pi)。整条式子没有一个自由参数。
"""
import os, math, snappy

OUT = r"H:\lean\work\gh_liuxudong\附录专题：量纲作为分类\output\M0-12_scale_bridge.txt"
V = 1.0149416064096536
PI = math.pi
NS = (1, 2, 3, 4, 5)


def main():
    buf = []

    def P(s=""):
        buf.append(s)
        print(s)

    P("=" * 78)
    P("M0-12 单位桥：s = pi*(l/l_P)^2，反解曲率半径")
    P("=" * 78)
    P("每面 = 理想三角形(双曲)，面积 = pi（精确，与形状无关）")
    P("一层 = 2 四面体 = 4 面 => A_layer = 4*pi*l^2")
    P("S = A/(4 l_P^2) => s = S/层 = pi*(l/l_P)^2  =>  l/l_P = sqrt(s/pi)")
    P("")

    rows = []
    for M in snappy.OrientableCuspedCensus:
        T = M.num_tetrahedra()
        if T in (2, 4, 6, 8, 10):
            v = M.volume()
            rows.append((M.name(), T, M.num_cusps(), v, abs(v - T * V) < 1e-6))

    def cnt(cal, n):
        T, vt = 2 * n, 2 * n * V
        c = 0
        for (nm, t, cu, vv, ar) in rows:
            if cal == "A":
                ok = cu == 1 and t == T and ar
            elif cal == "B":
                ok = ar and t == T
            elif cal == "C":
                ok = cu == 1 and abs(vv - vt) < 1e-6
            elif cal == "D":
                ok = abs(vv - vt) < 1e-6
            if ok:
                c += 1
        return c

    P("[1] 四种类口径 / 标号口径的 s_eff 与反解出的 l/l_P")
    P("    %-14s %-22s %-14s %-14s" % ("口径", "s_eff = lnW_n/n (n=1..5)",
                                       "恒等值/末值", "l/l_P"))
    for cal in "ABCD":
        ss = [math.log(cnt(cal, n)) / n for n in NS]
        P("    %-14s %-22s %-14s %-14s"
          % (cal, " ".join("%.4f" % x for x in ss), "-",
             " ".join("%.4f" % math.sqrt(x / PI) for x in ss)))
    P("    %-14s %-22s %-14s %-14s"
      % ("标号(48)", "%.4f (每层恒等)" % math.log(48), "%.4f" % math.log(48),
         "%.4f" % math.sqrt(math.log(48) / PI)))
    P("")

    P("[2] A/4 给的无参数目标")
    P("    若 l = l_P（无层级）：s = pi = %.4f nats/层" % PI)
    P("    等价地：测量 s 就是测量 (l/l_P)^2 = s/pi")
    P("    对照：类口径 A 末值 s=%.4f => (l/l_P)^2=%.4f => l=%.3f l_P"
      % (math.log(cnt("A", 5)) / 5, (math.log(cnt("A", 5)) / 5) / PI,
         math.sqrt((math.log(cnt("A", 5)) / 5) / PI)))
    P("          标号口径 s=ln48=%.4f => (l/l_P)^2=%.4f => l=%.3f l_P"
      % (math.log(48), math.log(48) / PI, math.sqrt(math.log(48) / PI)))
    P("")

    P("[3] 二择一：l 取多大，A/4 与 lnW 就差多少")
    P("    失配因子 = pi*(l/l_P)^2 / s_counted")
    sA = math.log(cnt("A", 5)) / 5
    sL = math.log(48)
    P("    %-16s %-18s %-18s" % ("l/l_P", "失配(类口径 A)", "失配(标号口径)"))
    for lr, tag in ((1.0, "=1 (普朗克)"), (1.11, "1.11"), (1e10, "1e10 (1 mm 级)"),
                    (1e26, "1e26 (曲率半径下限)"), (1e61, "1e61 (可观测宇宙)")):
        P("    %-16s %-18.4g %-18.4g"
          % ("%.3g %s" % (lr, tag), PI * lr * lr / sA, PI * lr * lr / sL))
    P("")

    P("[4] 与 M0-4 的 10^122 对照")
    P("    10^122 = (l_macro/l_P)^2，l_macro = 1e61 l_P 时恰好 1e122")
    P("    => 熵侧的失配与 Lambda 的 10^122 是同一个量、同一个来源")
    P("       （都是宏观尺度与普朗克尺度之比的平方），不是两个巧合")
    P("")

    P("[5] 读法")
    P("    - 单位桥不是缺的假设，是确定 l 的方程：测量 s 就测量了 l/l_P；")
    P("    - '无层级'(l=l_P) 等价于 s=pi=3.1416 nats/层，这是 A/4 给的无参数靶；")
    P("    - 三种口径给出的 l/l_P 都 <=1.11，即这套几何是普朗克尺度的；")
    P("    - 若强行要宏观 l（1e61 l_P），A/4 比数态多 1e122 倍 —— 这就是 10^122。")
    P("")
    P("[写出] " + OUT)

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
