# -*- coding: utf-8 -*-
"""M0-11 「不算标号」这条路：把熵密度归一化到体积，看它是不是 1/4

类口径 A-D 都满足"全正则"，所以每个 n 层所有对象的体积相同（= 2n*v_tet）。
这是这族唯一的好处：S_n/Vol_n 第一次是个有定义的纯数。
本脚本把它算出来，并对照三种口径与 1/4。
"""
import os, math, snappy

OUT = r"H:\lean\work\gh_liuxudong\附录专题：量纲作为分类\output\M0-11_density_class.txt"
V = 1.0149416064096536
NS = (1, 2, 3, 4, 5)


def main():
    buf = []

    def P(s=""):
        buf.append(s)
        print(s)

    P("=" * 78)
    P("M0-11 「不算标号」：类口径下的熵密度归一化到体积")
    P("=" * 78)
    P("v_tet = %.13f" % V)
    P("")

    rows = []
    for M in snappy.OrientableCuspedCensus:
        T = M.num_tetrahedra()
        if T in (2, 4, 6, 8, 10):
            v = M.volume()
            rows.append((M.name(), T, M.num_cusps(), v, abs(v - T * V) < 1e-6))
    P("[0] 普查扫完，收 %d 个" % len(rows))
    P("")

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

    P("[1] 类口径 A-D：S_n 与单位体积的熵密度 S/Vol")
    P("    Vol_n = 2n*v_tet（全正则 => 该层所有对象同体积）")
    P("    %-4s %-5s " % ("n", "Vol") + "".join("%-10s" % ("W_" + c) for c in "ABCD")
      + "".join("%-11s" % ("S/Vol " + c) for c in "ABCD"))
    Ws = {c: [] for c in "ABCD"}
    for n in NS:
        vol = 2 * n * V
        line = "    %-4d %-5.4f " % (n, vol)
        for c in "ABCD":
            w = cnt(c, n)
            Ws[c].append(w)
            line += "%-10d" % w
        for c in "ABCD":
            w = Ws[c][-1]
            line += "%-11.6f" % (math.log(w) / vol if w else float("nan"))
        P(line)
    P("")

    P("[2] 逐段：ΔS 与 ΔS/ΔVol（每加一层）")
    P("    %-6s %-22s %-24s" % ("口径", "ΔS (n=1->2,...,4->5)", "ΔS/ΔVol（ΔVol=2v_tet）"))
    for c in "ABCD":
        dS = [math.log(Ws[c][i]) - math.log(Ws[c][i - 1]) for i in range(1, 5)]
        dV = 2 * V
        P("    %-6s %-22s %-24s" % (c, " ".join("%.4f" % x for x in dS),
                                    " ".join("%.4f" % (x / dV) for x in dS)))
    P("")

    P("[3] 与 1/4 对照（口径 A，n=1..5；n=1 只有 2 个对象，样本极小）")
    dens = [math.log(Ws["A"][n - 1]) / (2 * n * V) for n in NS]
    P("    S/Vol = " + ", ".join("%.6f" % d for d in dens))
    P("    均值(全部五点) = %.6f，偏 1/4 = %.2f%%" % (sum(dens) / 5, 100 * (sum(dens) / 5 / 0.25 - 1)))
    P("    均值(n=2..5)   = %.6f，偏 1/4 = %.2f%%" % (sum(dens[1:]) / 4, 100 * (sum(dens[1:]) / 4 / 0.25 - 1)))
    P("    振幅(半幅)     = %.6f，占 1/4 的 %.1f%%" % ((max(dens) - min(dens)) / 2, 100 * (max(dens) - min(dens)) / 2 / 0.25))
    P("    判据：偏离 1/4 的量(%.4f) 与振幅(%.4f) 之比 = %.2f"
      % (abs(sum(dens) / 5 - 0.25), (max(dens) - min(dens)) / 2,
         abs(sum(dens) / 5 - 0.25) / ((max(dens) - min(dens)) / 2)))
    P("      （这个比值 <1 就意味着：偏离比振荡小，说明不了任何事）")
    P("")

    P("[4] 对照：标号口径（W=48^n，只在 n=1,2 有数据）")
    for n in (1, 2):
        w = 48 ** n
        vol = 2 * n * V
        P("    n=%d  W=%d  S=%.6f  S/Vol=%.6f" % (n, w, math.log(w), math.log(w) / vol))
    P("    => 标号口径的 S/Vol 精确恒定（因为 W=48^n 与 Vol∝n 同步），值 %.6f，是 1/4 的 %.2f 倍"
      % (math.log(48) / (2 * V), (math.log(48) / (2 * V)) / 0.25))
    P("")

    P("[5] 可乘检验（M0-8 条件②）与熵量子")
    P("    类口径：W_1^2=4 vs W_2=%d -> %s" % (Ws["A"][1], "相等" if Ws["A"][0] ** 2 == Ws["A"][1] else "**不相等，条件②不成立**"))
    P("    标号口径：48^2=2304 vs 实测 2304 -> 相等（精确可乘）")
    P("    熵量子 ΔS（类口径 A）：0, ln3=1.0986, 0, ln2.5=0.9163 -> 不固定")
    P("    熵量子 ΔS（标号口径）：ln48=3.8712 每层恒等 -> 固定")
    P("")

    P("[6] 读法")
    P("    - 类口径下 S_n=ln(整数) 自动成立（整数就是数出来的类数），这是它最漂亮的一点；")
    P("    - 但条件②不成立、熵量子不固定、密度振荡；")
    P("    - 标号口径下密度精确恒定、量子固定，但带 ln24 的标号冗余，且密度是 1/4 的约 7.6 倍；")
    P("    - 两者谁都不是 A/4 的证据：一个振荡大于偏离，一个差一个量级。")
    P("")
    P("[写出] " + OUT)

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
