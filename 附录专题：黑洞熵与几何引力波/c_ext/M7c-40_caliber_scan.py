# -*- coding: utf-8 -*-
"""M7c-40 口径扫描：把 W_n 的定义逐条放宽，看 s 变不变

A 单尖点 + 全正则(T=2n 且 vol=2n*v_tet)      <- M7c-39 的权威口径
B 任意尖点数 + 全正则                        <- 放开"单尖点"
C 单尖点 + vol=2n*v_tet（体数不限）          <- 放开"体数"，钉住"体积"
D 任意尖点数 + vol=2n*v_tet（体数不限）
E 单尖点 + 体数=2n（形状任意）               <- 放开"全正则"
F 任意尖点数 + 体数=2n（形状任意）
"""
import os, math, snappy

OUT = r"H:\lean\work\bh_entropy_benchmark\output\M7c-40_caliber_scan.txt"
V = 1.0149416064096536
NS = (1, 2, 3, 4, 5)


def main():
    buf = []

    def P(s=""):
        buf.append(s)
        print(s)

    P("=" * 78)
    P("M7c-40 口径扫描：把 W_n 的定义逐条放宽，看 s 变不变")
    P("=" * 78)
    P("v_tet = %.13f" % V)
    P("体数 T = 2n；体积基准 2n*v_tet：")
    for n in NS:
        P("    n=%d  T=%2d  2n*v_tet = %.7f" % (n, 2 * n, 2 * n * V))
    P("")
    P("[0] 单遍扫普查，只收 体数 in {2,4,6,8,10}")
    rows = []
    k = 0
    for M in snappy.OrientableCuspedCensus:
        k += 1
        T = M.num_tetrahedra()
        if T in (2, 4, 6, 8, 10):
            v = M.volume()
            rows.append((M.name(), T, M.num_cusps(), v, abs(v - T * V) < 1e-6))
    P("    扫过 %d 个，收 %d 个" % (k, len(rows)))
    P("")

    def test(cal, t, cu, vv, ar, n):
        T, vt = 2 * n, 2 * n * V
        if cal == "A":
            return cu == 1 and t == T and ar
        if cal == "B":
            return ar and t == T
        if cal == "C":
            return cu == 1 and abs(vv - vt) < 1e-6
        if cal == "D":
            return abs(vv - vt) < 1e-6
        if cal == "E":
            return cu == 1 and t == T
        if cal == "F":
            return t == T
        raise KeyError(cal)

    name_of = {
        "A": "单尖点 + 全正则 + T=2n",
        "B": "任意尖点数 + 全正则 + T=2n",
        "C": "单尖点 + vol=2n*v_tet（体数不限）",
        "D": "任意尖点数 + vol=2n*v_tet（体数不限）",
        "E": "单尖点 + T=2n（形状任意）",
        "F": "任意尖点数 + T=2n（形状任意）",
    }

    res = {}
    for cal in "ABCDEF":
        per = {}
        for n in NS:
            hits = [r for r in rows if test(cal, r[1], r[2], r[3], r[4], n)]
            per[n] = hits
        res[cal] = per

    # ---------- 主表 ----------
    P("[1] 各口径下的 W_n / lnW_n / s_n")
    P("    %-3s %-4s " % ("n", "T") + "".join("%-14s" % ("口径" + c) for c in "ABCDEF"))
    for n in NS:
        line = "    %-3d %-4d " % (n, 2 * n)
        for c in "ABCDEF":
            w = len(res[c][n])
            line += "%-14s" % ("%d (%.4f)" % (w, math.log(w) / n) if w else "-")
        P(line)
    P("    括号内是 s_n = lnW_n/n")
    P("")

    P("[2] 相邻斜率与五点平均（相邻斜率只在相邻两点都有数时才有意义）")
    P("    %-6s %-28s %-28s %-10s" % ("口径", "W_1..W_5", "相邻斜率 dS", "(S5-S1)/4"))
    for c in "ABCDEF":
        ws = [len(res[c][n]) for n in NS]
        S = [math.log(w) if w else None for w in ws]
        d = []
        for i in range(1, 5):
            if S[i] is None or S[i - 1] is None:
                d.append("-")
            else:
                d.append("%.6f" % (S[i] - S[i - 1]))
        mean = "-" if (S[0] is None or S[4] is None) else "%.6f" % ((S[4] - S[0]) / 4)
        P("    %-6s %-28s %-28s %-10s"
          % (c, ",".join(str(w) for w in ws), " ".join(d), mean))
    P("")

    # ---------- 增量：每个口径比 A 多进来谁 ----------
    P("[3] 相对口径 A 多进来的对象（前 12 个）")
    for c in "BCDEF":
        P("  -- 口径 %s（%s）" % (c, name_of[c]))
        for n in NS:
            a = set(r[0] for r in res["A"][n])
            extra = [r for r in res[c][n] if r[0] not in a]
            if not extra:
                P("     n=%d  +0" % n)
                continue
            P("     n=%d  +%d   %s%s"
              % (n, len(extra),
                 ", ".join("%s(%dt,%dc,%.4f)" % (r[0], r[1], r[2], r[3]) for r in extra[:12]),
                 " ..." if len(extra) > 12 else ""))
        P("")

    # ---------- 尖点分布 ----------
    P("[4] 口径 B/F 里多尖点占比（说明'多尖点'到底带来多少）")
    for c in "BF":
        for n in NS:
            hits = res[c][n]
            multi = [r for r in hits if r[2] > 1]
            if hits:
                P("     口径 %s n=%d: 总 %d，其中多尖点 %d 个（%.1f%%）"
                  % (c, n, len(hits), len(multi), 100.0 * len(multi) / len(hits)))
    P("")

    P("[5] 归一化占比 p_n = W_n(A) / #(单尖点, T=2n)（把普查密度除掉）")
    P("    %-3s %-4s %-10s %-10s %-14s" % ("n", "T", "W_A", "单尖点总数", "p_n"))
    prev = None
    for n in NS:
        a = len(res["A"][n])
        tot = len(res["E"][n])
        if tot:
            p = a / tot
            ratio = "-" if prev is None else "%.4f" % (p / prev)
            P("    %-3d %-4d %-10d %-10d %-14.6g (上一级之比 %s)" % (n, 2 * n, a, tot, p, ratio))
            if p > 0:
                prev = p
    P("")

    P("[6] 读法（不是结论，是射程）")
    P("    - 口径 A->B 只多进多尖点的全正则流形；A->C 多进'体积等于 2n*v_tet 但体数更多'的；")
    P("    - 口径 E/F 才是真正的大放开：形状任意，只钉体数；")
    P("    - 若 s 在 A..D 之间几乎不动、到 E/F 才跳，说明'全正则'这条限制承担了主要约束；")
    P("    - 若 s 从 A 就一路跳，说明 0.5037 这个数是口径的产物，不是系综的性质。")
    P("")
    P("[写出] " + OUT)

    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
