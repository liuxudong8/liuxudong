# -*- coding: utf-8 -*-
"""
M7c-70　H1 的 torsion 分布律与几何量的关系

M7c-69 得到一条口径不变的分布律：大 ntet 的单尖点双曲流形，H1 torsion 约为
平凡 60.7%、Z/2 14.3%、Z/3 6.3%、Z/5 2.4%，四型合计 83.7%。

本关判：这条律能否被几何量解释。
  能  -> 它是几何推论，本身不独立；
  不能 -> 它是独立的组合-拓扑事实，可单独作为一栏结论。

判据设计上的两个约束（都是框架原则的直接要求）：

(1) 不用连续量分档。体积是连续量，分几档、边界在哪都是人为参数。
    故改用两个天然离散的量：
      - |Aut|（对称群阶，整数，无参数）
      - 每体体积 V/ntet，以 v_tet 为单位（M7c-65 已用的离散标度）
(2) 在固定 ntet 内比较。ntet 越大成员越多、型分布越"散"，若把各 ntet 混在
    一起，ntet 的影响会与几何量的影响混在一起，无法分离。
    主分析取 ntet=10（144016 个，单档样本足），再用 ntet=8/9 做自检。

判据（离散）：
  若各 |Aut| 档、各 V/ntet 档的四型占比与总体一致（极差小），则几何量解释不了，
  该律是独立拓扑事实；若随档单调变，则能解释。

运行：python M7c-70_law_vs_geometry.py      # 全扫约 2100 s
"""

import json
import os
import sys
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-70_law_vs_geom.json")

V_TET = 1.0149416064096536
BINS = (8, 9, 10)
MAIN_N = 10


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def typekey(H):
    ed = H.elementary_divisors()
    tor = tuple(sorted(d for d in ed if d != 0))
    return ",".join(str(x) for x in tor) if tor else "-"


def scan():
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    # data[n][aut][type] = count ; data[n][vbin][type] = count
    by_aut = {n: defaultdict(Counter) for n in BINS}
    by_vb = {n: defaultdict(Counter) for n in BINS}
    aut_hist = {n: Counter() for n in BINS}
    vol_by_type = {n: defaultdict(list) for n in BINS}
    t0 = time.time()
    for i in range(N):
        M = C[i]
        n = M.num_tetrahedra()
        if n not in BINS:
            continue
        if M.num_cusps() != 1:
            continue
        H = M.homology()
        ty = typekey(H)
        au = M.symmetry_group().order()
        vol = float(M.volume())
        by_aut[n][au][ty] += 1
        aut_hist[n][au] += 1
        # 每体体积以 v_tet 为单位，0.05 一格（离散格，非人为边界）
        vb = int(round(vol / n / V_TET / 0.05))
        by_vb[n][vb][ty] += 1
        vol_by_type[n][ty].append(round(vol, 6))
        if i % 20000 == 0:
            print("  ... i=%6d  %.0fs" % (i, time.time() - t0), flush=True)
    dt = time.time() - t0
    data = {
        "by_aut": {str(n): {str(a): dict(c) for a, c in by_aut[n].items()} for n in BINS},
        "by_vb": {str(n): {str(v): dict(c) for v, c in by_vb[n].items()} for n in BINS},
        "aut_hist": {str(n): {str(a): c for a, c in aut_hist[n].items()} for n in BINS},
        "vol_by_type": {str(n): {t: v for t, v in vol_by_type[n].items()} for n in BINS},
        "scan_seconds": round(dt, 1),
        "scanned_at": time.strftime("%Y-%m-%d %H:%M:%S"),
    }
    os.makedirs(OUT, exist_ok=True)
    with open(CACHE, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)
    return data


def load(force=False):
    if not force and os.path.exists(CACHE):
        with open(CACHE, encoding="utf-8") as f:
            return json.load(f)
    return scan()


def pct(cnt, tot):
    return 100.0 * cnt / tot if tot else 0.0


def main():
    force = "--scan" in sys.argv
    print("M7c-70　H1 的分布律与几何量的关系")
    d = load(force)
    n = MAIN_N
    by_aut = {int(a): Counter(c) for a, c in d["by_aut"][str(n)].items()}
    by_vb = {int(v): Counter(c) for v, c in d["by_vb"][str(n)].items()}
    aut_hist = {int(a): c for a, c in d["aut_hist"][str(n)].items()}
    vbt = d["vol_by_type"][str(n)]

    TOT = sum(aut_hist.values())
    sep("0. 总体（ntet=%d，单尖点 %d 个，扫描 %.1f s）" % (n, TOT, d["scan_seconds"]))
    allc = Counter()
    for a, c in by_aut.items():
        allc.update(c)
    print("  四型基线：")
    for t in ("-", "2", "3", "5"):
        print("    %-4s %8d  %6.2f%%" % (t, allc[t], pct(allc[t], TOT)))
    rest = TOT - sum(allc[t] for t in ("-", "2", "3", "5"))
    print("    %-4s %8d  %6.2f%%   (长尾)" % ("其余", rest, pct(rest, TOT)))
    print("  型数 = %d" % len(allc))

    sep("A. 按 |Aut| 分档（整数，无参数）")
    print("  |Aut|    成员数   占%     平凡     Z/2     Z/3     Z/5    其余")
    order = sorted(aut_hist, key=lambda a: -aut_hist[a])
    for a in order[:14]:
        c = Counter()
        for t, k in by_aut[a].items():
            c[t] += k
        tot = aut_hist[a]
        r = tot - sum(c[t] for t in ("-", "2", "3", "5"))
        print("  %5d  %8d  %5.1f  %7.2f  %6.2f  %6.2f  %6.2f  %6.2f"
              % (a, tot, pct(tot, TOT), pct(c["-"], tot), pct(c["2"], tot),
                 pct(c["3"], tot), pct(c["5"], tot), pct(r, tot)))
    print("")
    print("  （只列成员最多的 14 档；下面算各主要档相对基线的偏离）")
    base = {t: pct(allc[t], TOT) for t in ("-", "2", "3", "5")}
    devs = []
    for a in order:
        if aut_hist[a] < 500:
            continue
        c = Counter()
        for t, k in by_aut[a].items():
            c[t] += k
        tot = aut_hist[a]
        dev = max(abs(pct(c[t], tot) - base[t]) for t in ("-", "2", "3", "5"))
        devs.append((a, aut_hist[a], dev))
    print("")
    print("  主要档（成员>=500）的最大单型偏离：")
    for a, cnt, dev in devs:
        print("    |Aut|=%3d  n=%7d   max|Δ| = %5.2f 点" % (a, cnt, dev))
    if devs:
        print("")
        print("  最大偏离 %.2f 点（|Aut|=%d）" % (max(x[2] for x in devs),
                                                max(devs, key=lambda x: x[2])[0]))

    sep("B. 按每体体积 V/(ntet·v_tet) 分档（0.05 格）")
    print("  格区间       成员数   平凡     Z/2     Z/3     Z/5    其余")
    vb_order = sorted(by_vb, key=lambda v: v)
    for v in vb_order:
        tot = sum(by_vb[v].values())
        if tot < 300:
            continue
        c = by_vb[v]
        r = tot - sum(c[t] for t in ("-", "2", "3", "5"))
        print("  %.2f-%.2f  %8d  %6.2f  %6.2f  %6.2f  %6.2f  %6.2f"
              % (v * 0.05, (v + 1) * 0.05, tot, pct(c["-"], tot), pct(c["2"], tot),
                 pct(c["3"], tot), pct(c["5"], tot), pct(r, tot)))

    sep("C. 各型的体积分布（H_1 型是否挑体积）")
    print("  型       成员数      vol 5%%    25%%     50%%     75%%     95%%")
    for t in ("-", "2", "3", "5"):
        arr = sorted(vbt.get(t, []))
        if not arr:
            continue
        m = len(arr)
        q = lambda p: arr[min(m - 1, int(p * m))]
        print("  %-4s %8d  %9.4f %8.4f %8.4f %8.4f %8.4f"
              % (t, m, q(0.05), q(0.25), q(0.50), q(0.75), q(0.95)))

    sep("D. 自检：ntet=8 与 9 上重做 A 段")
    for nn in (8, 9):
        ba = {int(a): Counter(c) for a, c in d["by_aut"][str(nn)].items()}
        ah = {int(a): c for a, c in d["aut_hist"][str(nn)].items()}
        tot_n = sum(ah.values())
        allc_n = Counter()
        for a, c in ba.items():
            allc_n.update(c)
        base_n = {t: pct(allc_n[t], tot_n) for t in ("-", "2", "3", "5")}
        devs_n = []
        for a in ah:
            if ah[a] < 300:
                continue
            c = Counter()
            for t, k in ba[a].items():
                c[t] += k
            tt = sum(c.values())
            dev = max(abs(pct(c[t], tt) - base_n[t]) for t in ("-", "2", "3", "5"))
            devs_n.append((a, ah[a], dev))
        if devs_n:
            print("  ntet=%2d  基线 平凡 %.2f / Z2 %.2f / Z3 %.2f / Z5 %.2f   最大偏离 %.2f 点"
                  % (nn, base_n["-"], base_n["2"], base_n["3"], base_n["5"],
                     max(x[2] for x in devs_n)))

    sep("E. 判词")
    md = max(x[2] for x in devs)
    print("  [E1] |Aut| 分档：主要档最大单型偏离 %.2f 点。" % md)
    print("       %s" % ("< 5 点 => 型与 |Aut| 无关，|Aut| 解释不了这条律"
                         if md < 5 else ">= 5 点 => 型随 |Aut| 变，|Aut| 参与解释"))
    print("")
    print("  [E2] 每体体积分档：见 B 段逐格。看四型占比随格是否单调变。")
    print("")
    print("  [E3] 体积分位数：若四型的 5%%/50%%/95%% 分位几乎重合，则型不挑体积。")


if __name__ == "__main__":
    main()
