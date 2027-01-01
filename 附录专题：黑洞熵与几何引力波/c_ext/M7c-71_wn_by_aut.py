# -*- coding: utf-8 -*-
"""
M7c-71　(a) W_n 按 |Aut| 重分箱；(b) 给定 (|Aut|, 体积格) 的完整比例表

两件：
  A. 补 ntet=2..7 的 |Aut| 分布（M7c-70 的 JSON 只存了 8/9/10），与 JSON 合并，
     得到「每档 ntet 的成员数按 |Aut| 的构成」——即把 W_n 按 |Aut| 重分箱，
     看每档的构成是否有干净序列。
  B. 把 ntet=10 的 (|Aut|, 体积格) -> 四型占比 全表列出，并给每格的标准误
     （sqrt(p(1-p)/n)），把「±5 点」落到每格的实际精度上。

为什么 A 要单独扫：M7c-70 的 BINS=(8,9,10)，2..7 的 aut 没记。这 4815 个成员
（2+9+56+234+962+3552）不多，但必须遍历全部 212641 个 index 才能找到它们
（纪律 210：census 名字字母序 != ntet 序，不能按名字切段）。

运行：python M7c-71_wn_by_aut.py       # 约 10 分钟
"""

import json
import math
import os
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
J70 = os.path.join(OUT, "M7c-70_law_vs_geom.json")
J70C = os.path.join(OUT, "M7c-70c_aut_vol.json")
CACHE = os.path.join(OUT, "M7c-71_small_ntet_aut.json")
VSTEP = 0.05
BASE = ("-", "2", "3", "5")


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def scan_small():
    """单遍遍历，只对 ntet<=7 且单尖点的成员算 |Aut|。"""
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    by_n = {}
    t0 = time.time()
    for i in range(N):
        M = C[i]
        n = M.num_tetrahedra()
        if n > 7:
            continue
        if n < 2:
            continue
        if M.num_cusps() != 1:
            continue
        H = M.homology()
        ed = H.elementary_divisors()
        tor = tuple(sorted(d for d in ed if d != 0))
        ty = ",".join(str(x) for x in tor) if tor else "-"
        au = M.symmetry_group().order()
        by_n.setdefault(str(n), {}).setdefault(str(au), Counter())[ty] += 1
        if i % 40000 == 0:
            print("  ... i=%6d  %.0fs" % (i, time.time() - t0), flush=True)
    dt = time.time() - t0
    data = {"by_aut": {n: {a: dict(c) for a, c in d.items()} for n, d in by_n.items()},
            "scan_seconds": round(dt, 1)}
    with open(CACHE, "w", encoding="utf-8") as f:
        json.dump(data, f)
    return data


def se(p, n):
    """二项标准误（百分点）"""
    if n <= 0:
        return 0.0
    p = p / 100.0
    return 100.0 * math.sqrt(max(p * (1 - p), 0) / n)


def main():
    # ---------- A ----------
    if os.path.exists(CACHE):
        with open(CACHE, encoding="utf-8") as f:
            small = json.load(f)
        print("(读缓存 %s)" % os.path.basename(CACHE))
    else:
        small = scan_small()

    with open(J70, encoding="utf-8") as f:
        d70 = json.load(f)

    # 合并：ntet -> aut -> Counter
    merged = {}
    for n in ("8", "9", "10"):
        for a, c in d70["by_aut"][n].items():
            merged.setdefault(n, {})[a] = Counter(c)
    for n, d in small["by_aut"].items():
        for a, c in d.items():
            merged.setdefault(n, {})[a] = Counter(c)

    sep("A. W_n 按 |Aut| 重分箱（每档 ntet 的成员数按 |Aut| 构成）")
    print("  ntet  单尖点     aut=1      aut=2      aut=4      aut=8      其他")
    for n in sorted(merged, key=int):
        tot = sum(sum(c.values()) for c in merged[n].values())
        row = {}
        for a in ("1", "2", "4", "8"):
            row[a] = sum(merged[n].get(a, Counter()).values())
        other = tot - sum(row.values())
        print("  %4s  %7d  %6d(%4.1f%%) %6d(%5.1f%%) %6d(%4.1f%%) %5d(%4.1f%%) %7d"
              % (n, tot, row["1"], 100.0*row["1"]/tot,
                 row["2"], 100.0*row["2"]/tot,
                 row["4"], 100.0*row["4"]/tot,
                 row["8"], 100.0*row["8"]/tot, other))

    print("")
    print("  只看 W_n（ntet=2n）那一列：")
    print("  n   ntet   成员数     aut=2 占%    aut>=4 占%")
    for ntet, nn in ((2, 1), (4, 2), (6, 3), (8, 4), (10, 5)):
        tot = sum(sum(c.values()) for c in merged[str(ntet)].values())
        a2 = sum(merged[str(ntet)].get("2", Counter()).values())
        big = tot - a2 - sum(merged[str(ntet)].get("1", Counter()).values())
        print("  %2d  %4d  %8d  %11.2f  %10.2f"
              % (nn, ntet, tot, 100.0*a2/tot, 100.0*big/tot))

    # ---------- B ----------
    with open(J70C, encoding="utf-8") as f:
        d70c = json.load(f)
    cross = {int(a): {int(v): Counter(c) for v, c in vv.items()}
             for a, vv in d70c["cross"].items()}

    sep("B. ntet=10：给定 (|Aut|, 体积格) 的四型占比（每格标准误）")
    for au in (1, 2, 4):
        if au not in cross:
            continue
        print("")
        print("  === |Aut| = %d ===" % au)
        print("  体积格        n     平凡      ±    Z/2      ±    Z/3      ±    Z/5      ±    其余")
        for vb in sorted(cross[au]):
            c = cross[au][vb]
            tot = sum(c.values())
            if tot < 100:
                continue
            vals = []
            for t in BASE:
                p = 100.0 * c[t] / tot
                vals.append((p, se(p, tot)))
            r = 100.0 * (tot - sum(c[t] for t in BASE)) / tot
            print("  %.2f-%.2f  %6d  %6.2f  %4.2f  %6.2f  %4.2f  %6.2f  %4.2f  %6.2f  %4.2f  %6.2f"
                  % (vb*VSTEP, (vb+1)*VSTEP, tot,
                     vals[0][0], vals[0][1], vals[1][0], vals[1][1],
                     vals[2][0], vals[2][1], vals[3][0], vals[3][1], r))

    # ---------- C ----------
    sep("C. 「可预测到多少点」：把误差拆成两项")
    # 项一：同格内的统计噪声（上面算的 se）
    # 项二：跨 ntet 的层内漂移（M7c-70 实测 aut=2 极差 2.68、aut=4 极差 0.90）
    ses = []
    for au in (1, 2, 4):
        for vb in cross.get(au, {}):
            c = cross[au][vb]
            tot = sum(c.values())
            if tot < 200:
                continue
            for t in BASE:
                p = 100.0 * c[t] / tot
                ses.append(se(p, tot))
    if ses:
        ses.sort()
        print("  同格统计噪声（n>=200 的格，%d 个占比）：" % len(ses))
        print("    中位 %.2f 点，90%% 分位 %.2f 点，最大 %.2f 点"
              % (ses[len(ses)//2], ses[int(0.9*len(ses))], ses[-1]))
        print("  跨 ntet 的层内漂移（M7c-70 实测）：aut=2 极差 2.68 点，aut=4 极差 0.90 点")
        print("  两项合起来（方和根）：约 %.1f 点" %
              math.sqrt(ses[int(0.9*len(ses))]**2 + 2.68**2))
        print("")
        print("  => 「±5 点」这个说法对 n>=200 的格成立；对小格（n<200）不成立，")
        print("     那些格的标准误本身就到 5-10 点，不可当预测用。")


if __name__ == "__main__":
    main()
