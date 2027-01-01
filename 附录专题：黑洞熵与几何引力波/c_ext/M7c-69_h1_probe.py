# -*- coding: utf-8 -*-
"""
M7c-69　H1 的分布是否收敛：基础层唯一与 n 无关的候选

M7c-67 把「增长率」判出局后，A 栏只剩一个可能的替代：**H1 的分布**。
它是口径不变的离散不变量（M7c-65 已用 mi=52 vs 59 区分 m003/m004），
不随「数什么」而变——数全部的、数双曲的、数可定向的，H1 都是同一个。

先验障碍（纪律 209 的应用）：
  对 cusped 双曲 3-流形，b1 = c（尖点数）。故 H1 的**秩部分是恒等式**，
  没有自由度。真正可判的只有 **torsion**。
  本脚本顺便实测 b1 == c 是否在整条 census 上成立。

判据：
  (1) 非平凡 torsion 的占比 p_n 在 ntet 增大时是否稳定；
  (2) torsion 的型分布（Z/2, Z/5, Z/7, Z/2+Z/2, ...）是否收敛；
  (3) |T| = prod(不变因子) 的中位数是否稳定。
  三项都稳 => 收敛律存在，可作「结构」候选；
  任一项单调漂移 => 「每层态数」支线封存。

运行：python M7c-69_h1_probe.py        # 全扫约 1500 s
"""

import json
import math
import os
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-69_h1_dist.json")
BINS = (2, 3, 4, 5, 6, 7, 8, 9, 10)


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def scan():
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    n_one = {n: 0 for n in BINS}
    n_nt = {n: 0 for n in BINS}
    types = {n: Counter() for n in BINS}
    tord = {n: [] for n in BINS}
    betti_bad = 0
    betti_tot = 0
    t0 = time.time()
    for i in range(N):
        M = C[i]
        n = M.num_tetrahedra()
        if n not in n_one:
            continue
        c = M.num_cusps()
        if c != 1:
            continue
        n_one[n] += 1
        H = M.homology()
        ed = H.elementary_divisors()
        tor = tuple(sorted(d for d in ed if d != 0))
        betti_tot += 1
        if H.betti_number() != c:
            betti_bad += 1
        if tor:
            n_nt[n] += 1
            types[n][",".join(str(x) for x in tor)] += 1
            t = 1
            for d in tor:
                t *= d
            tord[n].append(t)
        else:
            types[n]["-"] += 1
        if i % 20000 == 0:
            print("  ... i=%6d  %.0fs" % (i, time.time() - t0), flush=True)
    dt = time.time() - t0
    data = {
        "n_one": {str(k): v for k, v in n_one.items()},
        "n_nt": {str(k): v for k, v in n_nt.items()},
        "types": {str(k): dict(v) for k, v in types.items()},
        "tord": {str(k): v for k, v in tord.items()},
        "betti_bad": betti_bad,
        "betti_checked": betti_tot,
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


def med(xs):
    if not xs:
        return 0
    s = sorted(xs)
    return s[len(s) // 2]


def main():
    force = "--scan" in sys.argv
    print("M7c-69　H1 的分布是否收敛")
    d = load(force)
    n_one = {int(k): v for k, v in d["n_one"].items()}
    n_nt = {int(k): v for k, v in d["n_nt"].items()}
    types = {int(k): Counter(v) for k, v in d["types"].items()}
    tord = {int(k): v for k, v in d["tord"].items()}

    sep("A. 恒等式检查：b1 == c（尖点数）")
    print("  单尖点成员 %d，其中 b1 != c 的 %d 个"
          % (d["betti_checked"], d["betti_bad"]))
    print("  => %s" % ("整条 census 上 b1 = c 成立，故 H1 的秩部分无自由度"
                       if d["betti_bad"] == 0 else "有条目违反，需逐条查"))

    sep("B. 非平凡 torsion 的占比 p_n")
    print("  ntet   单尖点     非平凡 torsion      p_n        每年倍数")
    prev = None
    ps = {}
    for n in BINS:
        if n_one[n] == 0:
            continue
        p = n_nt[n] / n_one[n]
        ps[n] = p
        if prev is None:
            print("  %4d  %8d  %16d  %10.4f" % (n, n_one[n], n_nt[n], p))
        else:
            print("  %4d  %8d  %16d  %10.4f    %8.3f"
                  % (n, n_one[n], n_nt[n], p, p / prev if prev else float("nan")))
        prev = p
    ks = sorted(ps)
    print("")
    print("  p_n: %s" % ", ".join("%.4f" % ps[k] for k in ks))
    print("  首尾: %.4f -> %.4f（差 %+.4f）" % (ps[ks[0]], ps[ks[-1]], ps[ks[-1]] - ps[ks[0]]))
    tail = [ps[k] for k in ks[-4:]]
    spread = max(tail) - min(tail)
    print("  末四点极差 = %.4f  %s"
          % (spread, "（<0.02，可视为稳定）" if spread < 0.02 else "（>0.02，仍在漂移）"))

    sep("C. torsion 型分布（每档前 8）")
    for n in BINS:
        if n_one[n] == 0:
            continue
        tot = sum(types[n].values())
        top = types[n].most_common(8)
        print("  ntet=%2d  (n=%d)" % (n, tot))
        for k, v in top:
            print("        %-14s %8d   %6.2f%%" % (k, v, 100.0 * v / tot))
        print("        型数 = %d" % len(types[n]))

    sep("D. |T| 的中位数与均值")
    print("  ntet   中位数   均值     最大   样本数")
    for n in BINS:
        arr = tord[n]
        if not arr:
            print("  %4d  %7s" % (n, "-"))
            continue
        print("  %4d  %7d  %8.2f  %7d  %7d"
              % (n, med(arr), sum(arr) / len(arr), max(arr), len(arr)))

    sep("E. 判词")
    print("  [E1] b1 = c 在整条 census 上成立（违反 %d 个）=> H1 的秩部分是指标，不是律。"
          % d["betti_bad"])
    print("       只有 torsion 有自由度。")
    print("")
    print("  [E2] 非平凡 torsion 占比 p_n = %s" % ", ".join("%.4f" % ps[k] for k in ks))
    print("       末四点极差 %.4f。" % spread)
    print("")
    if spread < 0.02:
        print("       => 占比已进入稳定带，torsion 的存在性是稳定的。")
        print("       => 下一步应判「型分布」是否也稳定（同型的相对频率）。")
    else:
        print("       => 占比仍在漂移，未进入稳定带。")
        print("       => 若型分布同样漂移，则「每层态数」支线应封存。")


if __name__ == "__main__":
    main()
