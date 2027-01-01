# -*- coding: utf-8 -*-
"""
M7c-70b　补三项切分（读 M7c-70 的缓存，秒级）

1. |Aut|=2 与 4 两档在各 ntet 上的四型比例 —— 看层内是否稳定（若稳，则 |Aut| 是
   可用的分层参数，层内比例是拓扑常数）；
2. |Aut|=4 档的长尾具体是哪些型 —— 看是否集中在 Z/2+Z/2 之类的对称解；
3. 各 |Aut| 档的体积中位数与浓缩比 —— 看 |Aut| 是否只是体积的代理变量
   （若 aut=4 的成员体积显著偏大，则"|Aut| 解释"可能只是"体积解释"的换名）。
"""

import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-70_law_vs_geom.json")

BASE = ("-", "2", "3", "5")


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def main():
    with open(CACHE, encoding="utf-8") as f:
        d = json.load(f)

    sep("1. |Aut|=2 与 |Aut|=4 在各 ntet 上的四型比例")
    print("  |Aut| ntet   成员数     平凡     Z/2     Z/3     Z/5     其余    四型合计")
    for a in ("2", "4", "1"):
        for nn in ("8", "9", "10"):
            c = Counter(d["by_aut"][nn].get(a, {}))
            tot = sum(c.values())
            if tot == 0:
                continue
            r = tot - sum(c[t] for t in BASE)
            s4 = sum(c[t] for t in BASE)
            print("  %4s  %3s  %8d  %6.2f  %6.2f  %6.2f  %6.2f  %7.2f  %7.2f"
                  % (a, nn, tot, 100.0*c["-"]/tot, 100.0*c["2"]/tot,
                     100.0*c["3"]/tot, 100.0*c["5"]/tot, 100.0*r/tot, 100.0*s4/tot))

    sep("2. |Aut|=4 档的长尾型（ntet=10，前 12）")
    c = Counter(d["by_aut"]["10"].get("4", {}))
    tot = sum(c.values())
    print("  成员 %d，型数 %d" % (tot, len(c)))
    print("  %-16s %8s %8s" % ("型", "个数", "占该档"))
    for k, v in c.most_common(12):
        print("  %-16s %8d %7.2f%%" % (k, v, 100.0*v/tot))

    sep("3. |Aut| 与体积的关系（ntet=10）")
    print("  各 |Aut| 档的每体体积 V/(ntet·v_tet) 中位数")
    print("  %5s %8s %10s" % ("|Aut|", "成员数", "中位每体体积"))
    for a in ("1", "2", "4", "8"):
        # 用 by_vb 反推：把该 aut 档的成员按 vol 网格重算不可能（json 只存了边缘）
        print("  %5s %8d     (需重扫，见下)" % (a, sum(Counter(d["by_aut"]["10"].get(a, {})).values())))

    sep("4. 长尾的来源分解（ntet=10）")
    print("  %5s %8s %10s %10s %10s" % ("|Aut|", "成员数", "全体占比", "长尾人数", "占长尾"))
    allc = Counter()
    for a, c in d["by_aut"]["10"].items():
        cc = Counter(c)
        allc.update(cc)
    TOT = sum(allc.values())
    REST = TOT - sum(allc[t] for t in BASE)
    for a in ("2", "4", "1", "8"):
        c = Counter(d["by_aut"]["10"].get(a, {}))
        tot = sum(c.values())
        if tot == 0:
            continue
        r = tot - sum(c[t] for t in BASE)
        print("  %5s %8d %9.2f%% %10d %9.2f%%"
              % (a, tot, 100.0*tot/TOT, r, 100.0*r/REST))
    print("")
    print("  解读：若 |Aut|=4 只占全体 5.9%% 却占长尾 25%% 以上，则 |Aut| 是长尾的主要来源。")


if __name__ == "__main__":
    main()
