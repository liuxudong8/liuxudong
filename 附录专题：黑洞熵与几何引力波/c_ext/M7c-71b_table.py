# -*- coding: utf-8 -*-
"""
M7c-71b　完整比例表：给定 (|Aut|, 体积格) 的四型占比 + 每格标准误

纯读 M7c-70c 的交叉表缓存，不动 census（秒级）。
每格给二项标准误 sqrt(p(1-p)/n)（百分点），把「±5 点」落到实际精度上。
"""

import json
import math
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
J70C = os.path.join(OUT, "M7c-70c_aut_vol.json")
VSTEP = 0.05
BASE = ("-", "2", "3", "5")


def se(p, n):
    if n <= 0:
        return 0.0
    p = p / 100.0
    return 100.0 * math.sqrt(max(p * (1 - p), 0) / n)


def main():
    with open(J70C, encoding="utf-8") as f:
        d = json.load(f)
    cross = {int(a): {int(v): Counter(c) for v, c in vv.items()}
             for a, vv in d["cross"].items()}

    print("M7c-71b　给定 (|Aut|, 体积格) 的四型占比（ntet=10，单尖点）")
    print("体积格 = 每体体积 V/(ntet·v_tet)，以 v_tet 为单位")
    print("±   = 二项标准误 sqrt(p(1-p)/n)，百分点")

    for au in (1, 2, 4, 8):
        if au not in cross:
            continue
        tot_all = sum(sum(c.values()) for c in cross[au].values())
        print("")
        print("=" * 92)
        print("|Aut| = %d    成员 %d" % (au, tot_all))
        print("=" * 92)
        print("  体积格        n     平凡    ±    Z/2    ±    Z/3    ±    Z/5    ±    其余")
        for vb in sorted(cross[au]):
            c = cross[au][vb]
            tot = sum(c.values())
            if tot < 100:
                continue
            v = []
            for t in BASE:
                p = 100.0 * c[t] / tot
                v.append((p, se(p, tot)))
            r = 100.0 * (tot - sum(c[t] for t in BASE)) / tot
            print("  %.2f-%.2f  %6d  %5.2f %4.2f  %5.2f %4.2f  %5.2f %4.2f  %5.2f %4.2f  %5.2f"
                  % (vb * VSTEP, (vb + 1) * VSTEP, tot,
                     v[0][0], v[0][1], v[1][0], v[1][1],
                     v[2][0], v[2][1], v[3][0], v[3][1], r))

    # 汇总：误差量级
    print("")
    print("=" * 92)
    print("误差量级")
    print("=" * 92)
    ses = []
    for au in cross:
        for vb in cross[au]:
            c = cross[au][vb]
            tot = sum(c.values())
            if tot < 200:
                continue
            for t in BASE:
                ses.append(se(100.0 * c[t] / tot, tot))
    if ses:
        ses.sort()
        print("  n>=200 的格共 %d 个占比：标准误 中位 %.2f 点，90%% 分位 %.2f 点，最大 %.2f 点"
              % (len(ses), ses[len(ses) // 2], ses[int(0.9 * len(ses))], ses[-1]))
        print("  跨 ntet 的层内漂移（M7c-70 实测）：aut=2 极差 2.68 点，aut=4 极差 0.90 点")
        print("  方和根合计：约 %.1f 点" % math.sqrt(ses[int(0.9 * len(ses))] ** 2 + 2.68 ** 2))


if __name__ == "__main__":
    main()
