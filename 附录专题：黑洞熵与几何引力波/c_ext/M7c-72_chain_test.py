# -*- coding: utf-8 -*-
"""
M7c-72　三层链条的可判推论：固定 |Aut|=2，型分布是否随 ntet 变？

判据（M7c-71 §7）：若 ntet → |Aut| → H1 是链条，则固定 |Aut|=2 档内，
ntet=5,6,7 的平凡占比应落在 63.78 ± 2.68 = [61.10, 66.46] 内
（63.78 为 ntet=10 实测，2.68 为 ntet 8/9/10 的极差）。

若显著偏离（尤其单调趋势延续到 5,6,7），则 ntet 还有一条不经过 |Aut| 的直接影响。

只扫 ntet=5,6,7（单尖点、|Aut|=2 共 163+724+2907=3794 个）。
"""

import json
import math
import os

import snappy

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
JOUT = os.path.join(OUT, "M7c-72_chain_test.json")
REF = 63.78          # ntet=10 的 aut=2 平凡占比
TOL = 2.68           # ntet 8/9/10 极差
BASE = ("-", "2", "3", "5")


def type_of(H):
    """型编码：'-' 平凡；'2'/'3'/'5' 单挠；其余 'other'。"""
    ed = H.elementary_divisors()
    tors = sorted(d for d in ed if d != 0)
    if not tors:
        return "-"
    if len(tors) == 1 and tors[0] in (2, 3, 5):
        return str(tors[0])
    return "other"


def main():
    census = snappy.OrientableCuspedCensus
    total = len(census)
    print("M7c-72　三层链条的可判推论：固定 |Aut|=2，ntet=5,6,7")
    print("判据：平凡占比落在 %.2f ± %.2f = [%.2f, %.2f]"
          % (REF, TOL, REF - TOL, REF + TOL))
    print("census 总数 %d" % total)
    print("")

    by_n = {5: {}, 6: {}, 7: {}}
    cnt_aut2 = {5: 0, 6: 0, 7: 0}
    cnt_single = {5: 0, 6: 0, 7: 0}

    for i in range(total):
        M = census[i]
        n = M.num_tetrahedra()
        if n not in (5, 6, 7):
            continue
        if M.num_cusps() != 1:
            continue
        cnt_single[n] += 1
        if M.symmetry_group().order() != 2:
            continue
        cnt_aut2[n] += 1
        t = type_of(M.homology())
        by_n[n][t] = by_n[n].get(t, 0) + 1
        if i % 2000 == 0:
            print("  ... i=%-6d  5:%d 6:%d 7:%d"
                  % (i, cnt_aut2[5], cnt_aut2[6], cnt_aut2[7]), flush=True)

    print("")
    print("=" * 88)
    print("|Aut|=2 档的型分布")
    print("=" * 88)
    print("  ntet  单尖点  aut=2    平凡%   ±      Z/2    Z/3    Z/5   其余  型数")
    rows = {}
    for n in (5, 6, 7):
        c = by_n[n]
        tot = sum(c.values())
        if tot == 0:
            continue
        p = 100.0 * c.get("-", 0) / tot
        se = 100.0 * math.sqrt(max(p / 100 * (1 - p / 100), 0) / tot)
        rows[n] = (tot, p, se)
        print("  %4d  %6d  %6d  %6.2f  %4.2f  %5.2f  %5.2f  %5.2f  %5.2f  %3d"
              % (n, cnt_single[n], tot, p, se,
                 100.0 * c.get("2", 0) / tot, 100.0 * c.get("3", 0) / tot,
                 100.0 * c.get("5", 0) / tot,
                 100.0 * c.get("other", 0) / tot, len(c)))
    print("")
    print("  对照（M7c-70 实测，ntet=8,9,10）：66.46 / 65.24 / 63.78")

    print("")
    print("=" * 88)
    print("判词")
    print("=" * 88)
    lo, hi = REF - TOL, REF + TOL
    allin = True
    for n in (5, 6, 7):
        if n not in rows:
            continue
        tot, p, se = rows[n]
        inside = lo <= p <= hi
        allin = allin and inside
        print("  ntet=%d：%.2f%% ± %.2f   %s [%.2f, %.2f]"
              % (n, p, se, "落在内" if inside else "**落在外**", lo, hi))
    print("")
    print("  ⟹ 三项全部落在内" if allin else "  ⟹ 有项落在内、有项落在外")

    # 序列
    seq = [(5, rows[5][1]), (6, rows[6][1]), (7, rows[7][1]),
           (8, 66.46), (9, 65.24), (10, 63.78)]
    print("")
    print("  完整序列（ntet: 平凡%）：")
    print("   " + "  ".join("%d:%.2f" % x for x in seq))
    ds = [seq[k + 1][1] - seq[k][1] for k in range(len(seq) - 1)]
    print("  逐档增量：" + "  ".join("%+.2f" % d for d in ds))
    print("  6 点极差 %.2f，线性拟合斜率 %.3f 点/体"
          % (max(x[1] for x in seq) - min(x[1] for x in seq),
             (seq[-1][1] - seq[0][1]) / (seq[-1][0] - seq[0][0])))

    with open(JOUT, "w", encoding="utf-8") as f:
        json.dump({"by_n": {str(k): v for k, v in by_n.items()},
                   "single": {str(k): v for k, v in cnt_single.items()},
                   "aut2": {str(k): v for k, v in cnt_aut2.items()}},
                  f, ensure_ascii=False, indent=1)
    print("")
    print("cache -> %s" % JOUT)


if __name__ == "__main__":
    main()
