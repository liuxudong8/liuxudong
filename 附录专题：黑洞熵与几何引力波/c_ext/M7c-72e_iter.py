# -*- coding: utf-8 -*-
"""
M7c-72e　三层链条检验（顺序迭代版，正确解）

两处坑都绕开了：
1. `census[i]` 是 O(i) 随机访问，循环是 O(n^2)，故卡死；改用 `for M in census` 顺序迭代。
2. `snappy.Manifold("mXXX")` 会简化剖分，把 6 体以上的成员简化成 5 体，
   使 ntet=5 多出 78 个假成员；故不用名字枚举。

ntet 在 census 中按 index 递增（实测 i=0..302 是 2-5 体，303..1265 是 6 体，
1266..4817 是 7 体），故迭代到 ntet>=8 即可 break，只需前约 4900 个。

判据（M7c-71 §7）：固定 |Aut|=2，ntet=5,6,7 的平凡占比应落在 63.78±2.68。
"""

import json
import math
import os
import time

import snappy

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
JOUT = os.path.join(OUT, "M7c-72_chain_test.json")
REF, TOL = 63.78, 2.68
ALL_EXPECT = {5: 234, 6: 962, 7: 3552}
SINGLE_EXPECT = {5: 223, 6: 913, 7: 3388}
AUT_EXPECT = {5: {2: 163, 4: 60}, 6: {2: 724, 4: 166, 8: 20, 6: 1, 24: 2},
              7: {1: 6, 2: 2907, 4: 471, 8: 4}}


def type_of(H):
    ed = H.elementary_divisors()
    tors = sorted(d for d in ed if d != 0)
    if not tors:
        return "-"
    if len(tors) == 1 and tors[0] in (2, 3, 5):
        return str(tors[0])
    return "other"


def main():
    t0 = time.time()
    print("M7c-72　三层链条检验（顺序迭代，ntet=5,6,7）")
    print("判据：固定 |Aut|=2，平凡占比落在 %.2f ± %.2f = [%.2f, %.2f]"
          % (REF, TOL, REF - TOL, REF + TOL))
    print("")

    n_all = {5: 0, 6: 0, 7: 0}
    n_one = {5: 0, 6: 0, 7: 0}
    auts = {5: {}, 6: {}, 7: {}}
    types = {5: {}, 6: {}, 7: {}}
    seen = 0

    for M in snappy.OrientableCuspedCensus:
        nt = M.num_tetrahedra()
        if nt > 7:
            break
        seen += 1
        if nt < 5:
            continue
        n_all[nt] += 1
        cusps = M.num_cusps()
        if cusps != 1:
            continue
        n_one[nt] += 1
        au = M.symmetry_group().order()
        auts[nt][au] = auts[nt].get(au, 0) + 1
        if au != 2:
            continue
        t = type_of(M.homology())
        types[nt][t] = types[nt].get(t, 0) + 1
        if seen % 1000 == 0:
            print("  ... seen=%d  5:%d 6:%d 7:%d  (%.1fs)"
                  % (seen, n_one[5], n_one[6], n_one[7], time.time() - t0), flush=True)

    print("")
    print("=" * 88)
    print("覆盖性核对（与 M7c-66 / M7c-71 对账）")
    print("=" * 88)
    ok = True
    for nt in (5, 6, 7):
        f1 = "OK" if n_all[nt] == ALL_EXPECT[nt] else "**差 %+d**" % (n_all[nt] - ALL_EXPECT[nt])
        f2 = "OK" if n_one[nt] == SINGLE_EXPECT[nt] else "**差 %+d**" % (n_one[nt] - SINGLE_EXPECT[nt])
        if n_all[nt] != ALL_EXPECT[nt] or n_one[nt] != SINGLE_EXPECT[nt]:
            ok = False
        print("  ntet=%d  全部 %5d（应 %5d，%s）   单尖点 %5d（应 %5d，%s）"
              % (nt, n_all[nt], ALL_EXPECT[nt], f1, n_one[nt], SINGLE_EXPECT[nt], f2))
    for nt in (5, 6, 7):
        exp = AUT_EXPECT[nt]
        bad = {a: (auts[nt].get(a, 0), exp.get(a, 0))
               for a in set(auts[nt]) | set(exp) if auts[nt].get(a, 0) != exp.get(a, 0)}
        if bad:
            ok = False
        print("  ntet=%d  |Aut| 构成 %s" % (nt, "OK" if not bad else "**不符** " + str(bad)))
    print("")
    print("  ⟹ 覆盖完整，结果可用" if ok else "  ⟹ 覆盖不完整，结果不可当判据")

    print("")
    print("=" * 88)
    print("|Aut|=2 档的型分布")
    print("=" * 88)
    print("  ntet  aut=2    平凡%   ±      Z/2    Z/3    Z/5   其余  型数")
    rows = {}
    for nt in (5, 6, 7):
        c = types[nt]
        tot = sum(c.values())
        if tot == 0:
            continue
        p = 100.0 * c.get("-", 0) / tot
        se = 100.0 * math.sqrt(max(p / 100 * (1 - p / 100), 0) / tot)
        rows[nt] = (tot, p, se)
        print("  %4d  %6d  %6.2f  %4.2f  %5.2f  %5.2f  %5.2f  %5.2f  %3d"
              % (nt, tot, p, se, 100.0 * c.get("2", 0) / tot,
                 100.0 * c.get("3", 0) / tot, 100.0 * c.get("5", 0) / tot,
                 100.0 * c.get("other", 0) / tot, len(c)))
    print("")
    print("  对照（M7c-70，ntet=8,9,10）：66.46 / 65.24 / 63.78")

    print("")
    print("=" * 88)
    print("判词")
    print("=" * 88)
    lo, hi = REF - TOL, REF + TOL
    allin = True
    for nt in (5, 6, 7):
        if nt not in rows:
            continue
        tot, p, se = rows[nt]
        inside = lo <= p <= hi
        allin = allin and inside
        print("  ntet=%d：%.2f%% ± %.2f   %s [%.2f, %.2f]"
              % (nt, p, se, "落在内" if inside else "**落在外**", lo, hi))
    print("")
    print("  ⟹ 三项全部落在内 ⟹ 链条成立，ntet 无独立影响"
          if allin else "  ⟹ 有项落在外 ⟹ ntet 还有一条不经过 |Aut| 的直接影响")

    if all(nt in rows for nt in (5, 6, 7)):
        seq = [(5, rows[5][1]), (6, rows[6][1]), (7, rows[7][1]),
               (8, 66.46), (9, 65.24), (10, 63.78)]
        print("")
        print("  完整序列（ntet: 平凡%）：" + "  ".join("%d:%.2f" % x for x in seq))
        ds = [seq[k + 1][1] - seq[k][1] for k in range(len(seq) - 1)]
        print("  逐档增量：" + "  ".join("%+.2f" % d for d in ds))
        print("  6 点极差 %.2f，端点斜率 %.3f 点/体"
              % (max(x[1] for x in seq) - min(x[1] for x in seq),
                 (seq[-1][1] - seq[0][1]) / (seq[-1][0] - seq[0][0])))

    with open(JOUT, "w", encoding="utf-8") as f:
        json.dump({"types": {str(k): v for k, v in types.items()},
                   "single": {str(k): v for k, v in n_one.items()},
                   "aut": {str(k): {str(a): b for a, b in v.items()} for k, v in auts.items()},
                   "seconds": round(time.time() - t0, 1)}, f, ensure_ascii=False, indent=1)
    print("")
    print("cache -> %s   （总 %.1f s，迭代 %d 个）" % (JOUT, time.time() - t0, seen))


if __name__ == "__main__":
    main()
