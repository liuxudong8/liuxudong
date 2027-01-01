# -*- coding: utf-8 -*-
"""
M7c-72c　三层链条检验（按名字枚举版）

M7c-72 的 census[i] 随机访问路径每个约 0.045 s，全表要 9500 s，不可用。
census 的命名是按 ntet 分段的（m: 2-5 体，s: 6 体，v: 7 体），
故直接按名字枚举这三段：约 5100 次查询、数秒完成。

先核对枚举出的成员数是否等于 M7c-66 的 all 列（301/962/3552），
不等则说明编号范围没覆盖全，结果不能用。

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
REF = 63.78
TOL = 2.68
BASE = ("-", "2", "3", "5")

# M7c-66 的全表分布（ntet: all / cusp=1）
ALL_EXPECT = {5: 234, 6: 962, 7: 3552}
SINGLE_EXPECT = {5: 223, 6: 913, 7: 3388}
# M7c-71 补扫得到的 aut 分布（ntet=10 之外新增）
AUT_EXPECT = {5: {2: 163, 4: 60}, 6: {2: 724, 4: 166, 8: 20}, 7: {1: 6, 2: 2907, 4: 471, 8: 4}}


def type_of(H):
    ed = H.elementary_divisors()
    tors = sorted(d for d in ed if d != 0)
    if not tors:
        return "-"
    if len(tors) == 1 and tors[0] in (2, 3, 5):
        return str(tors[0])
    return "other"


def enumerate_segment(prefix, lo, hi, width):
    """按名字枚举一段，返回 [(name, ntet, cusps, aut, type)]，只算 aut=2 的型。"""
    rows = []
    for k in range(lo, hi):
        nm = "%s%0*d" % (prefix, width, k)
        try:
            M = snappy.Manifold(nm)
        except Exception:
            continue
        nt = M.num_tetrahedra()
        if nt == 0:
            continue
        cusps = M.num_cusps()
        au = M.symmetry_group().order()
        t = type_of(M.homology()) if (au == 2 and cusps == 1) else None
        rows.append((nm, nt, cusps, au, t))
    return rows


def main():
    t0 = time.time()
    print("M7c-72　三层链条检验（按名字枚举）")
    print("判据：固定 |Aut|=2，平凡占比落在 %.2f ± %.2f = [%.2f, %.2f]"
          % (REF, TOL, REF - TOL, REF + TOL))
    print("")

    segs = [("m", 0, 600, 3), ("s", 0, 1300, 3), ("v", 0, 4200, 4)]
    all_rows = []
    for pre, lo, hi, w in segs:
        r = enumerate_segment(pre, lo, hi, w)
        all_rows.extend(r)
        print("  段 %-2s 枚举成功 %5d 个（%.1f s）" % (pre, len(r), time.time() - t0), flush=True)

    # 覆盖性核对
    print("")
    print("=" * 88)
    print("覆盖性核对（与 M7c-66 / M7c-71 对账）")
    print("=" * 88)
    ok = True
    for nt in (5, 6, 7):
        got_all = sum(1 for r in all_rows if r[1] == nt)
        got_one = sum(1 for r in all_rows if r[1] == nt and r[2] == 1)
        e1, e2 = ALL_EXPECT[nt], SINGLE_EXPECT[nt]
        f1 = "OK" if got_all == e1 else "**差 %+d**" % (got_all - e1)
        f2 = "OK" if got_one == e2 else "**差 %+d**" % (got_one - e2)
        if got_all != e1 or got_one != e2:
            ok = False
        print("  ntet=%d  全部 %5d（应 %5d，%s）   单尖点 %5d（应 %5d，%s）"
              % (nt, got_all, e1, f1, got_one, e2, f2))
    for nt in (5, 6, 7):
        got = {}
        for r in all_rows:
            if r[1] == nt and r[2] == 1:
                got[r[3]] = got.get(r[3], 0) + 1
        exp = AUT_EXPECT[nt]
        bad = {a: (got.get(a, 0), exp.get(a, 0)) for a in set(got) | set(exp)
               if got.get(a, 0) != exp.get(a, 0)}
        print("  ntet=%d  |Aut| 构成 %s  %s"
              % (nt, "OK" if not bad else "**不符** " + str(bad), ""))
        if bad:
            ok = False
    print("")
    print("  ⟹ 覆盖完整，结果可用" if ok else "  ⟹ 覆盖不完整，下面结果不可当判据")

    # 型分布
    print("")
    print("=" * 88)
    print("|Aut|=2 档的型分布")
    print("=" * 88)
    print("  ntet  aut=2    平凡%   ±      Z/2    Z/3    Z/5   其余  型数")
    rows = {}
    for nt in (5, 6, 7):
        c = {}
        for r in all_rows:
            if r[1] == nt and r[2] == 1 and r[3] == 2:
                c[r[4]] = c.get(r[4], 0) + 1
        tot = sum(c.values())
        if tot == 0:
            continue
        p = 100.0 * c.get("-", 0) / tot
        se = 100.0 * math.sqrt(max(p / 100 * (1 - p / 100), 0) / tot)
        rows[nt] = (tot, p, se)
        print("  %4d  %6d  %6.2f  %4.2f  %5.2f  %5.2f  %5.2f  %5.2f  %3d"
              % (nt, tot, p, se,
                 100.0 * c.get("2", 0) / tot, 100.0 * c.get("3", 0) / tot,
                 100.0 * c.get("5", 0) / tot,
                 100.0 * c.get("other", 0) / tot, len(c)))
    print("")
    print("  对照（M7c-70，ntet=8,9,10）：66.46 / 65.24 / 63.78")

    # 判词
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
        json.dump({"by_n": {str(k): {
            t: sum(1 for r in all_rows if r[1] == k and r[2] == 1 and r[3] == 2 and r[4] == t)
            for t in set(r[4] for r in all_rows if r[1] == k and r[2] == 1 and r[3] == 2)}
            for k in (5, 6, 7)},
            "seconds": round(time.time() - t0, 1)}, f, ensure_ascii=False, indent=1)
    print("")
    print("cache -> %s   （总 %.1f s）" % (JOUT, time.time() - t0))


if __name__ == "__main__":
    main()
