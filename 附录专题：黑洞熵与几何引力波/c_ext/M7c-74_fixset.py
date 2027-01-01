# -*- coding: utf-8 -*-
"""
M7c-74　用 t3mlite 的 Mcomplex 拿组合置换，判 |Aut|=2 对合的固定点集

t3mlite（snappy.snap.t3mlite.mcomplex.Mcomplex）的 isomorphisms_to 返回
{tetra: [tetra', Perm4]}，是完整组合置换——这是 M7c-73 判"受阻"时漏掉的层级。

已知限制：t3mlite 只看见保定向部分。标定 m003/m004/m009 为 8/8/4（通过），
m015 只得 2（几何 4，因为它有反定向等距）。目标层 |Aut|=2 已验证全部保定向
（M7c-73：3794/3794 的 det 多重集为 {+1,+1}），故对这一层应能看全。

覆盖核对：每个成员的 t3mlite 自同构数必须等于 2；否则剔除并报数。

固定点集的组合判据（对换面）：对阶 2 自同构 σ，
  · 不动四面体：σ(t) = t，再看 Perm4 π 在 4 个顶点上的固定点数
      π 有 1 个固定顶点 → 固定点集含从该顶点出发的射线
      π 无固定顶点（双换位）→ 固定点集是连两对棱中点的线段
  · 交换四面体对：σ(t) = t' ≠ t，固定集可能穿过 t∪t'
按「不动四面体数 + Perm4 类型」做离散分类。
"""

import json
import math
import os
import time

import snappy
from snappy.snap.t3mlite import Mcomplex

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
JOUT = os.path.join(OUT, "M7c-74_fixset.json")
SINGLE_EXPECT = {5: 223, 6: 913, 7: 3388}
AUT2_EXPECT = {5: 163, 6: 724, 7: 2907}
IDENT = (0, 1, 2, 3)


def type_of(H):
    ed = H.elementary_divisors()
    tors = sorted(d for d in ed if d != 0)
    if not tors:
        return "-"
    if len(tors) == 1 and tors[0] in (2, 3, 5):
        return str(tors[0])
    return "other"


def classify(Mc, iso):
    """给定非恒等对合 iso，返回 (不动四面体数, 标签)。

    注意：isomorphisms_to 内部会 rebuild，Mc[i] 与 iso 的键不是同一批对象，
    故只能迭代 iso.items()，不能用 Mc[i] 去查。
    """
    nfix = 0
    fixed_vertex_flags = []
    for t, (t2, p) in iso.items():
        if t2 is t:
            nfix += 1
            nv = sum(1 for k in range(4) if p.tuple()[k] == k)
            fixed_vertex_flags.append(nv)
    # 阶 2 自同构的不动四面体上，Perm4 只可能是恒等、单换位对、双换位
    tag = "%d,perm%s" % (nfix, "".join(str(x) for x in sorted(fixed_vertex_flags)))
    return nfix, tag


def main():
    t0 = time.time()
    print("M7c-74　|Aut|=2 的对合固定点集（t3mlite 组合置换）")
    print("")

    single = {5: 0, 6: 0, 7: 0}
    aut2 = {5: 0, 6: 0, 7: 0}
    cover_ok = {5: 0, 6: 0, 7: 0}
    cover_bad = {5: 0, 6: 0, 7: 0}
    # cnt[ntet][label][type]
    cnt = {5: {}, 6: {}, 7: {}}
    # 被 t3mlite 剔除者（自同构数 ≠ 2）的型分布，用于查剔除是否带偏
    cnt_bad = {5: {}, 6: {}, 7: {}}

    for M in snappy.OrientableCuspedCensus:
        nt = M.num_tetrahedra()
        if nt > 7:
            break
        if nt < 5:
            continue
        if M.num_cusps() != 1:
            continue
        single[nt] += 1
        if M.symmetry_group().order() != 2:
            continue
        aut2[nt] += 1

        Mc = Mcomplex(M)
        isos = Mc.isomorphisms_to(Mc)
        if len(isos) != 2:
            cover_bad[nt] += 1
            tb = type_of(M.homology())
            cnt_bad[nt][tb] = cnt_bad[nt].get(tb, 0) + 1
            continue
        cover_ok[nt] += 1

        # 找非恒等元
        non_id = None
        for iso in isos:
            if any(v[1].tuple() != IDENT for v in iso.values()):
                non_id = iso
                break
        if non_id is None:
            cover_bad[nt] += 1
            cover_ok[nt] -= 1
            continue

        nfix, tag = classify(Mc, non_id)
        t = type_of(M.homology())
        cnt[nt].setdefault(tag, {}).setdefault(t, 0)
        cnt[nt][tag][t] += 1

    print("=" * 92)
    print("覆盖核对")
    print("=" * 92)
    ok = True
    for nt in (5, 6, 7):
        f1 = "OK" if single[nt] == SINGLE_EXPECT[nt] else "**差 %+d**" % (single[nt] - SINGLE_EXPECT[nt])
        f2 = "OK" if aut2[nt] == AUT2_EXPECT[nt] else "**差 %+d**" % (aut2[nt] - AUT2_EXPECT[nt])
        if single[nt] != SINGLE_EXPECT[nt] or aut2[nt] != AUT2_EXPECT[nt]:
            ok = False
        print("  ntet=%d  单尖点 %5d（应 %5d，%s）  aut=2 %5d（应 %5d，%s）"
              % (nt, single[nt], SINGLE_EXPECT[nt], f1, aut2[nt], AUT2_EXPECT[nt], f2))
        print("         t3mlite 自同构数=2：%5d   不等于 2：%d" % (cover_ok[nt], cover_bad[nt]))
    print("")
    print("  ⟹ 数量对齐" if ok else "  ⟹ 数量不对")

    print("")
    print("=" * 92)
    print("剔除是否带偏：t3mlite 给 2 的  vs  不给 2 的")
    print("=" * 92)
    print("  ntet   成功组 n   平凡%   ±     |  剔除组 n   平凡%   ±     |  差(点)")
    for nt in (5, 6, 7):
        okc = {}
        for tag in cnt[nt]:
            for t, v in cnt[nt][tag].items():
                okc[t] = okc.get(t, 0) + v
        n1 = sum(okc.values())
        b = cnt_bad[nt]
        n2 = sum(b.values())
        if n1 == 0 or n2 == 0:
            print("  %4d   %5d  --  |  %5d  --" % (nt, n1, n2))
            continue
        p1 = 100.0 * okc.get("-", 0) / n1
        s1 = 100.0 * math.sqrt(max(p1 / 100 * (1 - p1 / 100), 0) / n1)
        p2 = 100.0 * b.get("-", 0) / n2
        s2 = 100.0 * math.sqrt(max(p2 / 100 * (1 - p2 / 100), 0) / n2)
        print("  %4d   %5d  %6.2f  %4.2f  |  %5d  %6.2f  %4.2f  |  %+6.2f  z=%.2f"
              % (nt, n1, p1, s1, n2, p2, s2, p2 - p1, abs(p2 - p1) / math.sqrt(s1 ** 2 + s2 ** 2)))

    print("")
    print("=" * 92)
    print("按 (ntet, 不动四面体数+Perm4 类型) 交叉")
    print("=" * 92)
    print("  ntet  标签                  成员   平凡%    ±     Z/2    Z/3    Z/5   其余")
    rows = {}
    for nt in (5, 6, 7):
        for tag in sorted(cnt[nt], key=lambda x: (-sum(cnt[nt][x].values()), x)):
            c = cnt[nt][tag]
            tot = sum(c.values())
            if tot == 0:
                continue
            p = 100.0 * c.get("-", 0) / tot
            se = 100.0 * math.sqrt(max(p / 100 * (1 - p / 100), 0) / tot)
            rows[(nt, tag)] = (tot, p, se)
            print("  %4d  %-22s %5d  %6.2f  %4.2f  %5.2f  %5.2f  %5.2f  %5.2f"
                  % (nt, tag, tot, p, se, 100.0 * c.get("2", 0) / tot,
                     100.0 * c.get("3", 0) / tot, 100.0 * c.get("5", 0) / tot,
                     100.0 * c.get("other", 0) / tot))
        print("")

    print("=" * 92)
    print("判词")
    print("=" * 92)
    tags = sorted({tag for nt in (5, 6, 7) for tag in cnt[nt]})
    print("  出现的标签（不动四面体数,perm 固定顶点数序列）：")
    for tg in tags:
        v = [sum(cnt[nt].get(tg, {}).values()) for nt in (5, 6, 7)]
        print("     %-22s ntet5=%-4d ntet6=%-4d ntet7=%-4d" % (tg, v[0], v[1], v[2]))
    print("")
    if len(tags) == 1:
        print("  只有一种类型 ⟹ 固定点集类型**不随 ntet 变**，但也不构成细分，")
        print("  故 12.29 点仍无法用「对合类型」解释。")
    else:
        print("  出现 %d 种类型 ⟹ 可做同格对比：" % len(tags))
        for nt in (5, 6, 7):
            present = [(tg, rows[(nt, tg)]) for tg in cnt[nt] if (nt, tg) in rows]
            if len(present) < 2:
                print("     ntet=%d：只有一种类型，无法同格对比" % nt)
                continue
            base = sorted(present, key=lambda x: -x[1][0])[0]
            print("     ntet=%d：" % nt)
            for tg, (tot, p, se) in sorted(present, key=lambda x: -x[1][0]):
                d = p - base[1][1]
                sed = math.sqrt(se ** 2 + base[1][2] ** 2)
                print("        %-22s %6.2f%% ± %.2f (n=%d)  与主类差 %+.2f 点 z=%.2f"
                      % (tg, p, se, tot, d, abs(d) / sed if sed else 0))

    with open(JOUT, "w", encoding="utf-8") as f:
        json.dump({"cnt": {str(k): {kk: vv for kk, vv in v.items()} for k, v in cnt.items()},
                   "single": {str(k): v for k, v in single.items()},
                   "aut2": {str(k): v for k, v in aut2.items()},
                   "cover_ok": {str(k): v for k, v in cover_ok.items()},
                   "cover_bad": {str(k): v for k, v in cover_bad.items()},
                   "cnt_bad": {str(k): v for k, v in cnt_bad.items()},
                   "seconds": round(time.time() - t0, 1)}, f, ensure_ascii=False, indent=1)
    print("")
    print("cache -> %s   （%.1f s）" % (JOUT, time.time() - t0))


if __name__ == "__main__":
    main()
