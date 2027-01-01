# -*- coding: utf-8 -*-
"""
M7c-73　把 ntet 的 12.29 点归因：|Aut|=2 层能否按「对合的定向性」再分

原判法是「取 symmetry_group 生成元，作用在三角剖分的单纯形上数固定点集」。
SnapPy 3.3.2 的 Isometry 只暴露 cusp_images / cusp_maps，**不暴露 tetrahedra_images /
face_images / edge_images**（探测见 M7c-73a/b/c），故原判法在 API 上不可行。

改用可算的替代不变量：cusp_maps 返回 SL(2,C) 矩阵，det=±1。
|Aut|=2 时群有两个元素，恒等元的 det 必为 +1，故两个元素的 det 多重集只有两种：
  {+1,+1}  非恒等对合保（cusp）定向
  {+1,-1}  非恒等对合反（cusp）定向
这个多重集与元素顺序无关，是良定义的离散不变量，等价于「该 Z/2 是否由反定向等距生成」。

判据：
- 若两类的平凡占比差异大 → ntet 的 12.29 点主要来自「层的成分变化」，独立边降级为「层未细分」
- 若两类平凡占比相同、且两类在 ntet 上的配比也不变 → 独立边成立
- 若配比随 ntet 变但类内占比相同 → 12.29 点可由成分变化解释（辛普森型）
"""

import json
import math
import os
import time

import snappy

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
JOUT = os.path.join(OUT, "M7c-73_det.json")
SINGLE_EXPECT = {5: 223, 6: 913, 7: 3388}
AUT2_EXPECT = {5: 163, 6: 724, 7: 2907}


def det_sign(m):
    """SL(2,C) 矩阵的行列式符号；非 ±1 返回 None。"""
    try:
        d = complex(m.det())
    except Exception:
        return None
    if abs(d - 1) < 1e-6:
        return 1
    if abs(d + 1) < 1e-6:
        return -1
    return None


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
    print("M7c-73　|Aut|=2 层按对合定向性再分（cusp_maps 的 det）")
    print("")

    # cnt[ntet][detkey][type] ; detkey in {'pp','pm','other'}
    cnt = {5: {}, 6: {}, 7: {}}
    single = {5: 0, 6: 0, 7: 0}
    aut2 = {5: 0, 6: 0, 7: 0}
    bad = 0

    for M in snappy.OrientableCuspedCensus:
        nt = M.num_tetrahedra()
        if nt > 7:
            break
        if nt < 5:
            continue
        if M.num_cusps() != 1:
            continue
        single[nt] += 1
        G = M.symmetry_group()
        if G.order() != 2:
            continue
        aut2[nt] += 1
        ds = []
        for iso in G.isometries():
            cm = iso.cusp_maps()
            s = det_sign(cm[0]) if cm else None
            ds.append(s)
        ds = sorted(ds)
        if ds == [1, 1]:
            key = "pp"
        elif ds == [-1, 1]:
            key = "pm"
        else:
            key = "other"
            bad += 1
        t = type_of(M.homology())
        cnt[nt].setdefault(key, {}).setdefault(t, 0)
        cnt[nt][key][t] += 1

    span = max(single[k] for k in (5, 6, 7)) / max(single[4] if 4 in single else 1, 1)
    print("=" * 90)
    print("覆盖核对")
    print("=" * 90)
    ok = True
    for nt in (5, 6, 7):
        f1 = "OK" if single[nt] == SINGLE_EXPECT[nt] else "**差 %+d**" % (single[nt] - SINGLE_EXPECT[nt])
        f2 = "OK" if aut2[nt] == AUT2_EXPECT[nt] else "**差 %+d**" % (aut2[nt] - AUT2_EXPECT[nt])
        if single[nt] != SINGLE_EXPECT[nt] or aut2[nt] != AUT2_EXPECT[nt]:
            ok = False
        print("  ntet=%d  单尖点 %5d（应 %5d，%s）   aut=2 %5d（应 %5d，%s）"
              % (nt, single[nt], SINGLE_EXPECT[nt], f1, aut2[nt], AUT2_EXPECT[nt], f2))
    if bad:
        ok = False
        print("  **det 非 ±1 的成员 %d 个**" % bad)
    print("")
    print("  ⟹ 覆盖完整" if ok else "  ⟹ 覆盖有问题")

    print("")
    print("=" * 90)
    print("按 (ntet, det 多重集) 交叉：成员数与平凡占比")
    print("=" * 90)
    print("  ntet  类型   成员   平凡%    ±     Z/2    Z/3    Z/5   其余")
    rows = {}
    for nt in (5, 6, 7):
        for key in ("pp", "pm", "other"):
            if key not in cnt[nt]:
                continue
            c = cnt[nt][key]
            tot = sum(c.values())
            if tot == 0:
                continue
            p = 100.0 * c.get("-", 0) / tot
            se = 100.0 * math.sqrt(max(p / 100 * (1 - p / 100), 0) / tot)
            rows[(nt, key)] = (tot, p, se)
            label = {"pp": "{+1,+1}", "pm": "{+1,-1}", "other": "其他"}[key]
            print("  %4d  %-8s %5d  %6.2f  %4.2f  %5.2f  %5.2f  %5.2f  %5.2f"
                  % (nt, label, tot, p, se,
                     100.0 * c.get("2", 0) / tot, 100.0 * c.get("3", 0) / tot,
                     100.0 * c.get("5", 0) / tot,
                     100.0 * c.get("other", 0) / tot))
        # 小计
        if nt in cnt[nt] or True:
            allc = {}
            for key in cnt[nt]:
                for t, v in cnt[nt][key].items():
                    allc[t] = allc.get(t, 0) + v
            tot = sum(allc.values())
            if tot:
                print("  %4d  %-8s %5d  %6.2f   （合计）"
                      % (nt, "小计", tot, 100.0 * allc.get("-", 0) / tot))
        print("")

    print("=" * 90)
    print("判词：12.29 点能否被 det 分类解释")
    print("=" * 90)
    # 1) 两类配比是否随 ntet 变
    print("  一、配比（{+1,+1} 占 aut=2 的比例）是否随 ntet 变：")
    for nt in (5, 6, 7):
        tot = sum(sum(c.values()) for c in cnt[nt].values())
        pp = sum(cnt[nt].get("pp", {}).values())
        pm = sum(cnt[nt].get("pm", {}).values())
        print("     ntet=%d：{+1,+1} %d（%.1f%%）  {+1,-1} %d（%.1f%%）"
              % (nt, pp, 100.0 * pp / tot, pm, 100.0 * pm / tot))
    print("")
    # 2) 类内平凡占比是否不同
    print("  二、类内平凡占比是否不同：")
    for nt in (5, 6, 7):
        for key in ("pp", "pm"):
            if (nt, key) in rows:
                tot, p, se = rows[(nt, key)]
                print("     ntet=%d %-8s %6.2f%% ± %.2f  (n=%d)"
                      % (nt, key, p, se, tot))
    print("")
    # 3) 同 ntet 内两类的差
    print("  三、同一 ntet 内 {+1,+1} 与 {+1,-1} 的差（这是干净的同格对比）：")
    for nt in (5, 6, 7):
        if (nt, "pp") in rows and (nt, "pm") in rows:
            (t1, p1, s1), (t2, p2, s2) = rows[(nt, "pp")], rows[(nt, "pm")]
            diff = p1 - p2
            sed = math.sqrt(s1 ** 2 + s2 ** 2)
            print("     ntet=%d：%.2f − %.2f = %+.2f 点  合并标准误 %.2f  z=%.2f  %s"
                  % (nt, p1, p2, diff, sed, abs(diff) / sed if sed else 0,
                     "显著" if sed and abs(diff) / sed > 2 else "不显著"))
    print("")
    print("  四、判定逻辑：")
    print("     · 若同格内两类差异显著 → 层内成分本身就影响平凡占比，ntet 的 12.29 点")
    print("       至少有部分来自「各 ntet 上两类配比不同」，独立边降级为层未细分。")
    print("     · 若同格内两类无差异、但配比随 ntet 变 → 12.29 点是成分变化的合成量")
    print("       （辛普森型），仍不是真独立边。")
    print("     · 若同格内无差异、且配比也不随 ntet 变 → 12.29 点无法被 det 解释，独立边成立。")

    with open(JOUT, "w", encoding="utf-8") as f:
        json.dump({"cnt": {str(k): {kk: vv for kk, vv in v.items()} for k, v in cnt.items()},
                   "single": {str(k): v for k, v in single.items()},
                   "aut2": {str(k): v for k, v in aut2.items()},
                   "bad": bad, "seconds": round(time.time() - t0, 1)},
                  f, ensure_ascii=False, indent=1)
    print("")
    print("cache -> %s   （%.1f s）" % (JOUT, time.time() - t0))


if __name__ == "__main__":
    main()
