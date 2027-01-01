# -*- coding: utf-8 -*-
"""
M7c-70c　控制变量：|Aut| 是不是体积的代理

M7c-70 发现 |Aut|=4 档平凡占比 10.02%，|Aut|=2 档 63.78%，偏离 53 点。
但若 aut=4 的成员体积也系统性偏大，则"|Aut| 解释"可能只是"体积解释"换名。

做法：**单遍**遍历 ntet=10 的单尖点成员（纪律 210：不可建索引后回访，
回访会触发剖分简化改变 num_tetrahedra），同时记 (aut, 体积格, 型)，
输出交叉表：
  1. 各 |Aut| 档的体积分位数；
  2. 控制体积后，|Aut|=2 与 |Aut|=4 在**同一体积格**内的平凡占比差是否仍在。
     若控制体积后差距仍 ~53 点，则 |Aut| 独立生效，不是体积的代理。

运行：python M7c-70c_aut_vol.py      # 约 1100 s
"""

import json
import os
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-70c_aut_vol.json")
V_TET = 1.0149416064096536
VSTEP = 0.05
TARGET_N = 10
BASE = ("-", "2", "3", "5")


def q(arr, p):
    if not arr:
        return 0.0
    a = sorted(arr)
    return a[min(len(a) - 1, int(p * len(a)))]


def scan():
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    # cross[aut][vbin][type] = count
    cross = defaultdict(lambda: defaultdict(Counter))
    vol_by_aut = defaultdict(list)
    t0 = time.time()
    for i in range(N):
        M = C[i]
        n = M.num_tetrahedra()
        if n != TARGET_N:
            continue
        if M.num_cusps() != 1:
            continue
        H = M.homology()
        ed = H.elementary_divisors()
        tor = tuple(sorted(d for d in ed if d != 0))
        ty = ",".join(str(x) for x in tor) if tor else "-"
        au = M.symmetry_group().order()
        vv = float(M.volume()) / TARGET_N / V_TET
        vb = int(round(vv / VSTEP))
        cross[au][vb][ty] += 1
        vol_by_aut[au].append(round(vv, 5))
        if i % 20000 == 0:
            print("  ... i=%6d  %.0fs" % (i, time.time() - t0), flush=True)
    dt = time.time() - t0
    data = {
        "cross": {str(a): {str(v): dict(c) for v, c in cross[a].items()} for a in cross},
        "vol_by_aut": {str(a): v for a, v in vol_by_aut.items()},
        "scan_seconds": round(dt, 1),
    }
    with open(CACHE, "w", encoding="utf-8") as f:
        json.dump(data, f)
    return data


def main():
    d = None
    if os.path.exists(CACHE):
        with open(CACHE, encoding="utf-8") as f:
            d = json.load(f)
        print("(读缓存)")
    else:
        d = scan()
    cross = {int(a): {int(v): Counter(c) for v, c in vv.items()}
             for a, vv in d["cross"].items()}
    vol_by_aut = {int(a): v for a, v in d["vol_by_aut"].items()}

    tot_all = sum(sum(sum(c.values()) for c in vv.values()) for vv in cross.values())
    print("")
    print("=" * 78)
    print("1. 各 |Aut| 档的每体体积（ntet=10，共 %d 个，%.1f s）"
          % (tot_all, d["scan_seconds"]))
    print("=" * 78)
    print("  %5s %8s %8s %8s %8s %8s" % ("|Aut|", "成员", "5%", "25%", "50%", "95%"))
    for au in sorted(vol_by_aut, key=lambda a: -len(vol_by_aut[a])):
        arr = vol_by_aut[au]
        if len(arr) < 100:
            continue
        print("  %5d %8d %8.4f %8.4f %8.4f %8.4f"
              % (au, len(arr), q(arr, .05), q(arr, .25), q(arr, .50), q(arr, .95)))

    print("")
    print("=" * 78)
    print("2. 控制体积：同一体积格内 |Aut|=2 与 |Aut|=4 的平凡占比")
    print("=" * 78)
    print("  体积格      |Aut|=2 平凡%  (n)      |Aut|=4 平凡%  (n)    差(点)")
    for vb in sorted(cross.get(2, {})):
        c2 = cross[2].get(vb, Counter())
        c4 = cross.get(4, {}).get(vb, Counter())
        t2 = sum(c2.values())
        t4 = sum(c4.values())
        if t2 < 200 or t4 < 100:
            continue
        p2 = 100.0 * c2["-"] / t2
        p4 = 100.0 * c4["-"] / t4
        print("  %.2f-%.2f   %9.2f (%6d)     %9.2f (%5d)    %7.2f"
              % (vb * VSTEP, (vb + 1) * VSTEP, p2, t2, p4, t4, p2 - p4))

    print("")
    print("=" * 78)
    print("3. 已知成员参照")
    print("=" * 78)
    try:
        import snappy
        for nm in ("m003", "m004", "m009", "m015"):
            M = snappy.Manifold(nm)
            print("  %-6s ntet=%d vol=%.6f aut=%-3d H1=%-8s v/v_tet=%.5f"
                  % (nm, M.num_tetrahedra(), float(M.volume()),
                     M.symmetry_group().order(), str(M.homology()),
                     float(M.volume()) / M.num_tetrahedra() / V_TET))
    except Exception as e:
        print("  跳过：", e)


if __name__ == "__main__":
    main()
