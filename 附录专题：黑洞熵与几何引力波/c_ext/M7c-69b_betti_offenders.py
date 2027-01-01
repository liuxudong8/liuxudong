# -*- coding: utf-8 -*-
"""
M7c-69b　定位 b1 != c 的 136 个成员

M7c-69 主扫得到：203123 个单尖点成员中 136 个不满足 b1 == num_cusps。
这条式子在 cusped 双曲 3-流形上本应是恒等式（边界全 torus 时，Poincaré-Lefschetz
给出 b1 = b2 + c，故 b1 = c <=> b2 = 0）。136 个违反必须逐条看清：
是 b1 > c（有 b2 > 0，可约/含不可压缩曲面），还是 b1 < c（边界非 torus）。

运行：python M7c-69b_betti_offenders.py
"""

import json
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-69b_offenders.json")


def scan():
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    bad = []
    t0 = time.time()
    for i in range(N):
        M = C[i]
        c = M.num_cusps()
        if c != 1:
            continue
        H = M.homology()
        b1 = H.betti_number()
        if b1 != c:
            bad.append({
                "i": i,
                "name": M.name(),
                "ntet": M.num_tetrahedra(),
                "cusps": c,
                "H1": str(H),
                "b1": b1,
                "vol": round(M.volume(), 6),
            })
        if i % 20000 == 0:
            print("  ... i=%6d  bad=%3d  %.0fs" % (i, len(bad), time.time() - t0), flush=True)
    dt = time.time() - t0
    data = {"bad": bad, "n_bad": len(bad), "scan_seconds": round(dt, 1),
            "scanned_at": time.strftime("%Y-%m-%d %H:%M:%S")}
    with open(CACHE, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False)
    return data


def main():
    if os.path.exists(CACHE):
        with open(CACHE, encoding="utf-8") as f:
            d = json.load(f)
        print("(读缓存 %s)" % CACHE)
    else:
        d = scan()
    bad = d["bad"]
    print("")
    print("=" * 78)
    print("b1 != c 的成员：共 %d 个（扫描 %.1f s）" % (len(bad), d["scan_seconds"]))
    print("=" * 78)

    by_n = {}
    for b in bad:
        by_n.setdefault(b["ntet"], []).append(b)
    print("")
    print("按 ntet 分布：")
    for n in sorted(by_n):
        print("  ntet=%2d  %d 个" % (n, len(by_n[n])))

    print("")
    print("前 20 条：")
    print("  %-12s %4s %3s %4s  %-24s %s" % ("name", "ntet", "c", "b1", "H1", "vol"))
    for b in bad[:20]:
        print("  %-12s %4d %3d %4d  %-24s %.6f"
              % (b["name"], b["ntet"], b["cusps"], b["b1"], b["H1"], b["vol"]))

    print("")
    print("b1 与 c 的关系：")
    gt = sum(1 for b in bad if b["b1"] > b["cusps"])
    lt = sum(1 for b in bad if b["b1"] < b["cusps"])
    print("  b1 > c : %d    b1 < c : %d" % (gt, lt))
    print("  => %s" % ("全部是 b1 > c，即 b2 > 0：含不可压缩闭合曲面"
                       if lt == 0 else "两种都有，需分别看"))

    print("")
    print("体积是否异常（0 或极小）：")
    vz = [b for b in bad if b["vol"] < 1e-6]
    print("  vol < 1e-6 的 %d 个" % len(vz))
    if bad:
        vs = sorted(b["vol"] for b in bad)
        print("  最小 %.6f  中位 %.6f  最大 %.6f"
              % (vs[0], vs[len(vs) // 2], vs[-1]))


if __name__ == "__main__":
    main()
