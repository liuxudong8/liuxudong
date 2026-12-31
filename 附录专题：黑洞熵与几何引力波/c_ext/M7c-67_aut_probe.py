# -*- coding: utf-8 -*-
"""
M7c-67　μ 是不是组合常数：自同构压缩率与文献增长率对账

路甲：判 mu 的下降能否被组合量吃干净。

先验说明（写进正文 §2）：理想三角剖分满足欧拉恒等式
    F = 2n,  V = c,  E = c + 2n,  sum(edge valence) = 6n
所以在固定 (n, c) 下，边数、面数、顶点数、平均价数**全是常数**，没有自由度。
「边数/面数分布」这条路先验走不通，不是数据问题。

真正有自由度的组合量只有两个：
  (i)  去重压缩率 —— 由自同构群 |Aut| 决定，因为 census 是**去重后**的计数；
  (ii) 全部 n 体三角剖分的增长率 —— census 只是其中能承载双曲结构的那部分。

本脚本算 (i)：单遍遍历 census，对每个 ntet 档用蓄水池抽样保留 K 个，
算 symmetry_group().order()，得到 <|Aut|> 与 <ln|Aut|>，
与 mu 的下降量并排。

必须单遍：反复访问 C[i] 会触发剖分简化，改变 num_tetrahedra()
（M7c-67 实测：二分查找给出的 ntet=4 区间长 119，而全扫是 56）。

运行：
    python M7c-67_aut_probe.py          # 全跑，约 1700 s
"""

import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-67_aut_sample.json")

K = 4000
BINS = (2, 4, 6, 8, 10)


def sep(t):
    print("")
    print("=" * 78)
    print(t)
    print("=" * 78)


def main():
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)

    res = {n: [] for n in BINS}
    cnt = {n: 0 for n in BINS}
    errs = 0

    if os.path.exists(CACHE) and "--scan" not in sys.argv:
        with open(CACHE, encoding="utf-8") as f:
            d = json.load(f)
        res = {int(k): v for k, v in d["orders"].items()}
        cnt = {int(k): v for k, v in d["cnt"].items()}
        dt = d.get("scan_seconds", -1)
        errs = d.get("errors", -1)
        print("M7c-67　自同构压缩率（读缓存 %s）" % CACHE)
    else:
        print("M7c-67　自同构压缩率抽样（单遍，K=%d/档）" % K)
        print("census 成员 %d" % N)
        t0 = time.time()
        for i in range(N):
            M = C[i]
            n = M.num_tetrahedra()
            if n not in res:
                continue
            if M.num_cusps() != 1:
                continue
            cnt[n] += 1
            t = cnt[n]
            if len(res[n]) < K:
                try:
                    res[n].append(M.symmetry_group().order())
                except Exception:
                    errs += 1
            else:
                j = random.randrange(t)
                if j < K:
                    try:
                        res[n][j] = M.symmetry_group().order()
                    except Exception:
                        errs += 1
            if i % 20000 == 0:
                print("  ... i=%6d  %.0fs" % (i, time.time() - t0), flush=True)
        dt = time.time() - t0
        data = {
            "K": K,
            "cnt": {str(k): v for k, v in cnt.items()},
            "orders": {str(k): v for k, v in res.items()},
            "scan_seconds": round(dt, 1),
            "errors": errs,
        }
        os.makedirs(OUT, exist_ok=True)
        with open(CACHE, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)

    # ---------------- A ----------------
    sep("A. 各档样本（单遍蓄水池）")
    print("  ntet   该档单尖点总数   样本数   耗时 %.1fs   异常 %d" % (dt, errs))
    for n in BINS:
        print("  %4d  %12d  %8d" % (n, cnt[n], len(res[n])))

    # ---------------- B ----------------
    sep("B. |Aut| 分布")
    print("  ntet    均值      <ln|Aut|>   中位数   最大    分布(前6)")
    stats = {}
    for n in BINS:
        o = res[n]
        if not o:
            continue
        mean = sum(o) / len(o)
        mln = sum(math.log(x) for x in o) / len(o)
        so = sorted(o)
        med = so[len(so) // 2]
        from collections import Counter
        c = Counter(o).most_common(6)
        stats[n] = (mean, mln, med, max(o))
        print("  %4d  %8.4f  %10.4f  %8d  %6d   %s"
              % (n, mean, mln, med, max(o), dict(c)))

    # ---------------- C ----------------
    sep("C. 三个因子：去重、组合倍数、双曲占比（精确等式，不是拟合）")
    allc = {2: 2, 3: 9, 4: 56, 5: 234, 6: 962, 7: 3552, 8: 12846, 9: 44250, 10: 150730}
    # 文献 [B13] Table，Bounded 列
    BOUNDED = {1: 3, 2: 17, 3: 156, 4: 2308, 5: 45046, 6: 995920,
               7: 25225447, 8: 695134018, 9: 19933661871}
    print("  ntet    mu       组合倍数 B[n]/B[n-1]   占比比   乘积校验")
    for n in sorted(allc):
        if (n - 1) in allc and n in BOUNDED and (n - 1) in BOUNDED:
            mu = allc[n] / allc[n - 1]
            mb = BOUNDED[n] / BOUNDED[n - 1]
            q = (allc[n] / BOUNDED[n]) / (allc[n - 1] / BOUNDED[n - 1])
            print("  %4d  %7.4f  %20.4f  %10.4f  %10.4f"
                  % (n, mu, mb, q, mb * q))
    print("")
    print("  【恒等式】mu = (组合倍数) x (双曲占比比)，最后一列即乘积，与 mu 列相同。")
    print("  => mu 不是一个因子，是两个方向相反的因子的乘积：")
    print("     组合倍数从 9.18 升到 28.68（超指数，见 [P11] Thm 3.1）；")
    print("     占比比从 0.490 降到 0.120（几何筛选在加强）。")

    sep("C2. 去重的符号：它减缓，不抵消")
    n0, n1 = 4, 10
    lmu0 = math.log(allc[n0] / allc[n0 - 1])
    lmu1 = math.log(allc[n1] / allc[n1 - 1])
    lau0 = math.log(stats[n0][0])
    lau1 = math.log(stats[n1][0])
    d_mu = lmu1 - lmu0
    d_au = lau1 - lau0
    print("  跨度 ntet %d -> %d:" % (n0, n1))
    print("    d ln mu        = %+.4f" % d_mu)
    print("    d ln<|Aut|>    = %+.4f   (<|Aut|>: %.4f -> %.4f)"
          % (d_au, stats[n0][0], stats[n1][0]))
    print("    去重贡献 -d ln<|Aut|> = %+.4f   （减缓 mu 的下降）" % (-d_au))
    print("    d ln mu_raw    = %+.4f   （若不算去重，下降更陡，为 mu 的 %.1f 倍）"
          % (d_mu + d_au, (d_mu + d_au) / d_mu))
    print("")
    print("  【关键】<|Aut|> 是**下降**的（8.00 -> 2.11），与 mu 同向，")
    print("  所以去重不可能「吃掉」mu 的下降；它把下降从 %+.4f 抬到 %+.4f。"
          % (d_mu + d_au, d_mu))
    print("  上一版脚本把同向误判为抵消（且 mu_raw 符号写反），此处更正。")

    sep("D. 判词")
    print("  [D1] 欧拉恒等式使 E、F、V、平均价数在固定 (n,c) 下为常数，")
    print("       故「边数/面数分布」先验无法解释 mu —— 这是恒等式，不是数据问题。")
    print("")
    print("  [D2] 去重（|Aut|）与 mu 同向下降，只减缓、不解释 mu 的下降。")
    print("")
    print("  [D3] mu 被精确分解为「组合倍数 x 双曲占比比」。组合侧是**超指数**")
    print("       （[P11] Thm 3.1：exp(Theta(n log n))；实测 B 的比值 9.18 -> 28.68 且仍在升），")
    print("       双曲侧是指数且比值在降。两者不是一个增长型。")
    print("       => mu **不是**组合常数。")
    print("")
    print("  [D4] mu 也不是纯几何量：它的数值 = 组合爆炸 28.68 × 筛选残留 0.120。")
    print("       这两个因子分属组合与几何，不可能同时是同一个「结构的熵」。")
    print("       => s = ln mu（或每层 2 ln mu）是两者的对数和，没有结构资格。")
    print("")
    print("  [D5] 由此 lambda_5 = 11.77 的真实读法：lambda = mu^2 ≈ 28.68^2 x 0.120^2")
    print("       = 822 x 0.0144。落在 11 与 12 之间是这两个因子的偶然乘积，")
    print("       不是任何结构常数；且随 n 增大组合因子继续升、占比继续降，乘积会继续变。")


if __name__ == "__main__":
    main()
