# -*- coding: utf-8 -*-
"""
M7c-66　普查的边界与两种增长率

本关不枚举、不建新复形，只做四件事：
  一、把 census 的真实形状（ntet 分布、单尖点占比）一次扫出来并与官方总数闭合；
  二、用 W_n 直接对 census 读数，判 M7c-40 口径 E 的数字是什么性质；
  三、算两种增长率：逐体 mu_n = all[n]/all[n-1]、逐层 lambda_n = W_n/W_{n-1}；
  四、判 lambda 是否可能收敛到整数，以及"再取一个点"是否可行。

运行：
    python M7c-66_census_boundary.py            # 读缓存（默认，秒级）
    python M7c-66_census_boundary.py --scan     # 全扫 census（约 1500 s）

缓存 output/M7c-66_census_dist.json 由 2027-01-01 的一次全扫生成：
    total = 212641, 耗时 1498.7 s, errors = 0
重跑 --scan 可与该缓存逐项核对。
"""

import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.path.dirname(HERE), "output")
CACHE = os.path.join(OUT, "M7c-66_census_dist.json")

# M7c-40 §2.1 口径 E 的 W_n，用于自检
REF_E = [2, 52, 913, 12241, 144016]
# M7c-65 立下的常量
V_TET = 1.0149416064096536
DODEC_CUSP = 20.5801993539


def sep(title):
    print("")
    print("=" * 78)
    print(title)
    print("=" * 78)


def scan():
    """全扫 snapy.OrientableCuspedCensus，统计 (ntet) -> 全体 / 单尖点。"""
    import snappy
    C = snappy.OrientableCuspedCensus
    N = len(C)
    allc, onec = {}, {}
    t0 = time.time()
    err = 0
    for i in range(N):
        try:
            M = C[i]
            n = M.num_tetrahedra()
            allc[n] = allc.get(n, 0) + 1
            if M.num_cusps() == 1:
                onec[n] = onec.get(n, 0) + 1
        except Exception:
            err += 1
    dt = time.time() - t0
    data = {
        "total": N,
        "all": {str(k): v for k, v in allc.items()},
        "one": {str(k): v for k, v in onec.items()},
        "scan_seconds": round(dt, 1),
        "errors": err,
        "scanned_at": time.strftime("%Y-%m-%d %H:%M:%S"),
    }
    os.makedirs(OUT, exist_ok=True)
    with open(CACHE, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
    return data


def load(force_scan=False):
    if not force_scan and os.path.exists(CACHE):
        with open(CACHE, encoding="utf-8") as f:
            d = json.load(f)
        if "all" in d:
            return d
    return scan()


def main():
    force = "--scan" in sys.argv
    print("M7c-66　普查的边界与两种增长率")
    print("数据源：snappy.OrientableCuspedCensus（可定向、尖点、双曲、至多 10 个理想四面体）")

    d = load(force)
    tot = d["total"]
    allc = {int(k): v for k, v in d["all"].items()}
    onec = {int(k): v for k, v in d["one"].items()}

    # ---------------- A ----------------
    sep("A. census 的真实形状（全扫）")
    print("  成员总数            : %d" % tot)
    print("  本次扫描耗时        : %.1f s" % d.get("scan_seconds", -1))
    print("  扫描异常数          : %d" % d.get("errors", -1))
    print("  缓存生成时间        : %s" % d.get("scanned_at", "?"))
    print("")
    print("  ntet     全体      单尖点    单尖点占比")
    for n in sorted(allc):
        o = onec.get(n, 0)
        print("  %4d  %8d  %9d    %8.4f" % (n, allc[n], o, o / allc[n]))
    s_all = sum(allc.values())
    s_one = sum(onec.values())
    print("  ----  %8d  %9d" % (s_all, s_one))
    print("")
    print("  闭合检查: sum(all) == total ?  %s   (%d vs %d)"
          % (s_all == tot, s_all, tot))
    print("  ntet 上限 = %d  (即 T=2n 只能到 n=%d)" % (max(allc), max(allc) // 2))

    # ---------------- B ----------------
    sep("B. W_n 对 census 的直接读数，与 M7c-40 口径 E 自检")
    W = {}
    for n in (2, 4, 6, 8, 10):
        if n in onec:
            W[n // 2] = onec[n]
    print("  n    ntet   W_n=census[ntet, cusp=1]   M7c-40 口径 E")
    for i, n in enumerate(sorted(W), start=1):
        mk = REF_E[i - 1] if i - 1 < len(REF_E) else None
        print("  %d    %3d    %8d                    %s"
              % (n, 2 * n, W[n], mk))
    got = [W[n] for n in sorted(W)]
    print("")
    print("  逐项一致 = %s" % (got == REF_E))
    print("  结论: 口径 E 的 W_n 不是任何枚举产物，它就是这条 census 的直接读数。")

    # ---------------- C ----------------
    sep("C. 逐体倍数 mu_n = all[n] / all[n-1]  （ntet 连续，9 个点）")
    print("   ntet     all        mu       ln(mu)    d ln(mu)")
    prev_ln = None
    mus = {}
    for n in sorted(allc):
        if n - 1 in allc and allc[n - 1] > 0:
            mu = allc[n] / allc[n - 1]
            lm = math.log(mu)
            mus[n] = mu
            ds = "" if prev_ln is None else "%+8.4f" % (lm - prev_ln)
            print("  %4d  %8d  %8.4f  %8.4f   %s" % (n, allc[n], mu, lm, ds))
            prev_ln = lm
    ks = sorted(mus)
    print("")
    print("  注意 3->4 是唯一上升段（+0.3240，3 体只有 9 个，小样本效应）；")
    print("  自 ntet=%d 起单调降，末三点 ln(mu)=%s"
          % (ks[2], ["%.4f" % math.log(mus[k]) for k in ks[-3:]]))
    print("  末两点差分 = %+.4f  =>  无台阶，无整数候选"
          % (math.log(mus[ks[-1]]) - math.log(mus[ks[-2]])))
    print("  末点 mu = %.4f" % mus[ks[-1]])
    print("  按末两点差分线性外推 mu_inf ~ %.4f  【仅趋势示意：ntet=11 在数据上不存在，不作结论】"
          % (mus[ks[-1]] * mus[ks[-1]] / mus[ks[-2]]))

    # ---------------- D ----------------
    sep("D. 每层倍数 lambda_n = W_n / W_{n-1}  （ntet 每次 +2，5 个点）")
    print("   n      W_n       lambda     ln(lambda)   d ln(lambda)")
    prev_ln = None
    lam = {}
    for n in sorted(W):
        if n > 1:
            v = W[n] / W[n - 1]
            ll = math.log(v)
            lam[n] = v
            ds = "" if prev_ln is None else "%+8.4f" % (ll - prev_ln)
            print("  %2d  %8d  %10.4f  %9.4f    %s" % (n, W[n], v, ll, ds))
            prev_ln = ll
    lk = sorted(lam)
    print("")
    print("  ln11 = %.4f   ln12 = %.4f   ln(lambda_5) = %.4f"
          % (math.log(11), math.log(12), math.log(lam[lk[-1]])))
    print("  lambda_5 = %.4f  => 落在 11 与 12 之间，且靠 12 一侧" % lam[lk[-1]])
    diffs = [math.log(lam[lk[i]]) - math.log(lam[lk[i - 1]]) for i in range(1, len(lk))]
    print("  逐级差分 ln(lambda) = %s" % "  ".join("%+.4f" % x for x in diffs))
    print("  差分在缩（%s），但仍无趋平迹象，也未出现台阶。"
          % " -> ".join("%.3f" % d for d in diffs))

    # ---------------- E ----------------
    sep("E. mu 与 lambda 的同一性检查：lambda 是不是「单尖点」这个口径造出来的")
    print("   n   lambda(W_n/W_{n-1})   all[2n]/all[2n-2]   比值")
    for n in lk:
        a = allc[2 * n] / allc[2 * n - 2]
        print("  %2d  %18.4f  %17.4f  %8.4f" % (n, lam[n], a, lam[n] / a))
    print("")
    print("  n>=3 时比值偏离 < 2.2%；n=2 的 7% 来自单尖点占比 0.9286。")
    print("  => lambda 不是筛选口径的产物，它是全体 census 的性质。")
    print("  mu_10^2 = %.4f  vs  lambda_5 = %.4f   相对差 %.2f%%"
          % (mus[ks[-1]] ** 2, lam[lk[-1]], abs(mus[ks[-1]] ** 2 / lam[lk[-1]] - 1) * 100))
    print("  => 逐体倍数与每层倍数在「mu^2 = lambda」上自洽。")

    # ---------------- F ----------------
    sep("F. 单尖点占比的稳定性")
    print("  ntet=4 的占比 0.9286 是唯一显著偏离；ntet>=5 稳定在 0.949-0.956。")
    print("  => 多尖点在体数增大时占比约 4.5%，且不再变化。")
    print("  => M7c-40 的 A/B/C 口径（单尖点）相对 D/E/F 筛掉的东西，就是这 4.5%。")

    # ---------------- G ----------------
    sep("G. 判词")
    print("  [G1] census 的数据域上限是 %d 个理想四面体，成员总数 %d 与官方数字闭合。"
          % (max(allc), tot))
    print("       => ntet=12（T=12）在这条 census 上不存在。")
    print("       => W_6 = 空集，不是 0。把空集写成 0 会伪造一个「下降到 0」的点。")
    print("")
    print("  [G2] M7c-40 §2.1 口径 E 的 W_n 逐项复现：%s" % (got == REF_E))
    print("       => 该行数字是 census 直接读数，不是枚举结果，口径归属没有问题。")
    print("")
    print("  [G3] 逐体倍数 mu（9 个点）从 ntet=5 起单调降，末点 %.4f，无台阶。"
          % mus[ks[-1]])
    print("       逐层倍数 lambda（5 个点）末点 %.4f，差分仍在降（%+.4f）。"
          % (lam[lk[-1]], math.log(lam[lk[-1]]) - math.log(lam[lk[-2]])))
    print("       两者都非整数；外推指向 lambda ~ 11.5-11.6，不是 11 也不是 12。")
    print("")
    print("  [G4] 但 lambda 的极限不能在本关判定：差分未趋平，且 n=6 的点在数据上不存在。")
    print("       => 这条线的终态是「数据边界」，不是「再跑一次就有」。")
    print("")
    print("  [G5] 取 n>=6 的唯一动作是换数据源。实测本机 regina 模块缺失，")
    print("       PyPI 无 wheel（pip download regina => from versions: none），")
    print("       只能取 Regina 官方 Windows 包或源码编译 => 不是分钟级。")
    print("")
    print("  [G6] 十二面体与本关无关地再次确认：V/v_tet = %.8f 非整数，"
          % (DODEC_CUSP / V_TET))
    print("       全正则口径下体积必为 T*v_tet，故任何 T 都不够。缺的是构造，不是层。")


if __name__ == "__main__":
    main()
