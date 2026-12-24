# -*- coding: utf-8 -*-
"""M6d-39e 两顶点标度：归一化幂律拟合与候选纯数检验
===============================================================================
对 k2n / k2nh 做三类拟合，比较对数残差 rms
  (a) Y = C j^-p
  (b) Y = A (2j+1)^-q          （(2j+1) 是 SU(2) 表示维数，自旋泡沫的标准边归一化）
  (c) Y = A (2j+1)^-1/2 固定   → 看 A 是否落在候选纯数上
并打印 A 的逐 j 值与 1/sqrt(2)、1/pi、1/(2pi)、sqrt(1/6) 等候选的比较。
用法  python M6d-39e_fit.py [jmin]
"""
import json, os, sys, math
import numpy as np

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
JSONL = os.path.join(OUT, "M6d-39_two_vertex.jsonl")


def load():
    rows = {}
    for line in open(JSONL, encoding="utf-8"):
        line = line.strip()
        if line:
            r = json.loads(line)
            rows[float(r["j"])] = r
    return [rows[k] for k in sorted(rows)]


def fit(x, y):
    X = np.vstack([np.ones_like(x), np.log(x)]).T
    b, *_ = np.linalg.lstsq(X, np.log(y), rcond=None)
    res = np.log(y) - X @ b
    rms = float(np.sqrt(np.mean(res ** 2)))
    # 斜率标准误
    n, k = X.shape
    s2 = float(np.sum(res ** 2) / max(n - k, 1))
    cov = s2 * np.linalg.inv(X.T @ X)
    return math.exp(b[0]), -b[1], rms, float(math.sqrt(cov[1, 1]))


def main():
    jmin = float(sys.argv[1]) if len(sys.argv) > 1 else 4.0
    rows = [r for r in load() if r["j"] >= jmin]
    j = np.array([r["j"] for r in rows])
    x = 2 * j + 1
    print("j 范围 %g..%g，%d 点\n" % (j.min(), j.max(), len(j)))

    for key in ("k2nh", "k2n"):
        y = np.array([abs(r[key]) for r in rows])
        Ca, pa, ra, ea = fit(j, y)
        Cb, qb, rb, eb = fit(x, y)
        print("[%s]" % key)
        print("  (a) Y=C j^-p        p = %.4f ± %.4f   C = %.6f   rms(log) = %.4f" % (pa, ea, Ca, ra))
        print("  (b) Y=A (2j+1)^-q   q = %.4f ± %.4f   A = %.6f   rms(log) = %.4f" % (qb, eb, Cb, rb))
        A = y * np.sqrt(x)
        m = A.mean(); sd = A.std(ddof=1)
        print("  (c) 固定 q=1/2 的 A = Y*sqrt(2j+1):")
        print("      " + "  ".join("j=%.0f:%.5f" % (a, b) for a, b in zip(j, A)))
        print("      mean = %.5f  sd = %.5f (%.2f%%)   1/sqrt2 = %.5f  (偏差 %+.2f%%)"
              % (m, sd, 100 * sd / m, 1 / math.sqrt(2), 100 * (m / (1 / math.sqrt(2)) - 1)))
        for name, v in (("1/sqrt(2)", 1 / math.sqrt(2)), ("1/pi", 1 / math.pi),
                        ("1/(2pi)", 1 / (2 * math.pi)), ("1/2", 0.5), ("sqrt(1/6)", math.sqrt(1 / 6)),
                        ("2/3", 2 / 3), ("sqrt(15)/12", math.sqrt(15) / 12)):
            print("      候选 %-11s = %.5f   偏差 %+7.2f%%" % (name, v, 100 * (m / v - 1)))
        # 逐点残差去向：是否残留振荡
        r = A / m - 1
        print("      相对残差: " + "  ".join("%+.2f%%" % (100 * t) for t in r))
        print()


if __name__ == "__main__":
    main()
