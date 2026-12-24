# -*- coding: utf-8 -*-
"""M6d-39d 两顶点振幅的 j 标度分析
===============================================================================
读 output\\M6d-39_two_vertex.jsonl，给
  (1) 表：j, |A1|, |A2|, nn, k2, k2n, k2h, k2nh
  (2) 局部指数 p(j) = -dln Y/dln j（中心差分）
  (3) 幂律拟合 Y = C j^{-p} 与常数假设的对数残差 rms 比较
  (4) 图 output\\M6d-39_scaling.png
用法
  python M6d-39d_analyze.py [key ...]   默认 key = A1 A2 nn k2n k2nh
"""
import json, os, sys, math
import numpy as np

HERE = r"H:\lean\work\bh_entropy_benchmark"
OUT = os.path.join(HERE, "output")
JSONL = os.path.join(OUT, "M6d-39_two_vertex.jsonl")


def load():
    rows = {}
    for line in open(JSONL, encoding="utf-8"):
        line = line.strip()
        if not line:
            continue
        r = json.loads(line)
        rows[float(r["j"])] = r
    return [rows[k] for k in sorted(rows)]


def get(r, key):
    if key in ("k2n", "k2nh", "nn", "nnh", "share"):
        return float(r[key])
    v = r[key]
    return complex(v[0], v[1])


def series(rows, key):
    j = np.array([r["j"] for r in rows], float)
    y = np.array([abs(get(r, key)) for r in rows], float)
    return j, y


def local_exp(j, y):
    out = []
    for i in range(1, len(j) - 1):
        p = -(math.log(y[i + 1]) - math.log(y[i - 1])) / (math.log(j[i + 1]) - math.log(j[i - 1]))
        out.append((j[i], p))
    return out


def fit_power(j, y, jmin=None):
    m = np.ones_like(j, bool) if jmin is None else (j >= jmin)
    X = np.vstack([np.ones(m.sum()), np.log(j[m])]).T
    b, res, *_ = np.linalg.lstsq(X, np.log(y[m]), rcond=None)
    pred = X @ b
    rms = float(np.sqrt(np.mean((np.log(y[m]) - pred) ** 2)))
    # 常数假设
    rms0 = float(np.sqrt(np.mean((np.log(y[m]) - np.log(y[m]).mean()) ** 2)))
    return dict(C=math.exp(b[0]), p=-b[1], rms=rms, rms_const=rms0, n=int(m.sum()), jmin=j[m][0])


def main():
    rows = load()
    keys = sys.argv[1:] or ["A1", "A2", "nn", "k2n", "k2nh"]
    print("j     " + "".join("%14s" % k for k in keys) + "   nk5   sec")
    for r in rows:
        line = "%-5g " % r["j"]
        for k in keys:
            v = get(r, k)
            line += "%14.6e" % abs(v)
        line += "  %3d  %7.1f" % (r["nk5"], r.get("sec", 0))
        print(line)

    print("\n[局部指数 p(j) = -dlnY/dlnj]")
    for k in keys:
        j, y = series(rows, k)
        if len(j) < 3:
            continue
        le = local_exp(j, y)
        print("  %-5s " % k + "  ".join("j=%.0f:%+.3f" % (a, b) for a, b in le))

    print("\n[幂律拟合 Y=C j^-p，与常数假设比较（对数残差 rms）]")
    for k in keys:
        j, y = series(rows, k)
        if len(j) < 3:
            continue
        for jmin in (1, 4):
            if len(j[j >= jmin]) < 3:
                continue
            f = fit_power(j, y, jmin)
            print("  %-5s j>=%-3g n=%d  p=%+.4f  C=%.6e  rms(power)=%.4f  rms(const)=%.4f"
                  % (k, f["jmin"], f["n"], f["p"], f["C"], f["rms"], f["rms_const"]))

    # 图
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
        for k in ("A1", "A2", "nn"):
            j, y = series(rows, k)
            ax[0].plot(j, y, "o-", label=k)
        ax[0].set_xscale("log"); ax[0].set_yscale("log")
        ax[0].set_xlabel("j"); ax[0].set_ylabel("|amplitude|"); ax[0].legend(); ax[0].grid(alpha=.3)
        ax[0].set_title("two-vertex amplitudes")
        for k in ("k2n", "k2nh"):
            j, y = series(rows, k)
            ax[1].plot(j, y, "o-", label=k)
        ax[1].set_xscale("log"); ax[1].set_yscale("log")
        ax[1].set_xlabel("j"); ax[1].set_ylabel(r"$\kappa$"); ax[1].legend(); ax[1].grid(alpha=.3)
        ax[1].set_title(r"$\kappa_{2n}=nn/|A_1|^2$")
        fig.tight_layout()
        p = os.path.join(OUT, "M6d-39_scaling.png")
        fig.savefig(p, dpi=130)
        print("\nfigure -> " + p)
    except Exception as e:
        print("plot skipped: %r" % (e,))


if __name__ == "__main__":
    main()
