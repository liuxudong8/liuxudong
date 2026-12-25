# -*- coding: utf-8 -*-
"""M6d-41_analyze  两扇区峰高序列：现有数据 + 单扇区律外推预览
===============================================================================
A_EPRL(k) = A(j+) A(j-),  gamma=1/2 -> k=2m, j+=3m, j-=m
|A_EPRL(k)| = 2E(k) |cos(omega k + 2psi) + cos(gamma omega k)|   （k 步 2）
快周期 2pi/(1.5*omega)=6.813 (k)，调制周期 2pi/(0.5*omega)=20.440 (k)

用法:
  python M6d-41_analyze.py            只用已有数据（j<=20 -> m<=6, k<=12）
  python M6d-41_analyze.py ext        j=21..31 用单扇区律外推（预览第 4 个峰）
"""
import os
import sys
import numpy as np

ROOT = r"H:\lean\work\bh_entropy_benchmark"
OM = 0.614790102169007
BASE = os.path.join(ROOT, "output", "dense_lambda_run.npz")
EXT = os.path.join(ROOT, "output", "M6d-41_extension.npz")


def load_tab():
    tab = {}
    for p in (BASE, EXT):
        if os.path.exists(p):
            d = np.load(p)
            for j, r, i in zip(d["js"], d["re"], d["im"]):
                tab[int(j)] = complex(float(r), float(i))
    return tab


def fit_law(tab, jlo=9, jhi=20):
    """|A(j)| j^6 = 2 E0 |cos(OM*j + psi)|，网格扫 psi"""
    js = np.array([j for j in sorted(tab) if jlo <= j <= jhi])
    Y = np.array([abs(tab[j]) * j ** 6 for j in js])
    best = None
    for psi in np.linspace(0, 2 * np.pi, 200001):
        c = 2.0 * np.abs(np.cos(OM * js + psi))
        E0 = float(np.dot(Y, c) / np.dot(c, c))
        res = Y - E0 * c
        s = float(np.sqrt(np.mean(res ** 2)))
        if best is None or s < best[0]:
            best = (s, E0, psi)
    s, E0, psi = best
    rel = s / float(np.mean(Y))
    print("单扇区律拟合 (j=%d..%d, omega 固定 %.15f):" % (jlo, jhi, OM))
    print("  E0 = %.6e   psi = %.6f rad   残差 rms = %.3e (相对 %.2f%%)" % (E0, psi, s, 100 * rel))
    print("  j:  %s" % " ".join("%9d" % j for j in js))
    print("  Y:  %s" % " ".join("%9.4f" % (y * 1e4) for y in Y))
    print("  模型:%s" % " ".join("%9.4f" % (E0 * 2 * abs(np.cos(OM * j + psi)) * 1e4) for j in js))
    print("  偏差:%s" % " ".join("%9.2f%%" % (100 * (y / (E0 * 2 * abs(np.cos(OM * j + psi))) - 1))
                                 for j, y in zip(js, Y)))
    return E0, psi, rel


def predict(tab, E0, psi, j):
    """外推 |A(j)|：用拟合律；若表里有则用真值"""
    if j in tab:
        return tab[j], True
    return E0 * 2 * abs(np.cos(OM * j + psi)) * j ** -6.0, False


def assemble(tab, E0, psi, use_ext, g=0.5, kmax=None):
    rows = []
    m = 1
    while True:
        k = 2 * m
        jp, jm = 3 * m, m
        if kmax is not None and k > kmax + 1e-9:
            break
        if jp > 31 and use_ext:
            break
        Ap, rp = predict(tab, E0, psi, jp)
        Am, rm = predict(tab, E0, psi, jm)
        if not rp and not use_ext:
            break
        A = Ap * Am
        rows.append((k, jp, jm, Ap, Am, A, rp and rm))
        m += 1
    return rows


def report(rows, g=0.5):
    print("\ngamma=%.4f  N=(1+g)/(1-g)=%.6f  快周期 %.4f(k)  调制周期 %.4f(k)"
          % (g, (1 + g) / (1 - g), 2 * np.pi / ((1 + g) / 2 * OM), 2 * np.pi / ((1 - g) / 2 * OM)))
    print("   k   j+   j-   |A(j+)|      |A(j-)|      |A_EPRL|     |A|k^12     真值/外推")
    ks, Ys = [], []
    for k, jp, jm, Ap, Am, A, real in rows:
        Y = abs(A) * k ** 12
        ks.append(k)
        Ys.append(Y)
        print("  %3d  %3d  %3d  %.4e  %.4e  %.4e  %.5e   %s"
              % (k, jp, jm, abs(Ap), abs(Am), abs(A), Y, "真" if real else "推"))
    Ys = np.array(Ys)
    ks = np.array(ks, dtype=float)
    pk = [(ks[i], Ys[i]) for i in range(1, len(Ys) - 1) if Ys[i] > Ys[i - 1] and Ys[i] > Ys[i + 1]]
    mn = [(ks[i], Ys[i]) for i in range(1, len(Ys) - 1) if Ys[i] < Ys[i - 1] and Ys[i] < Ys[i + 1]]
    print("  峰:  %s" % ", ".join("k=%.0f Y=%.4e" % p for p in pk))
    print("  谷:  %s" % ", ".join("k=%.0f Y=%.4e" % p for p in mn))
    if len(pk) >= 2:
        print("  峰间距: %s" % ", ".join("%.2f" % (pk[i + 1][0] - pk[i][0]) for i in range(len(pk) - 1)))
        ymax = max(p[1] for p in pk)
        print("  归一化峰高: %s   (最高=1)" % ", ".join("%.3f" % (p[1] / ymax) for p in pk))
    if len(mn) >= 1:
        ymax = max(p[1] for p in pk) if pk else 1.0
        print("  谷深比: %s" % ", ".join("%.4f" % (m[1] / ymax) for m in mn))


if __name__ == "__main__":
    tab = load_tab()
    print("表内 j: %s" % sorted(tab))
    E0, psi, rel = fit_law(tab)
    use_ext = len(sys.argv) > 1 and sys.argv[1] == "ext"
    print("\n===== 只用真值（%s）=====" % ("含外推" if use_ext else "不外推"))
    rows = assemble(tab, E0, psi, use_ext)
    report(rows)
