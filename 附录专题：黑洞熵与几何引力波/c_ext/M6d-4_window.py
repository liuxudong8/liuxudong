# -*- coding: utf-8 -*-
"""M6d-4 步骤12：频率账目的窗口判决。

疑点：数据偏好频率对 {+0.6148, 5.6684}(=±omega) 加公共偏移 0.0441，
而格点上 omega 只出现在 level -4.0547，level-0 的频率是 {0, 1.2296, 5.0536}。
幅度却严格 level 0（|A|j^6 有界）——两者不能同时为真。

本脚本做两件事：
 (1) 窗口右移：若 0.0441 是有限 j 伪影，它必须随 j0 单调坍缩到 0。
 (2) 任意双频自由搜索（每窗口）：看数据真正的频率对落在哪。
"""
import itertools
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
THETA = 1.2296
OM = 10 * np.arccos(-0.25)
PHI_OM = OM % (2 * np.pi)
D = 2 * np.pi - PHI_OM          # 0.6148 = omega 的镜像频率


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
    return j, A * j ** 6


def fit(y, j, freqs, order):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        for f in freqs:
            cols.append(w * np.exp(1j * f * j))
    M = np.stack(cols, 1)
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    return np.sqrt(np.mean(abs(r) ** 2) / np.mean(abs(y) ** 2)), c


def main():
    j, y = load()
    print(f"omega mod 2pi = {PHI_OM:.5f},  2pi-omega = {D:.5f},  theta = {THETA}\n")

    print("(1) 固定 theta=1.2296 + 1/j，窗口右移时的最优 phi")
    print("   j0   点数   phi*      |phi*-omega|   残差")
    for j0 in (1, 3, 5, 7, 9, 11):
        sel = j >= j0
        yy, jj = y[sel], j[sel]
        best = (9, 0)
        for p in np.linspace(0, 2 * np.pi, 1600, endpoint=False):
            rel, _ = fit(yy, jj, [p, p + THETA], 1)
            if rel < best[0]:
                best = (rel, p)
        rel, phi = best
        print(f"   {j0:2d}   {sel.sum():3d}   {phi:.4f}   "
              f"{abs(phi - PHI_OM):.4f}       {rel:6.2%}")

    print("\n(2) 任意双频自由搜索（order=1），窗口 j>=1")
    sel = j >= 1
    yy, jj = y[sel], j[sel]
    grid = np.linspace(0, 2 * np.pi, 145, endpoint=False)
    best = (9, 0, 0)
    for f1 in grid:
        for f2 in grid:
            if f2 <= f1:
                continue
            rel, _ = fit(yy, jj, [f1, f2], 1)
            if rel < best[0]:
                best = (rel, f1, f2)
    print(f"   粗搜最优: 残差={best[0]:.2%}  f1={best[1]:.4f}  f2={best[2]:.4f}")
    # 局部细化
    f1, f2 = best[1], best[2]
    for _ in range(3):
        for a in np.linspace(f1 - 0.05, f1 + 0.05, 21):
            for b in np.linspace(f2 - 0.05, f2 + 0.05, 21):
                rel, _ = fit(yy, jj, [a, b], 1)
                if rel < best[0]:
                    best = (rel, a, b)
        f1, f2 = best[1], best[2]
    print(f"   细化最优: 残差={best[0]:.3%}  f1={best[1]:.4f}  f2={best[2]:.4f}")
    print(f"   与 omega 支对照: +omega={PHI_OM:.4f}, -omega={D:.4f}, "
          f"+theta={THETA:.4f}, 2theta={2*THETA:.4f}")
    rel, _ = fit(yy, jj, [PHI_OM, D], 1)
    print(f"   强制 ±omega + 1/j: 残差={rel:.2%}")

    print("\n(3) 幅度侧复核：level-0 是否真的必要")
    for L, name in ((0.0, "level 0"), (-4.0547, "level -4.05")):
        m = np.log(abs(y)) + 0 * L
        p = np.polyfit(j, np.log(abs(y)), 1)
        print(f"   fit log|A j^6| = {p[0]:+.4f} j + {p[1]:+.3f}  "
              f"(斜率对应 level {p[0]:+.4f})")


if __name__ == "__main__":
    main()
