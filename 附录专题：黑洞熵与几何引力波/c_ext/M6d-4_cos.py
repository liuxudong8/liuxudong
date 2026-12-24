# -*- coding: utf-8 -*-
"""M6d-4：最终判决——B(j) = A(j)j^6 是不是单支 Regge 相位的余弦？（MD §17）

依据（本批已测）：
  * 几何鞍点 Im W = 10*arccos(1/4) - 6pi = -5.668395，mod 2pi = +0.614790；
    逐 link arg H_ab = 4*(+arccos(1/4)) + 6*(-arccos(-1/4))；Re W = 0（|H_ab| 全 = 1）。
  * level-0 只有两支：原点（Im W = 0）与几何族（Im W ≡ +0.614790）。
  * 原点（DC）实测占比 1.35%，被压制 74 倍 => n_sigma = 0。
  * A(j) 逐点相位 = 0.0435 j + 在 j=3/8/13/18 处的 pi 跳变 => 近实数。

于是唯一剩下的模型是：A(j)j^6 = (2pi)^6 * jp_geo/sqrt|det| * cos(j Im W + psi)。
本脚本把这个模型做最小二乘，报 a、psi、残差，并与 pg 比。
"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
F = 0.614790102          # Im W(几何) mod 2pi


def fit_cos(js, B, f):
    M = np.column_stack([np.cos(f * js), np.sin(f * js)])
    c, *_ = np.linalg.lstsq(M, B.real, rcond=None)
    a = np.hypot(*c)
    psi = np.arctan2(-c[1], c[0])
    r = B - (M @ c).astype(complex)
    return a, psi, np.linalg.norm(r) / np.linalg.norm(B), M @ c


def main():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(float)
    A = d["re"] + 1j * d["im"]
    B = A * js ** 6
    pg = 8.520562e-4
    p0 = 1.870527e-3

    print("=== 1) 固定 f = Im W(几何) = 0.614790102 的实数余弦拟合 ===")
    a, psi, rr, model = fit_cos(js, B, F)
    print(f"  a = {a:.6e}   psi = {psi:+.6f}   relres = {rr:.5f}")
    print(f"  a/pg = {a/pg:.5f}   a/(pg/2) = {a/(pg/2):.5f}")
    print("   j    |B|_data    |B|_model   B.real      B.imag")
    for k, j in enumerate(js):
        print(f"  {int(j):2d}   {abs(B[k]):.4e}  {abs(model[k]):.4e}  {B[k].real:+.4e}  {B[k].imag:+.4e}")

    print("\n=== 2) f 自由（1 维扫描） ===")
    best = None
    for f in np.linspace(0.55, 0.70, 15001):
        a, psi, rr, _ = fit_cos(js, B, f)
        if best is None or rr < best[3]:
            best = (f, a, psi, rr)
    f, a, psi, rr = best
    print(f"  f = {f:.6f}   a = {a:.6e}   psi = {psi:+.6f}   relres = {rr:.5f}")
    print(f"  f/ImW = {f/F:.5f}    a/pg = {a/pg:.5f}")

    print("\n=== 3) 两点检验：真实余弦应给出 B.imag 极小 ===")
    print(f"  max|Im B|/max|B| = {np.abs(B.imag).max()/np.abs(B).max():.4f}")
    print(f"  mean|Im B|/mean|B| = {np.abs(B.imag).mean()/np.abs(B).mean():.4f}")

    print("\n=== 4) 相位记账：psi 与 -pi/2+?  ===")
    print(f"  psi = {psi:+.6f};  psi mod pi = {psi % np.pi:+.6f};  pi/2={np.pi/2:.6f}")
    print(f"  零点位置 j0 = (pi/2 - psi)/f = {(np.pi/2 - psi)/f:.4f}，间距 pi/f = {np.pi/F:.4f}")

    print("\n=== 5) 绝对归一化 ===")
    print(f"  a/pg = {a/pg:.5f}  => |C| = {a/pg:.4f}")
    print(f"  若含原点：a/(p0+pg) = {a/(p0+pg):.5f}  (= 旧的 0.39 量级)")


if __name__ == "__main__":
    main()
