# -*- coding: utf-8 -*-
"""M6d-4 步骤10：leading = 两模块 + 次阶 1/j 重拟合。

模型（对 j=1..20 拟合 y = A(j) * j^6）：
    y = sum_k j^{-k} [ c0_k e^{i phi j} + c1_k e^{i (phi+theta) j} ],  k=0..order
theta 由 level-0 鞍点给定 = 1.2296（Im S 间隔），phi 为整体规范相位（自由扫描）。

三个问题：
  Q1 加 1/j 后残差降到多少、最优 phi 是否移到 omega mod 2pi = 5.6684
  Q2 次阶系数相对量级是否 O(0.1)（正常微扰）
  Q3 相对相位 arg(c1/c0) 是否等于鞍点前因子预言 ½[arg det(-H0) - arg det(-H1)]
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
THETA = 1.2296
OM = 10 * np.arccos(-0.25)
PHI_OM = OM % (2 * np.pi)


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
    return j, A * j ** 6


def design(j, phi, theta, order):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        cols.append(w * np.exp(1j * phi * j))
        cols.append(w * np.exp(1j * (phi + theta) * j))
    return np.stack(cols, 1)


def fit(y, j, phi, theta, order):
    M = design(j, phi, theta, order)
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    return np.sqrt(np.mean(abs(r) ** 2) / np.mean(abs(y) ** 2)), c


def scan_phi(y, j, order, theta=THETA, n=2400):
    phis = np.linspace(0, 2 * np.pi, n, endpoint=False)
    best = (9.0, None, None)
    for p in phis:
        rel, c = fit(y, j, p, theta, order)
        if rel < best[0]:
            best = (rel, p, c)
    return best, phis


def main():
    j, y = load()
    print(f"数据 j={j[0]:.0f}..{j[-1]:.0f},  omega mod 2pi = {PHI_OM:.4f}\n")

    print("Q1  各阶最优 (phi, 残差):")
    res = {}
    for order in (0, 1, 2, 3):
        (rel, phi, c), _ = scan_phi(y, j, order)
        res[order] = (rel, phi, c)
        print(f"  order={order}: 残差={rel:7.2%}  phi*={phi:.4f}"
              f"  |phi*-omega|={abs(phi - PHI_OM):.4f}")

    # 固定 phi = omega mod 2pi 时的残差随阶下降
    print("\n  固定 phi = omega mod 2pi =", f"{PHI_OM:.4f}")
    for order in (0, 1, 2, 3):
        rel, c = fit(y, j, PHI_OM, THETA, order)
        print(f"  order={order}: 残差={rel:7.2%}")

    order = 1
    rel, phi, c = res[order]
    print(f"\nQ2  次阶系数（order=1, phi*={phi:.4f}）:")
    print(f"  c0 = {c[0]:.6e}    c0_1/j = {c[2]:.6e}   比 |d0/c0| = {abs(c[2])/abs(c[0]):.3f}")
    print(f"  c1 = {c[1]:.6e}    c1_1/j = {c[3]:.6e}   比 |d1/c1| = {abs(c[3])/abs(c[1]):.3f}")
    _f = np.load(os.path.join(OUT, "c1_nextorder.npz"))
    _pred_ratio = float(np.sqrt(abs(complex(_f["det0"])) / abs(complex(_f["detg"]))))
    print(f"  |c1/c0| = {abs(c[1])/abs(c[0]):.4f}   (鞍点前因子预言 "
          f"{_pred_ratio:.6f}  [M6d-37: 原来硬编码 sqrt(11.49/11.41)=1.0035])")

    # Q3 相对相位的鞍点预言
    m0 = np.zeros(cx.N, complex)
    d0 = np.linalg.det(-2.0 * cx.hess_at(m0))
    inv = np.load(os.path.join(OUT, "saddle_inventory.npz"))
    S, ms = inv["S"], inv["m"]
    lev0 = [i for i in range(len(S)) if abs(S[i].real) < 1e-6]
    i1 = [i for i in lev0 if abs(S[i].imag) > 1e-6][0]
    d1 = np.linalg.det(-2.0 * cx.hess_at(np.asarray(ms[i1], complex)))
    print(f"\n  level-0 第二点: Im S = {S[i1].imag:+.4f}, "
          f"det(-H) = {abs(d1):.4f} exp({np.angle(d1):+.4f}i)")
    pred = 0.5 * (np.angle(d0) - np.angle(d1))
    print("\nQ3  相对相位:")
    print(f"  arg det(-H_0) = {np.angle(d0):+.4f},  arg det(-H_1) = {np.angle(d1):+.4f}")
    print(f"  鞍点预言 arg(c1/c0) = {pred:+.4f}  (mod pi)")
    print(f"  拟合     arg(c1/c0) = {np.angle(c[1]/c[0]):+.4f}")
    dd = (np.angle(c[1] / c[0]) - pred)
    print(f"  差 = {dd:+.4f} rad = {dd*180/np.pi:+.1f} deg  "
          f"(mod pi 后 {abs(dd - np.pi*round(dd/np.pi)):.4f})")

    np.savez(os.path.join(OUT, "nextorder_fit.npz"),
             order=order, phi=phi, theta=THETA, coef=c, rel=rel)


if __name__ == "__main__":
    main()
