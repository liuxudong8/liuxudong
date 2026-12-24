# -*- coding: utf-8 -*-
"""M6d-4 步骤16：最终频次判决（S 单位 vs W 单位）。

几何点处 Σ_links φ_ab = 10 arccos(1/4) = 10π - omega  ≡ -omega (mod 2π)
  → 单条 link 相位和恰好等于 Regge 相位；
  → 若指数是 Σφ（即 W），振幅相位 = -omega*j；若是 2Σφ（即 S=2W），则为 -2omega*j。
15j 的真实渐近是 omega，故只需看数据要哪一个。

本脚本：模型 c0 + c1 e^{i f j} + (1/j)(d0 + d1 e^{i f j})，f 全扫。
  f = 0.6148  ↔ W 单位（Im S/2）
  f = 1.2296  ↔ S 单位（Im S）
"""
import numpy as np

import cx_action as cx
import os

ALPHA = np.arccos(-0.25)
OM = 10 * ALPHA
F_W = OM % (2 * np.pi)          # 5.6684 : Im S(11.3368)/2 的主值
F_W2 = 2 * np.pi - F_W          # 0.6148 : Im S(1.2296)/2
F_S = 2 * F_W2                  # 1.2296


def load():
    d = np.load(os.path.join(cx.sa.ROOT, "output", "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
    return j, A * j ** 6


def fit(y, j, f, order):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        cols.append(w)                                   # 常数模
        cols.append(w * np.exp(1j * f * j))              # 振荡模
    M = np.stack(cols, 1)
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    return np.sqrt(np.mean(abs(r) ** 2) / np.mean(abs(y) ** 2)), c


def main():
    j, y = load()
    print(f"omega={OM:.5f}  f_W={F_W:.4f} (W 单位)  f_S={F_S:.4f} (S 单位)\n")

    for order in (0, 1, 2):
        best = (9, None, None)
        for f in np.linspace(0.05, 2 * np.pi - 0.05, 3000):
            rel, c = fit(y, j, f, order)
            if rel < best[0]:
                best = (rel, f, c)
        print(f"order={order}: 最优 f={best[1]:.4f}  残差={best[0]:.3%}   "
              f"|c_osc/c_const|={abs(best[2][1])/abs(best[2][0]):.4f}")

    print("\n固定频率的残差：")
    for name, f in (("f_W = 0.6148", F_W), ("f_S = 1.2296", F_S),
                    ("f = 0 (纯常数)", 0.0)):
        for order in (0, 1, 2):
            rel, c = fit(y, j, f, order)
            print(f"  {name:16s} order={order}: {rel:7.3%}"
                  + (f"   |osc/const|={abs(c[1])/abs(c[0]):.4f}" if f > 1e-9 else ""))

    rel, c = fit(y, j, F_W, 1)
    print(f"\nf_W 且 order=1 的系数：")
    print(f"  c_const = {c[0]:.6e}   c_osc = {c[1]:.6e}")
    print(f"  |c_osc/c_const| = {abs(c[1])/abs(c[0]):.4f}  (鞍点前因子预言 "
          f"{np.sqrt(11.49/11.466):.4f})")
    print(f"  arg(c_osc/c_const) = {np.angle(c[1]/c[0]):+.4f}")

    # 逐点残差
    M = np.stack([np.ones_like(j), np.exp(1j * F_W * j),
                  j ** -1, j ** -1 * np.exp(1j * F_W * j)], 1)
    r = y - M @ c
    print("\n  逐点 |r|/|y|: " + " ".join(f"{abs(r[k])/abs(y[k]):5.1%}"
                                          for k in range(len(j))))


if __name__ == "__main__":
    main()
