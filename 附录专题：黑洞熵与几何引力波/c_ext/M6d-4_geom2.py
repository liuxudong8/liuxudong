# -*- coding: utf-8 -*-
"""M6d-4 步骤14：解析判定"几何点为何不临界"。

### 引理（纯解析）
对 link (a,b)，f_ab = <psi_ab|G_a^{-1}G_b|psi_ab>，G_a = exp(i m_a.sigma/2)。
   dG_a/dm_a^k = (i/2) sigma_k G_a，  dG_a^{-1}/dm_a^k = -(i/2) G_a^{-1} sigma_k
故
   d log f_ab / d m_a^k = -(i/2) <psi|G_a^{-1} sigma_k G_a A_ab|psi> / f_ab,   A_ab = G_a^{-1}G_b

若 A_ab |psi_ab> = e^{i phi}|psi_ab>（即 |f_ab| = 1），则该项化简为
   -(i/2) <psi|G_a^{-1} sigma_k G_a|psi> = -(i/2) (R_a^{-1} n_ab)_k ,   R_a = SO(3) 部分
于是整个梯度
   grad_a = -(i/2) R_a^{-1} sum_{b != a} n_ab = 0     因为闭合四面体 sum_b n_ab = 0

### 结论（判据）
  m 是临界点  <=  |f_ab| = 1  对全部 10 条 link
（充分，且在有解时基本必要：sum_b c_b n_ab = 0 的核是一维全等系数。）

所以"几何点"= 方程组 |f_ab|^2 = 1 (10 个实方程, 9 个有效未知) 的解，
不一定要写成 m_a = ±alpha n_a 这种"单轴旋转"形式。本脚本解这个方程组。
"""
import itertools
import os

import numpy as np
from scipy.optimize import least_squares

import cx_action as cx

ALPHA = np.arccos(-0.25)
OM = 10 * ALPHA


def fs(m):
    H, _ = cx.link_amplitudes(m)
    return np.array([H[p] for p in cx.PAIRS])


def resid(m):
    return np.abs(fs(m)) ** 2 - 1.0


def report(m, tag):
    f = fs(m)
    S = cx.S(m)
    g = np.abs(cx.grad_W(m)).max()
    print(f"  {tag:22s} Re S={S.real:+9.4f} Im S={S.imag:+9.4f} "
          f"|grad|={g:.2e}  |f|范围=[{np.abs(f).min():.4f},{np.abs(f).max():.4f}]")
    return S, g


def main():
    print(f"omega = {OM:.5f}\n")

    # 0) 验证解析梯度式与 cx.grad_W 一致
    rng = np.random.default_rng(0)
    m = rng.uniform(-1, 1, cx.N) + 1j * rng.uniform(-1, 1, cx.N)
    H, G = cx.link_amplitudes(m)
    ga = np.zeros(cx.N, complex)
    d = cx.split(m)
    for (a, b) in cx.PAIRS:
        psi = cx.PSI[(a, b)]
        A = np.linalg.inv(G[a]) @ G[b]
        for a2 in (a, b):
            if a2 == 0:
                continue
            for k in range(3):
                if a2 == a:
                    num = -0.5j * np.vdot(psi, np.linalg.inv(G[a]) @ cx.PAULI[k]
                                          @ G[b] @ psi)
                else:
                    num = 0.5j * np.vdot(psi, np.linalg.inv(G[a]) @ G[b]
                                         @ cx.PAULI[k] @ psi)
                ga[3 * (a2 - 1) + k] += num / H[(a, b)]
    print("0) 解析梯度式 vs cx.grad_W: 最大差 = "
          f"{np.abs(ga - cx.grad_W(m)).max():.2e}\n")

    # 1) 几何猜测点的 |f| 剖面（为什么它不是临界点）
    print("1) 几何猜测 m_a = ±alpha*n_a 上的 |f_ab| 剖面（应全为 1 才临界）")
    for name, axkey in (("n0", 0), ("sum", None)):
        axes = {}
        for a in cx.NODES:
            nb = [b for b in range(5) if b != a]
            if axkey == 0:
                axes[a] = np.asarray(cx.sa.NORM[a][nb[0]], float)
            else:
                s = sum(np.asarray(cx.sa.NORM[a][b], float) for b in nb)
                axes[a] = s / np.linalg.norm(s)
        m = np.zeros(cx.N)
        for a in cx.FREE:
            m[3 * (a - 1):3 * a] = ALPHA * axes[a]
        f = np.abs(fs(m))
        print(f"   [{name}] |f| = " + " ".join(f"{v:.3f}" for v in f))
        print(f"        偏心率 max|1-|f|| = {np.abs(1-f).max():.3f}")

    # 2) 解 |f|^2 = 1 方程组
    print("\n2) 解 |f_ab| = 1（10 方程 / 9 有效未知）")
    sols = []
    starts = [np.zeros(cx.N)]
    for _ in range(140):
        starts.append(rng.uniform(-3.5, 3.5, cx.N))
    for m0 in starts:
        try:
            r = least_squares(resid, m0, xtol=1e-14, ftol=1e-14, gtol=1e-14,
                              max_nfev=800, bounds=(-12, 12))
        except Exception:
            continue
        if np.abs(r.fun).max() > 1e-9:
            continue
        m = r.x
        key = (round(cx.S(m).real, 3), round(cx.S(m).imag, 2))
        for s in sols:
            if np.abs(cx.S(s) - cx.S(m)).max() < 5e-2:
                break
        else:
            sols.append(m)

    sols.sort(key=lambda s: -abs(cx.S(s).imag))
    print(f"   收敛到 {len(sols)} 个不同解：")
    for k, s in enumerate(sols):
        S, g = report(s, f"#{k}")
        print(f"      Im S/omega = {S.imag/OM:+.5f}   |Im S| - omega = "
              f"{abs(S.imag)-OM:+.5f}")

    hit = [s for s in sols if abs(abs(cx.S(s).imag) - OM) < 0.05]
    print(f"\n   >>> 命中 Im S = ±omega 的解: {len(hit)} 个")
    if hit:
        s = hit[0]
        print(f"   在命中的解处 |grad| = {np.abs(cx.grad_W(s)).max():.2e}")
        print(f"   m 向量（4 个节点）：")
        for a in cx.FREE:
            v = s[3 * (a - 1):3 * a]
            print(f"     a={a}: |m|={np.linalg.norm(v):.5f} "
                  f"({np.linalg.norm(v)/ALPHA:.5f} alpha)  方向={np.round(v/np.linalg.norm(v),4)}")
        np.savez(os.path.join(cx.sa.ROOT, "output", "geom_saddle.npz"), m=s)


if __name__ == "__main__":
    main()
