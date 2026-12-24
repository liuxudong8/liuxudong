# -*- coding: utf-8 -*-
"""M6d-4 步骤13：几何（Regge）鞍点到底是不是 S 的临界点？

账目矛盾：数据在 level 0 上带 omega 相位，而 omega 只出现在 level -4.0547 的类上。
嫌疑：几何指向 m_a = ±alpha * nhat_a（alpha = arccos(-1/4)）的那个点，
在本作用量里 |grad| = 0.72~1.5，不是临界点 —— 若它本该是（Re S = 0, Im S = ±omega），
则它不是"漏掉的次级 saddle"，而是"根本没被当临界点找过"的 leading 项。

做法：不只查 |grad|，直接用牛顿从这些几何猜测往下推，看落到哪个类。
同时换几种轴向/符号/整体旋转的取法（几何点的规范不唯一）。
"""
import itertools
import os

import numpy as np

import cx_action as cx

ALPHA = np.arccos(-0.25)


def guesses():
    """几何猜测的各种规范取法。"""
    out = []
    # 轴向候选：每节点第一条法向 / 节点质心方向 / 坐标轴
    axes = {}
    for a in cx.NODES:
        nb = [b for b in range(5) if b != a]
        axes.setdefault("n0", {})[a] = np.asarray(cx.sa.NORM[a][nb[0]], float)
        m = sum(np.asarray(cx.sa.NORM[a][b], float) for b in nb)
        axes.setdefault("sum", {})[a] = m / np.linalg.norm(m)
    for name, ax in axes.items():
        for signs in itertools.product((1, -1), repeat=4):
            m = np.zeros(cx.N)
            for k, a in enumerate(cx.FREE):
                m[3 * (a - 1):3 * a] = signs[k] * ALPHA * ax[a]
            out.append((f"{name}{''.join('+' if s > 0 else '-' for s in signs)}", m))
    return out


def main():
    print(f"alpha = {ALPHA:.5f},  omega = 10 alpha = {10*ALPHA:.5f}\n")
    print("几何猜测点本身的 |grad| 与 S:")
    gs = guesses()
    best = None
    for (name, m) in gs:
        gm = np.abs(cx.grad_W(m)).max()
        if best is None or gm < best[0]:
            best = (gm, name)
    print(f"  最小 |grad| = {best[0]:.4f}  ({best[1]})\n")

    print("从这些猜测出发做牛顿：")
    seen = {}
    for (name, m) in gs:
        mm, ok, res = cx.newton(m, tol=1e-11, maxit=200, bound=9.0)
        if not ok:
            continue
        S = cx.S(mm)
        key = (round(S.real, 3), round(S.imag, 3))
        seen.setdefault(key, []).append(name)
    for (L, I), names in sorted(seen.items(), key=lambda kv: -kv[0][0]):
        f = I / (2 * np.pi)
        f -= round(f)
        print(f"  Re S={L:+8.3f}  Im S={I:+9.3f}  f={f:+.4f}   来自 {len(names)} 个猜测"
              f"  例: {names[0]}")
    print(f"\n  不同落点: {len(seen)}")
    print(f"  是否出现 Im S = ±omega = ±{10*ALPHA:.3f}: "
          f"{any(abs(abs(I) - 10*ALPHA) < 0.05 for (_, I) in seen)}")


if __name__ == "__main__":
    main()
