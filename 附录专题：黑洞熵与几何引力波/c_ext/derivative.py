# -*- coding: utf-8 -*-
"""通用对称张量导数（有限差分），支持重复轴。

一维中心差分模板（系数，偏移以 h 为单位），按轴计数做张量积：
  1 阶 {−1:−1/2, +1:+1/2}
  2 阶 {−1:+1, 0:−2, +1:+1}
  3 阶 {−2:+1/2, −1:−1, +1:+1, +2:−1/2}
返回全对称张量（所有轴排列填充）。
"""
import itertools

import numpy as np

TPL = {
    1: {-1: -0.5, 1: 0.5},
    2: {-1: 1.0, 0: -2.0, 1: 1.0},
    3: {-2: 0.5, -1: -1.0, 1: 1.0, 2: -0.5},
    4: {-2: 1.0, -1: -4.0, 0: 6.0, 1: -4.0, 2: 1.0},
}


def symmetric_tensor(f, x, order, h=1e-3, n_dim=12):
    """枚举 combinations_with_replacement，算独立分量，填充全排列。"""
    tensor = np.zeros((n_dim,) * order, complex)
    x = np.asarray(x, float)
    for inds in itertools.combinations_with_replacement(range(n_dim), order):
        counts = {}
        for ax in inds:
            counts[ax] = counts.get(ax, 0) + 1
        per_axis = []
        for ax, c in counts.items():
            per_axis.append([(ax, off, w) for off, w in TPL[c].items()])
        val = 0.0 + 0j
        for choice in itertools.product(*per_axis):
            offset = np.zeros(n_dim)
            weight = 1.0
            for ax, off, w in choice:
                offset[ax] = off * h
                weight *= w
            val += weight * f(x + offset)
        val /= h ** order
        for perm in set(itertools.permutations(inds)):
            tensor[perm] = val
    return tensor


if __name__ == "__main__":
    import su2_action as sa

    for h in (1e-2, 1e-3, 1e-4):
        H2 = symmetric_tensor(sa.action, np.zeros(12), 2, h=h)
        H_ref = sa.num_hessian(sa.action, np.zeros(12), h=2e-5)
        print(f"h={h:.0e}  二阶对拍偏差={np.abs(H2-H_ref).max():.2e}")
