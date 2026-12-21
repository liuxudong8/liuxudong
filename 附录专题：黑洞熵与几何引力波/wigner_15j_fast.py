# -*- coding: utf-8 -*-
"""
高效 15j：6j 环求和（不构造大张量），与 sl2cfoam 第一型同思路。
在小配置上与 M6c 已验证的 vertex_einsum 对拍，确定归一化口径。
"""
import numpy as np
import importlib.util
import os


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fifteen_j", os.path.join(HERE, "fifteen_j_4simplex.py"))


def fast_15j_raw(edge_spins, node_k):
    """6j 环（raw 口径），接线与 sl2cfoam 第一型一致。"""
    e, k = edge_spins, node_k
    tot = 0.0
    for x in fj.spin_values(sum(e[edge] for edge in fj.EDGES)):
        five = [
            fj.s6j(k[1], e[(2, 5)], x, k[5], e[(1, 4)], e[(1, 5)]),
            fj.s6j(e[(1, 4)], k[5], x, e[(3, 5)], k[4], e[(4, 5)]),
            fj.s6j(k[4], e[(3, 5)], x, k[3], e[(2, 4)], e[(3, 4)]),
            fj.s6j(e[(2, 4)], k[3], x, e[(1, 3)], k[2], e[(2, 3)]),
            fj.s6j(k[2], e[(1, 3)], x, k[1], e[(2, 5)], e[(1, 2)]),
        ]
        prod = 1.0
        for q in five:
            prod *= q
        tot += (2 * x + 1) * prod
    return tot


def fast_15j_N(edge_spins, node_k):
    """归一化 15j_N：用 √Π(2k+1) 与 raw 口径的关系，先在小配置标定。"""
    raw = fast_15j_raw(edge_spins, node_k)
    return raw


if __name__ == "__main__":
    # 在小配置上与 vertex_einsum（15j_N）对拍，求 raw/15j_N 比值
    print(f"{'面j':>4} {'节点标签':>6} {'einsum(15j_N)':>14} {'6j环raw':>14} "
          f"{'raw/N':>10}")
    for f in (1.0,):
        edge = {e: f for e in fj.EDGES}
        for K in (0.0, 1.0, 2.0):
            nk = {n: K for n in range(1, 6)}
            nval = fj.vertex_einsum(edge, nk)
            raw = fast_15j_raw(edge, nk)
            ratio = raw / nval if abs(nval) > 1e-14 else np.nan
            print(f"{f:>4} {K:>6.0f} {nval:>+14.8f} {raw:>+14.8f} "
                  f"{ratio:>10.6f}")
