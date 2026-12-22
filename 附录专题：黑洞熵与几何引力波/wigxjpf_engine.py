# -*- coding: utf-8 -*-
"""
wigxjpf 后端的快速 15j 引擎（不可约 6j 环，口径同 wigner_15j_fast）
================================================================
6j 用 pywigxjpf（C 库，入参 2j 整数），与 sympy wigner_6j 已对拍
（verify_wigxjpf.py，2.2e-16）。归一化 15j_N = √∏(2k+1) × raw。
模块导入即初始化一次，进程内复用。
"""
import os
import numpy as np
import pywigxjpf as wig

MAX_TWO_J = 400                      # 覆盖 j 到 200
wig.wig_table_init(MAX_TWO_J, 9)
wig.wig_temp_init(MAX_TWO_J)

# 4-simplex 拓扑（与 fifteen_j_4simplex 一致）
EDGES = [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
         (2, 5), (3, 4), (3, 5), (4, 5)]


def w6(a, b, c, d, e, f):
    """6j，入参实际 j（0.5 倍数），非法配置返回 0。"""
    try:
        return wig.wig6jj(*[int(round(2 * x)) for x in (a, b, c, d, e, f)])
    except Exception:
        return 0.0


def fast_15j_raw(edge_spins, node_k):
    """6j 环 raw，接线与 wigner_15j_fast.fast_15j_raw 完全一致。"""
    e, k = edge_spins, node_k
    tot = 0.0
    xmax = sum(e[edge] for edge in EDGES)
    for x in (i / 2 for i in range(0, int(2 * xmax) + 1)):
        five = [
            w6(k[1], e[(2, 5)], x, k[5], e[(1, 4)], e[(1, 5)]),
            w6(e[(1, 4)], k[5], x, e[(3, 5)], k[4], e[(4, 5)]),
            w6(k[4], e[(3, 5)], x, k[3], e[(2, 4)], e[(3, 4)]),
            w6(e[(2, 4)], k[3], x, e[(1, 3)], k[2], e[(2, 3)]),
            w6(k[2], e[(1, 3)], x, k[1], e[(2, 5)], e[(1, 2)]),
        ]
        prod = 1.0
        for q in five:
            prod *= q
        tot += (2 * x + 1) * prod
    return tot


def n15(edge_spins, node_k):
    """归一化 15j_N = √∏(2k+1) × raw。"""
    raw = fast_15j_raw(edge_spins, node_k)
    nf = np.sqrt(np.prod([2 * node_k[n] + 1 for n in range(1, 6)]))
    return raw * nf


if __name__ == "__main__":
    import time
    # 对拍 sympy 版 wigner_15j_fast
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "old", os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "wigner_15j_fast.py"))
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)

    for f in (1.0, 2.0):
        edge = {e: f for e in EDGES}
        for K in (0.0, 1.0, 2.0):
            nk = {n: K for n in range(1, 6)}
            t0 = time.perf_counter()
            a = fast_15j_raw(edge, nk)
            dt = (time.perf_counter() - t0) * 1000
            b = old.fast_15j_raw(edge, nk)
            print(f"j={f} K={K}: wigxjpf={a:+.8f} sympy={b:+.8f} "
                  f"差={abs(a-b):.2e} 耗时{dt:.2f}ms")
