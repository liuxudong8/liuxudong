# -*- coding: utf-8 -*-
"""
表驱动精确 15j（免编译器）
==========================
对固定面自旋 j，枚举全部合法 6j 参数（三角条件），用 sympy 一次性算好存
dict；之后 15j 只查表、对内部 x 求和，不碰 sympy。完整遍历节点标签不裁剪，
规避边缘峰裁剪在大 j 漏贡献的问题。
"""
import os
import time
import itertools
import numpy as np
import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))
fast = load("fast", os.path.join(HERE, "wigner_15j_fast.py"))


def _tri_ok(a, b, c):
    return abs(a - b) <= c <= a + b


def _six_args(face_j, K, x):
    e = face_j
    return [
        (K[1], e, x, K[5], e, e),
        (e, K[5], x, e, K[4], e),
        (K[4], e, x, K[3], e, e),
        (e, K[3], x, e, K[2], e),
        (K[2], e, x, K[1], e, e),
    ]


def build_table(face_j, verbose=False):
    """枚举并计算所有合法 6j，返回 dict。"""
    j = int(face_j)
    edge = {e: float(j) for e in fj.EDGES}
    xs = fj.spin_values(sum(edge[e] for e in fj.EDGES))
    need = set()
    for k1, k2, k3, k4, k5 in itertools.product(range(0, 2 * j + 1), repeat=5):
        K = {1: k1, 2: k2, 3: k3, 4: k4, 5: k5}
        for x in xs:
            for t in _six_args(j, K, x):
                if (_tri_ok(t[0], t[1], t[2]) and _tri_ok(t[0], t[5], t[4])
                        and _tri_ok(t[2], t[3], t[4])):
                    need.add(t)
    table = {}
    t0 = time.time()
    for t in need:
        table[t] = fj.s6j(*t)
    if verbose:
        print(f"面 j={j}：合法6j {len(need)} 个，预计算 {time.time()-t0:.1f}s")
    return table


def table_15j(face_j, nk, table):
    """查表 15j（raw 口径），nk 为 dict 节点(1..5)->标签。"""
    j = float(face_j)
    edge = {e: j for e in fj.EDGES}
    K = {n: int(nk[n]) for n in range(1, 6)}
    tot = 0.0
    for x in fj.spin_values(sum(edge[e] for e in fj.EDGES)):
        prod = 1.0
        for t in _six_args(j, K, x):
            q = table.get(t, 0.0)
            prod *= q
            if q == 0.0:
                break
        tot += (2 * x + 1) * prod
    return tot


if __name__ == "__main__":
    print("对拍 sympy fast_15j_raw：")
    for j in (2, 3, 4):
        table = build_table(j, verbose=True)
        edge = {e: float(j) for e in fj.EDGES}
        worst = 0.0
        for K in itertools.product(range(0, 2 * j + 1), repeat=5):
            nk = {n + 1: K[n] for n in range(5)}
            ref = fast.fast_15j_raw(edge, nk)
            mine = table_15j(j, nk, table)
            err = abs(mine - ref) / max(abs(ref), 1e-12)
            worst = max(worst, err)
        print(f"  j={j} 全标签最大相对误差：{worst:.2e}")
