# -*- coding: utf-8 -*-
"""
pentagon_15j —— 用五边形结构把 15j 的 5 重求和降到 O(X L^3)
=====================================================================
为什么能降：本例 4-simplex 的 10 条边自旋**全等**（都 = j），于是五个 6j 都长成

    6j(k_a, j, x ; k_b, j, j)  ==  G(k_a, k_b, x)

（已数值验证：1000 组抽样里 0 个不一致；且 G 在 a<->b 下严格不变，max=0.0e+00）
故

    15j_raw(k1..k5) = sum_x (2x+1) G(k1,k5,x)G(k5,k4,x)G(k4,k3,x)G(k3,k2,x)G(k2,k1,x)

而相干顶点

    A = sum_{k1..k5} prod_a c_a[k_a] sqrt(prod_a(2k_a+1)) * 15j_raw
      = sum_x (2x+1) tr( C1 P C5 P C4 P C3 P C2 P ),   C_a = diag(c_a[k] sqrt(2k+1))

即每次 x 只要 5 次矩阵乘 + 1 个迹：O(X L^3) 取代 O(L^5 X)。裂纹在于
"边自旋全等"——若以后做非等边（一般 15j），这条不成立，必须回到逐组合求和。

x 只取整数：6j(k, j, x; ...) 要求 k+j+x 为整数，半整数 x 严格给 0（已验证）。
x 上限 3j：k_a + j <= 3j。
"""
import numpy as np

from wigxjpf_engine import w6


def x_grid(face_j):
    return np.arange(0, 3 * int(round(face_j)) + 1, dtype=float)


def build_G(face_j, labels):
    """G[x, a, b] = 6j(labels[a], j, x; labels[b], j, j)。"""
    j = float(face_j)
    xs = x_grid(j)
    L = len(labels)
    G = np.zeros((len(xs), L, L))
    for xi, x in enumerate(xs):
        blk = G[xi]
        for ia, a in enumerate(labels):
            for ib in range(ia, L):
                v = w6(a, j, x, labels[ib], j, j)
                blk[ia, ib] = v
                blk[ib, ia] = v
    return xs, G


def pentagon_sum(coeffs, face_j, labels=None, floor=1e-12):
    """A = sum_x (2x+1) tr(C1 P C5 P C4 P C3 P C2 P)。

    各节点的标签集可能不同（j 小时某些 k 的系数恰为 0），故取**并集**做公共
    指标网格，缺项系数按 0 填——与"跳过硬零标签"逐项等价。
    """
    if labels is None:
        labels = []
        for c in coeffs:
            labels.append(sorted(k for k in c if abs(c[k]) > floor))
    labs = sorted(set().union(*[set(x) for x in labels]))
    xs, G = build_G(face_j, labs)
    C = []
    for a in range(5):
        d = np.array([coeffs[a].get(k, 0.0) * np.sqrt(2.0 * k + 1.0) for k in labs],
                     dtype=complex)
        C.append(np.diag(d))
    tot = 0.0 + 0.0j
    for xi in range(len(xs)):
        P = G[xi]
        M = C[0] @ P @ C[4] @ P @ C[3] @ P @ C[2] @ P @ C[1] @ P
        tot += (2.0 * xs[xi] + 1.0) * np.trace(M)
    return tot, [len(x) for x in labels]

def amplitude_pentagon(face_j, engine_coeffs="fast"):
    """一步到位：系数（float 快路径）+ 五边形求和。"""
    import time
    import fast_vertex as fv
    t0 = time.perf_counter()
    amps, jl, nl = fv.node_amps(float(face_j))
    co = fv.coeffs_fast(float(face_j), amps, jl, nl)
    tc = time.perf_counter() - t0
    t1 = time.perf_counter()
    A, sizes = pentagon_sum(co, float(face_j))
    tp = time.perf_counter() - t1
    n = int(np.prod(sizes))
    return A, n, sizes, tc, tp


if __name__ == "__main__":
    import sys
    js = [int(x) for x in (sys.argv[1:] or ["1", "2", "3"])]
    for j in js:
        A, n, sizes, tc, tp = amplitude_pentagon(j)
        print(f"j={j}: |A|={abs(A):.12e} arg={np.angle(A):+.6f} "
              f"组合 {n} 标签 {sizes} 系数 {tc:.2f}s 五边形 {tp:.3f}s")