# -*- coding: utf-8 -*-
"""
coeffs_vec —— 相干顶点系数层的向量化版
=====================================================================
原实现（coeffs_fast）对每个 (k,q) 都在 m1×m2 上四重循环，规模 (2j+1)^5，其中
**m1+m2=q 之外的全部项恒为 0**（CG 的磁量子数守恒）。改写成：

    left[k,q]  = sum_{m1} CG(j,m1,j,q-m1|k,q) A0[m1] A1[q-m1]
    right[k,q] = sum_{m3} CG(j,m3,j,-q-m3|k,-q) A2[m3] A3[-q-m3]
    c[k] = sum_q (-1)^{[k-q]} left*right / sqrt(2k+1)

即"乘积态 -> 耦合态"的酉变换，每个 k 一次 einsum。CG 只取 (2j+1)^3 个非零元
（原来要扫 (2j+1)^5）。W 矩阵只依赖 (j,k)，五个节点共用。
半整数 k 的系数严格为 0（宇称），故 k 只取整数 0..2j —— 与实测一致。
"""
import numpy as np
import fifteen_j_4simplex as fj

_WC = {}


def W_matrices(face_j):
    """{k: (qv, W)}，W[q_idx, m_idx] = CG(j, m, j, q-m | k, q)。按 j 缓存。"""
    j = float(face_j)
    if j in _WC:
        return _WC[j]
    n = int(round(2 * j)) + 1                      # 2j+1 个整数 m
    mm = np.arange(-j, j + 1)
    out = {}
    for k in range(0, int(round(2 * j)) + 1):
        qv = np.arange(-k, k + 1, dtype=float)
        W = np.zeros((len(qv), n))
        for iq, q in enumerate(qv):
            for im, m1 in enumerate(mm):
                m2 = q - m1
                if abs(m2) <= j:
                    W[iq, im] = fj.cg(j, m1, j, m2, float(k), q)
        out[k] = (qv, W)
    _WC[j] = (mm, out)
    return _WC[j]


def coeffs_vec(face_j, amps, jl=None, nl=None):
    """与 fast_vertex.coeffs_fast 同接口，返回五个 {k: c} 字典。"""
    j = float(face_j)
    mm, tabs = W_matrices(j)
    n = len(mm)
    idx_m = np.arange(n)
    out = []
    for node in range(5):
        A = [np.asarray(amps[node][i], dtype=complex) for i in range(4)]
        co = {}
        for k, (qv, W) in tabs.items():
            # left: m2 = q - m1
            i2 = (qv[:, None] - mm[None, :])
            ok2 = np.abs(i2) <= j
            i2c = np.where(ok2, i2 + j, 0).astype(np.int64)
            B = np.where(ok2, A[0][None, :] * A[1][i2c], 0.0 + 0.0j)
            left = np.einsum("qm,qm->q", W, B)
            # right: m4 = -q - m3，用 W 的 q'=-q 行
            i4 = (-qv[:, None] - mm[None, :])
            ok4 = np.abs(i4) <= j
            i4c = np.where(ok4, i4 + j, 0).astype(np.int64)
            B2 = np.where(ok4, A[2][None, :] * A[3][i4c], 0.0 + 0.0j)
            right = np.einsum("qm,qm->q", W[::-1], B2)
            sg = np.where((np.round(k - qv).astype(int) % 2) == 0, 1.0, -1.0)
            co[float(k)] = complex(np.dot(sg * left, right) / np.sqrt(2 * k + 1))
        out.append(co)
    return out


def amplitude_vec(face_j):
    import time, fast_vertex as fv, pentagon_15j as pg
    t0 = time.perf_counter()
    amps, jl, nl = fv.node_amps(float(face_j))
    co = coeffs_vec(float(face_j), amps, jl, nl)
    tc = time.perf_counter() - t0
    t1 = time.perf_counter()
    A, sizes = pg.pentagon_sum(co, float(face_j))
    tp = time.perf_counter() - t1
    return A, co, sizes, tc, tp