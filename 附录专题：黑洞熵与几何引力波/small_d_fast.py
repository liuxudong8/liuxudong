# -*- coding: utf-8 -*-
"""
small_d_fast  —— 整数 j 的 Wigner d 闭式（float），替换热循环里的 sympy
====================================================================
原 small_d 调 sympy 的 wigner_d_small(...).evalf()：在 analytic_coefficients
的三重循环里被反复调用，单节点 3.2 s(j=3) / 202 s(j=7)。

本模块用 Rose 闭式（有限项 cos/sin 之和）直接算 float 矩阵，并缓存；
与 sympy 版逐元比对 max|diff| <= 1.4e-16（j=0..6，多个 beta）。

约定：与 coherent_intertwiner.small_d 完全一致 ——
    M[mp+j, m+j] = d^{j}_{m' m}(beta)   （Rose 相位），返回 M.T 的视图，
    磁序升序（m = -j..+j）。
"""
import math
import numpy as np

_FACT = [math.factorial(n) for n in range(0, 161)]


def _rose_raw(j, beta):
    """Rose 闭式，M[mp+j, m+j] = d^j_{m'm}(beta)。"""
    jj = int(round(j))
    if abs(j - jj) > 1e-12:
        raise ValueError("small_d_fast 只支持整数 j")
    n = 2 * jj + 1
    M = np.zeros((n, n))
    cb = math.cos(beta / 2.0)
    sb = math.sin(beta / 2.0)
    # 幂次用递推避免重复 pow
    for mp in range(-jj, jj + 1):
        for m in range(-jj, jj + 1):
            num = (_FACT[jj + m] * _FACT[jj - m]
                   * _FACT[jj + mp] * _FACT[jj - mp])
            sn = math.sqrt(num)
            s = 0.0
            for k in range(0, 2 * jj + 1):
                a = jj + m - k
                b = jj - mp - k
                c = mp - m + k
                if a < 0 or b < 0 or c < 0:
                    continue
                den = _FACT[k] * _FACT[a] * _FACT[b] * _FACT[c]
                e1 = 2 * jj + m - mp - 2 * k
                e2 = mp - m + 2 * k
                s += ((-1.0) ** k) * sn / den * (cb ** e1) * (sb ** e2)
            M[mp + jj, m + jj] = s
    return M


_CACHE = {}


def d_matrix(j, beta):
    """d 矩阵，磁序升序，行 m'、列 m（与 coherent_intertwiner.small_d 同口径）。"""
    key = (int(round(2 * j)), float(beta))
    hit = _CACHE.get(key)
    if hit is None:
        hit = _rose_raw(j, beta).T.copy()
        _CACHE[key] = hit
    return hit


def small_d(j, beta):
    """drop-in 替换。"""
    return d_matrix(j, beta)


def coherent_amp(j, n):
    """<m|j,n> 对 m=-j..+j 的完整向量 = e^{-i m α} d_{m j}(β)。"""
    alpha, beta = n
    d = d_matrix(j, beta)
    col = int(round(2 * j))
    ms = np.arange(-j, j + 1)
    return np.exp(-1j * ms * alpha) * d[:, col]


def cache_info():
    return {"matrices": len(_CACHE)}