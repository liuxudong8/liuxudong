# -*- coding: utf-8 -*-
"""纯数值 Wigner 小 d 矩阵（整数 j），闭式阶乘公式 + 缓存，替代 sympy。"""
import math
from functools import lru_cache

import numpy as np


def _wigner_d_element(j, m, mp, cb, sb):
    """d^j_{m,mp}(beta)，cb=cos(beta/2), sb=sin(beta/2)。"""
    val = 0.0
    # s 取值需所有阶乘非负
    slo = max(0, m - mp)
    shi = min(j + m, j - mp)
    pref = math.sqrt(
        math.factorial(j + m) * math.factorial(j - m)
        * math.factorial(j + mp) * math.factorial(j - mp))
    for s in range(slo, shi + 1):
        den = (math.factorial(j + m - s) * math.factorial(s)
               * math.factorial(mp - m + s)
               * math.factorial(j - mp - s))
        term = pref / den * cb ** (2 * j + m - mp - 2 * s) \
            * sb ** (mp - m + 2 * s)
        if (mp - m + s) & 1:
            val -= term
        else:
            val += term
    return val


@lru_cache(maxsize=None)
def wigner_d(j, beta):
    """d^j(beta)，磁序升序 m=-j..+j，返回 (2j+1,2j+1)。"""
    j = int(j)
    cb = math.cos(beta / 2.0)
    sb = math.sin(beta / 2.0)
    n = 2 * j + 1
    d = np.zeros((n, n))
    ms = range(-j, j + 1)
    for r, m in enumerate(ms):
        for c, mp in enumerate(ms):
            d[r, c] = _wigner_d_element(j, m, mp, cb, sb)
    return d
