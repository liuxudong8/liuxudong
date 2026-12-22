# -*- coding: utf-8 -*-
"""全数值相干系数：缓存 d + wig3jj 数值 CG，彻底去除 sympy。"""
import os
import sys
import importlib.util

import numpy as np
import pywigxjpf as wig

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wigner_d_num as wn

ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

wig.wig_table_init(400, 9)
wig.wig_temp_init(400)


def load(name, fname):
    s = importlib.util.spec_from_file_location(
        name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


fj = load("fj", os.path.join(ROOT, "fifteen_j_4simplex.py"))


def cg_num(j1, m1, j2, m2, J, M):
    """数值 CG（wig3jj），对 sympy 1.7e-16。"""
    if M != m1 + m2 or J < abs(j1 - j2) or J > j1 + j2 or abs(M) > J:
        return 0.0
    v = wig.wig3jj(round(2 * j1), round(2 * j2), round(2 * J),
                   round(2 * m1), round(2 * m2), round(-2 * M))
    return (-1) ** round(j1 - j2 + M) * np.sqrt(2 * J + 1) * v


def small_d_desc(j, beta):
    """对齐 ci.small_d（降序 S），缓存。"""
    return wn.wigner_d(int(j), beta)[::-1, ::-1]


def coherent_component(j, n, m):
    """<m|j,n>，与 ci.coherent_component 同口径。"""
    alpha, beta = n
    d = small_d_desc(j, beta)
    row = int(m + j)
    col = int(2 * j)
    return np.exp(-1j * m * alpha) * d[row, col]


def analytic_coefficients_num(j_list, n_list):
    """全数值版 ci.analytic_coefficients。"""
    coeffs = {}
    for k in fj.spin_values(2 * j_list[0]):
        s = 0.0
        for q in fj.mvals(k):
            left = 0.0
            for m1 in fj.mvals(j_list[0]):
                for m2 in fj.mvals(j_list[1]):
                    c12 = cg_num(j_list[0], m1, j_list[1], m2, k, q)
                    if c12:
                        left += c12 * coherent_component(
                            j_list[0], n_list[0], m1) \
                            * coherent_component(j_list[1], n_list[1], m2)
            right = 0.0
            for m3 in fj.mvals(j_list[2]):
                for m4 in fj.mvals(j_list[3]):
                    c34 = cg_num(j_list[2], m3, j_list[3], m4, k, -q)
                    if c34:
                        right += c34 * coherent_component(
                            j_list[2], n_list[2], m3) \
                            * coherent_component(j_list[3], n_list[3], m4)
            s += (-1) ** (k - q) * left * right
        coeffs[k] = s / np.sqrt(2 * k + 1)
    return coeffs
