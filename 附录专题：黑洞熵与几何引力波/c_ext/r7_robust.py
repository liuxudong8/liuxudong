# -*- coding: utf-8 -*-
"""r7 对有限差分步长的稳健性检查。"""
import numpy as np

import su2_action as sa
from derivative import symmetric_tensor

N = 12
for h in (1e-2, 1e-3, 1e-4):
    H = symmetric_tensor(sa.action, np.zeros(N), 2, h=h)
    T = symmetric_tensor(sa.action, np.zeros(N), 3, h=h)
    Q = symmetric_tensor(sa.action, np.zeros(N), 4, h=h)
    C = np.linalg.inv(H)
    qterm = np.einsum("abcd,ab,cd->", Q, C, C)
    tower = 3.0 * qterm / 24.0
    aterm = np.einsum("abc,def,ad,be,cf->", T, T, C, C, C)
    bterm = np.einsum("abc,def,ab,de,cf->", T, T, C, C, C)
    fig8 = 0.5 / 36.0 * (6.0 * aterm + 9.0 * bterm)
    r7 = tower + fig8
    print(f"h={h:.0e}  r7={r7.real:+.5f}{r7.imag:+.5f}j")
