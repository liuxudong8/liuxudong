# -*- coding: utf-8 -*-
"""lambda^-7 次阶系数（自动 Wick 收缩），裁决 H1/H2。

展开 I/I0 = 1 + r7/lambda + ...
  四次单顶点（塔）:  1/4! sum Q_abcd wick4
  两个三次（8字）:   1/2 * 1/3!^2 sum T_abc T_def wick6
C = H^{-1}（复对称 Gaussian 协方差），wick 自动枚举 perfect matchings。
然后预测 r(j)=1+r7/j，对拍实测 r(j)。
"""
import os
import time

import numpy as np

import su2_action as sa
from derivative import symmetric_tensor

N = 12


def perfect_matchings(legs):
    """递归枚举完美配对，返回配对列表（每元素 ((p,q),...)）。"""
    if not legs:
        return [[]]
    first = legs[0]
    out = []
    for i in range(1, len(legs)):
        pair = (first, legs[i])
        rest = legs[1:i] + legs[i + 1:]
        for m in perfect_matchings(rest):
            out.append([pair] + m)
    return out


def wick(legs, C):
    total = 0.0 + 0j
    for matching in perfect_matchings(legs):
        term = 1.0 + 0j
        for p, q in matching:
            term *= C[p, q]
        total += term
    return total


def main():
    t0 = time.time()
    print("计算高阶导数 ...")
    H = symmetric_tensor(sa.action, np.zeros(N), 2, h=1e-3)
    T = symmetric_tensor(sa.action, np.zeros(N), 3, h=1e-3)
    Q = symmetric_tensor(sa.action, np.zeros(N), 4, h=1e-3)
    print(f"  导数完成，用时 {time.time()-t0:.1f}s")

    C = np.linalg.inv(H)
    print("C 对称偏差", np.abs(C - C.T).max())

    # 四次塔：3 种配对，Q 全对称下相等
    qterm = np.einsum("abcd,ab,cd->", Q, C, C)
    tower = 3.0 * qterm / 24.0

    # 两个三次：A 全跨连 6 种；B 自收缩+跨连 9 种
    aterm = np.einsum("abc,def,ad,be,cf->", T, T, C, C, C)
    bterm = np.einsum("abc,def,ab,de,cf->", T, T, C, C, C)
    fig8 = 0.5 / 36.0 * (6.0 * aterm + 9.0 * bterm)

    # 小维度校验自动 wick 与 einsum 计数（4 腿）
    w4 = wick([0, 1, 2, 3], C)
    assert abs(w4 - (C[0, 1] * C[2, 3] + C[0, 2] * C[1, 3]
                     + C[0, 3] * C[1, 2])) < 1e-12

    r7 = tower + fig8
    print(f"\n四次塔 = {tower:+.5f}")
    print(f"8字   = {fig8:+.5f}")
    print(f"r7 (lambda^-7 系数) = {r7:+.5f}")

    # 对拍实测
    data = np.load(
        os.path.join(sa.ROOT, "output", "dense_lambda_run.npz"))
    K = 9.35211e-4
    om = 10 * np.arccos(-.25)
    ph = .324306
    js = np.array(data["js"], float)
    an = K * np.cos(om * js + ph)
    r_meas = data["re"] * js ** 6 / an
    print("\n j  实测r   完整复数预测  1+Re(r7)/j")
    for i, j in enumerate(js):
        if j >= 10:
            j = int(j)
            L = K * np.exp(1j * (om * j + ph))          # leading 复数
            full = L * (1 + r7 / j)                     # 含次阶（已 j^6 归一）
            r_full = full.real / an[i]
            r_simple = 1 + r7.real / j
            print(f"{j:2d}  {r_meas[i]:.3f}    {r_full:.3f}       "
                  f"{r_simple:.3f}")


if __name__ == "__main__":
    main()
