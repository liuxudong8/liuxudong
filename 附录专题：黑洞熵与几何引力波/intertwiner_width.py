# -*- coding: utf-8 -*-
"""
相干 intertwinner 标签分布的峰位置 i* 与峰宽 σ。
为驻相裁剪提供窗口：只对 i* ± nσ 内的节点标签求和。
"""
import os
import numpy as np
import importlib.util


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))
ci = load("ci", os.path.join(HERE, "coherent_intertwiner.py"))
fc = load("fc", os.path.join(HERE, "fast_coherent.py"))


def label_distribution(j, n_list=None):
    """返回标签数组 iv 与系数模数组 w。"""
    if n_list is None:
        n_list = [ci.vec_to_angles(n) for n in ci.tetra_normals()]
    coeff = fc.fast_coefficients([float(j)] * 4, n_list)
    # 配对 (j,j) 只允许整数 intertwinner 标签，半整数项为零、剔除
    keys = sorted(i for i in coeff if abs(i - round(i)) < 1e-9)
    iv = np.array(keys, dtype=float)
    w = np.array([abs(coeff[i]) for i in iv], dtype=float)
    return iv, w, coeff


def peak_and_width(j, n_list=None):
    iv, w, coeff = label_distribution(j, n_list)
    p = int(np.argmax(w))
    i_star = iv[p]
    # 以峰为中心的归一化二阶矩（用权重 w）
    wn = w / np.sum(w)
    mean = np.sum(iv * wn)
    sigma = np.sqrt(np.sum((iv - mean) ** 2 * wn))
    return i_star, sigma, iv, w, coeff


if __name__ == "__main__":
    print(" j |  i*  |  σ   | i*/j | σ/j  | 标签数(±2σ窗口)")
    rows = []
    for j in (2, 4, 6, 8):
        i_star, sigma, iv, w, _ = peak_and_width(j)
        lo = max(0, i_star - 2 * sigma)
        hi = min(2 * j, i_star + 2 * sigma)
        nwin = int(np.sum((iv >= lo) & (iv <= hi)))
        rows.append((j, i_star, sigma))
        print(f" {j:2d} | {i_star:4.1f} | {sigma:4.2f} | "
              f"{i_star/j:4.2f} | {sigma/j:4.2f} | {nwin}")
    js = np.array([r[0] for r in rows], float)
    ixs = np.array([r[1] for r in rows])
    sigs = np.array([r[2] for r in rows])
    # 线性拟合 i* = a j，σ = b j
    a = np.polyfit(js, ixs, 1)[0]
    b = np.polyfit(js, sigs, 1)[0]
    print(f"\n拟合：i* ≈ {a:.3f} j，σ ≈ {b:.3f} j")
