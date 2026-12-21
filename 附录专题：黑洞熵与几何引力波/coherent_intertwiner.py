# -*- coding: utf-8 -*-
"""
LS 相干 intertwinner：构造、群平均、在标准 intertwinner 基下的展开系数。
====================================================================

单个 LS 相干态（自旋 j，指向单位向量 n=(α,β)）：
    |j,n⟩ = Σ_m D^{(j)}_{m j}(α,β,0) |j,m⟩,
    D^{(j)}_{m j} = e^{-imα} d^{(j)}_{m j}(β).

4 价相干 intertwinner = 群平均（Haar 积分，投影到总自旋 0 子空间）：
    ||j_i,n_i⟩ = ∫ dg ⊗_{i=1}^4 D^{(j_i)}(g)|j_i,n_i⟩
               = Σ_k c(k) |k⟩,
其中 |k⟩ 是配对 (12)(34) 的标准归一化 intertwinner，c(k) 为展开系数。
"""
import numpy as np
from sympy.physics.wigner import wigner_d_small
import importlib.util
import os


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
fj = load("fj", os.path.join(HERE, "fifteen_j_4simplex.py"))


def vec_to_angles(n):
    """单位向量 n=(nx,ny,nz) -> (alpha,beta)。"""
    nx, ny, nz = n
    beta = np.arccos(np.clip(nz, -1, 1))
    alpha = np.arctan2(ny, nx)
    return alpha, beta


def tetra_normals():
    """规则四面体 4 个单位法向（和=0，满足闭合）。"""
    return [np.array([1, 1, 1]) / np.sqrt(3),
            np.array([1, -1, -1]) / np.sqrt(3),
            np.array([-1, 1, -1]) / np.sqrt(3),
            np.array([-1, -1, 1]) / np.sqrt(3)]


def small_d(j, beta):
    """标准 Wigner d^{(j)}(β)，磁序升序（m=-j..+j）。

    sympy wigner_d_small 给的是 d(β)^T（=d(-β)）且磁序降序，故转置后
    反转两轴。仅支持整数 j。
    """
    m = np.array(wigner_d_small(int(j), beta).evalf().tolist(), dtype=float)
    m = m.T                       # d(β)，磁序仍降序
    return m[::-1, ::-1]          # 反转成升序


def ls_coherent(j, n):
    """LS 相干态向量（磁基），n=(alpha,beta)。"""
    alpha, beta = n
    d = small_d(j, beta)
    # 列索引 j（最高权），行索引 m
    col = int(2 * j)
    ms = np.arange(-j, j + 1)
    return np.exp(-1j * ms * alpha) * d[:, col]


def coherent_state_tensor(j_list, n_list):
    """4 个相干态的张量积（复向量）。"""
    vecs = [ls_coherent(j, n) for j, n in zip(j_list, n_list)]
    t = vecs[0]
    for v in vecs[1:]:
        t = np.multiply.outer(t, v)
    return t


def group_average(j_list, n_list, n_alpha=12, n_beta=10, n_gamma=12):
    """数值 Haar 积分（SU(2)），返回 singlet 子空间中的张量。"""
    dims = [int(2 * j + 1) for j in j_list]
    result = np.zeros(dims, dtype=complex)
    alphas = np.linspace(0, 2 * np.pi, n_alpha, endpoint=False)
    gammas = np.linspace(0, 2 * np.pi, n_gamma, endpoint=False)
    cos_b = np.linspace(-1, 1, n_beta)
    betas = np.arccos(cos_b)
    c0 = coherent_state_tensor(j_list, n_list)
    for beta in betas:
        ds = [small_d(j, beta) for j in j_list]
        for alpha in alphas:
            for gamma in gammas:
                # D^{(j)}(α,β,γ) = e^{-imα} d(β) e^{-im'γ}
                Ds = []
                for j, d in zip(j_list, ds):
                    ms = np.arange(-j, j + 1)
                    ph_a = np.exp(-1j * ms * alpha)[:, None]
                    ph_g = np.exp(-1j * ms * gamma)[None, :]
                    Ds.append(ph_a * d * ph_g)
                # 作用 D⊗D⊗D⊗D 到 c0
                acted = np.einsum("ae,bf,cg,dh,efgh->abcd", *Ds, c0)
                # 整数自旋、γ∈[0,2π]：SO(3) Haar 归一化 1/8π²
                weight = (1.0 / (8 * np.pi**2)) * (2 * np.pi / n_alpha) * \
                         (2.0 / n_beta) * (2 * np.pi / n_gamma)
                result += acted * weight
    return result


def coherent_component(j, n, m):
    """<m|j,n⟩ = D^{(j)}_{m j}(α,β,0) = e^{-imα} d_{m j}(β)。"""
    alpha, beta = n
    d = small_d(j, beta)
    row = int(m + j)
    col = int(2 * j)          # m'=j，升序最后一列
    return np.exp(-1j * m * alpha) * d[row, col]


def analytic_coefficients(j_list, n_list):
    """解析展开系数 c(k)：CG 与相干态分量收缩，无需数值群平均。"""
    coeffs = {}
    for k in fj.spin_values(2 * j_list[0]):
        s = 0.0
        for q in fj.mvals(k):
            # 左对 (1,2)->k,q
            left = 0.0
            for m1 in fj.mvals(j_list[0]):
                for m2 in fj.mvals(j_list[1]):
                    c12 = fj.cg(j_list[0], m1, j_list[1], m2, k, q)
                    if c12:
                        left += c12 * coherent_component(j_list[0], n_list[0], m1) \
                                * coherent_component(j_list[1], n_list[1], m2)
            # 右对 (3,4)->k,-q
            right = 0.0
            for m3 in fj.mvals(j_list[2]):
                for m4 in fj.mvals(j_list[3]):
                    c34 = fj.cg(j_list[2], m3, j_list[3], m4, k, -q)
                    if c34:
                        right += c34 * coherent_component(j_list[2], n_list[2], m3) \
                                 * coherent_component(j_list[3], n_list[3], m4)
            s += (-1) ** (k - q) * left * right
        coeffs[k] = s / np.sqrt(2 * k + 1)
    return coeffs


def expansion_coefficients(j_list, n_list, **kw):
    """相干 intertwinner 在标准 intertwinner 基 |k⟩ 的解析系数 c(k)。"""
    return analytic_coefficients(j_list, n_list), None


if __name__ == "__main__":
    # 4 个 j=1，法向为规则四面体法向（闭合 Σ n=0）
    j_list = [1.0, 1.0, 1.0, 1.0]
    n_list = [vec_to_angles(n) for n in tetra_normals()]
    coeffs, _ = expansion_coefficients(j_list, n_list)
    print("j=1，规则四面体法向，相干 intertwinner 解析系数 c(k)：")
    for k, c in coeffs.items():
        print(f"  k={k:.0f}: {c:+.6f}")
    # 系数向量范数（相干 intertwinner 范数）
    cn = np.array([c for c in coeffs.values()])
    print(f"系数向量范数：{np.linalg.norm(cn):.6f}")
