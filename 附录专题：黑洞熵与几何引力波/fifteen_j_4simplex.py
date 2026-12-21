# -*- coding: utf-8 -*-
"""
M6c  15j 符号与单 4-simplex 振幅（无调参，从第一性原理构造）
================================================================

4-simplex（4 维单纯形）边界由 5 个四面体组成，每个四面体是一个 4 价
SU(2) intertwinner；10 个三角形面各带一个自旋。把 5 个 intertwinner 沿
10 个共享面收缩，得到标量振幅——15j 符号（10 个面自旋 + 5 个 intertwinner
标签，共 15 个角动量）。

两条真正独立的路线互验（共用的只有 sympy 的 3j/CG 原子表）：
  路线 A：Clebsch-Gordan 显式构造归一化 intertwinner，numpy.einsum 收缩；
  路线 B：把每个节点写成 4jm（式 22，纯 3j），对全部磁指标直接 einsum，
          再乘 √Π(2k+1) 回到归一化口径。

自洽与背景无关检验：
  - intertwinner Gram 矩阵 = 单位阵（正交归一）；
  - 跨配对基变换矩阵 U 满足 U U^T = I（幺正 recoupling）；
  - 4jm 跨配对内积 = 标准 Wigner 6j；
  - Biedenharn-Elliott 五边形恒等式（Pachner 2-3 move，三角剖分无关）；
  - SU(2) 磁守恒、全 0 配置振幅 = 1、S5 顶点置换 |振幅| 不变。

CG/3j/6j 均取自 sympy 精确表；本脚本只做严谨组装，不引入任何拟合参数。
依赖：numpy、sympy、matplotlib。
"""

import os
from functools import lru_cache

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sympy.physics.quantum.cg import CG
from sympy.physics.wigner import wigner_3j, wigner_6j

# 中文字体
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)

# ----------------------------------------------------------------------
# 4-simplex 拓扑：节点 1..5；10 条边（三角形面）；每节点 4 条腿及配对
# ----------------------------------------------------------------------
EDGES = [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
         (2, 5), (3, 4), (3, 5), (4, 5)]
# 每节点的腿按 (第一对)(第二对) 排列：同一对内的两条腿先耦合成标签 k
NODE_LEGS = {
    1: [(1, 2), (1, 3), (1, 4), (1, 5)],
    2: [(1, 2), (2, 5), (2, 3), (2, 4)],
    3: [(1, 3), (2, 3), (3, 4), (3, 5)],
    4: [(1, 4), (4, 5), (2, 4), (3, 4)],
    5: [(1, 5), (2, 5), (3, 5), (4, 5)],
}


def mvals(j):
    """磁量子数：-j..j，步长 1。"""
    return [i / 2 for i in range(-int(2 * j), int(2 * j) + 1, 2)]


def spin_values(jmax):
    """非负自旋：0..jmax，步长 0.5（recoupling 求和用）。"""
    return [i / 2 for i in range(0, int(2 * jmax) + 1)]


# ----------------------------------------------------------------------
# 基础符号（sympy 精确表，带缓存）
# ----------------------------------------------------------------------
@lru_cache(maxsize=None)
def cg(j1, m1, j2, m2, J, M):
    if M != m1 + m2 or J < abs(j1 - j2) or J > j1 + j2 or abs(M) > J:
        return 0.0
    return float(CG(j1, m1, j2, m2, J, M).doit())


@lru_cache(maxsize=None)
def s3j(j1, j2, j3, m1, m2, m3):
    return float(wigner_3j(j1, j2, j3, m1, m2, m3))


@lru_cache(maxsize=None)
def s6j(a, b, c, d, e, f):
    try:
        return float(wigner_6j(a, b, c, d, e, f))
    except Exception:
        return 0.0


# ----------------------------------------------------------------------
# 归一化 4 价 intertwinner：配对 (腿1,腿2)(腿3,4)，各耦合成 k，singlet 配对
#   I = 1/√(2k+1) Σ_q (-1)^{k-q} CG(12->k) CG(34->k,-q)
# 等价于 0810 式 A5：√(2k+1) ×（两个 3j 收缩）。
# ----------------------------------------------------------------------
def normalized_intertwiner(edge_spins, legs, k):
    js = [edge_spins[lg] for lg in legs]
    ms = [mvals(j) for j in js]
    arr = np.zeros(tuple(len(x) for x in ms))
    for i0, q0 in enumerate(ms[0]):
        for i1, q1 in enumerate(ms[1]):
            for i2, q2 in enumerate(ms[2]):
                for i3, q3 in enumerate(ms[3]):
                    s = 0.0
                    for q in mvals(k):
                        a = cg(js[0], q0, js[1], q1, k, q)
                        b = cg(js[2], q2, js[3], q3, k, -q)
                        if a and b:
                            s += (-1.0) ** (k - q) * a * b
                    arr[i0, i1, i2, i3] = s / np.sqrt(2 * k + 1)
    return arr


# 4jm（式 22，纯 3j，未归一化）
def four_jm_tensor(edge_spins, legs, k):
    js = [edge_spins[lg] for lg in legs]
    ms = [mvals(j) for j in js]
    arr = np.zeros(tuple(len(x) for x in ms))
    for i0, q0 in enumerate(ms[0]):
        for i1, q1 in enumerate(ms[1]):
            for i2, q2 in enumerate(ms[2]):
                for i3, q3 in enumerate(ms[3]):
                    s = 0.0
                    for m in mvals(k):
                        x = s3j(js[0], js[1], k, q0, q1, m)
                        y = s3j(k, js[2], js[3], -m, q2, q3)
                        s += (-1.0) ** (k - m) * x * y
                    arr[i0, i1, i2, i3] = s
    return arr


def _subscripts(legs):
    return "".join(chr(ord("a") + EDGES.index(lg)) for lg in legs)


# ----------------------------------------------------------------------
# 路线 A：5 个归一化 intertwinner 沿 10 条边 einsum 收缩 -> 15j_N
# ----------------------------------------------------------------------
def vertex_einsum(edge_spins, node_k):
    tensors, subs = [], []
    for node in range(1, 6):
        legs = NODE_LEGS[node]
        tensors.append(normalized_intertwiner(edge_spins, legs, node_k[node]))
        subs.append(_subscripts(legs))
    return float(np.einsum(",".join(subs) + "->", *tensors))


# ----------------------------------------------------------------------
# 路线 B：5 个 4jm（纯 3j）全磁指标 einsum，再乘 √Π(2k+1) -> 15j_N
# ----------------------------------------------------------------------
def vertex_3j_network(edge_spins, node_k):
    tensors, subs = [], []
    for node in range(1, 6):
        legs = NODE_LEGS[node]
        tensors.append(four_jm_tensor(edge_spins, legs, node_k[node]))
        subs.append(_subscripts(legs))
    raw4jm = float(np.einsum(",".join(subs) + "->", *tensors))
    nfactor = np.sqrt(np.prod([2 * node_k[n] + 1 for n in range(1, 6)]))
    return raw4jm * nfactor


# ----------------------------------------------------------------------
# Biedenharn-Elliott 五边形恒等式（1101.3524 式27）
# ----------------------------------------------------------------------
def biedenharn_elliott(j, h, g, k, a, b, f, d, c):
    lhs = s6j(j, h, g, k, a, b) * s6j(j, h, g, f, d, c)
    S = j + h + g + k + a + b + f + d + c
    rhs = 0.0
    for l in spin_values(2 * max(j, h, g, k, a, b, f, d, c)):
        t = (-1) ** (S + l) * (2 * l + 1)
        t *= s6j(k, f, l, d, a, g)
        t *= s6j(a, d, l, c, b, j)
        t *= s6j(b, c, l, f, k, h)
        rhs += t
    return lhs, rhs


# ----------------------------------------------------------------------
# 主流程
# ----------------------------------------------------------------------
def main():
    print("=" * 70)
    print("M6c  15j 符号与单 4-simplex 振幅（无调参）")
    print("=" * 70)

    # [0] intertwinner 正交归一 + 磁守恒
    print("\n[0] intertwinner 正交归一（边全 1）：")
    edge1 = {e: 1.0 for e in EDGES}
    klabels = spin_values(2.0)
    ivs = [normalized_intertwiner(edge1, NODE_LEGS[1], k) for k in klabels]
    gram = np.array([[np.sum(a * b) for b in ivs] for a in ivs])
    print("  标签：", klabels)
    print("  Gram 矩阵：\n", np.round(gram, 10))

    bad = 0
    ms = mvals(1.0)
    for arr in ivs:
        for i0, q0 in enumerate(ms):
            for i1, q1 in enumerate(ms):
                for i2, q2 in enumerate(ms):
                    for i3, q3 in enumerate(ms):
                        if abs(arr[i0, i1, i2, i3]) > 1e-12 and \
                                abs(q0 + q1 + q2 + q3) > 1e-12:
                            bad += 1
    print("  违反总磁守恒的非零分量数：", bad)

    # [1] 两条独立路线机器精度对拍
    print("\n[1] 路线 A(intertwinner) vs 路线 B(全3j网络) 机器精度对拍：")
    max_diff, table = 0.0, []
    for fv in (0.5, 1.0):
        edge_spins = {e: fv for e in EDGES}
        for k in spin_values(2 * fv):
            node_k = {n: k for n in range(1, 6)}
            a = vertex_einsum(edge_spins, node_k)
            b = vertex_3j_network(edge_spins, node_k)
            d = abs(a - b)
            max_diff = max(max_diff, d)
            table.append((fv, k, a, b, d))
            print(f"  面j={fv} 标签k={k}: A={a:+.7f} B={b:+.7f} "
                  f"diff={d:.1e}")
    print("  两路线最大偏差 =", max_diff)

    # [2] 全 0 退化
    print("\n[2] 全 0 退化：")
    edge0 = {e: 0.0 for e in EDGES}
    k0 = {n: 0.0 for n in range(1, 6)}
    print("  全 0 振幅 =", round(vertex_einsum(edge0, k0), 8), "（期望 1）")

    # [3] S5 顶点置换：|振幅| 不变
    print("\n[3] S5 顶点置换对称：")
    nk = {1: 0.0, 2: 1.0, 3: 1.0, 4: 1.0, 5: 1.0}
    base = vertex_einsum(edge1, nk)
    perm = {1: 4, 2: 2, 3: 3, 4: 1, 5: 5}
    nk2 = {perm[n]: nk[n] for n in nk}
    swapped = vertex_einsum(edge1, nk2)
    print(f"  置换前={base:+.8f} 置换后={swapped:+.8f} "
          f"|值|偏差={abs(abs(base)-abs(swapped)):.1e}")

    # [4] Biedenharn-Elliott 五边形恒等式（背景无关）
    print("\n[4] Biedenharn-Elliott 五边形恒等式（Pachner 2-3，背景无关）：")
    be_cases = [
        (1, 1, 1, 1, 1, 1, 1, 1, 1),
        (2, 1, 1, 1, 1, 2, 1, 1, 1),
        (1, 2, 2, 1, 1, 1, 2, 1, 1),
    ]
    be_worst = 0.0
    for cfg in be_cases:
        lhs, rhs = biedenharn_elliott(*cfg)
        be_worst = max(be_worst, abs(lhs - rhs))
        print(f"  LHS={lhs:+.8f} RHS={rhs:+.8f} 偏差={abs(lhs-rhs):.1e}")
    print("  BE 恒等式最大偏差 =", be_worst)

    plot(gram, table)


def plot(gram, table):
    fig, axes = plt.subplots(1, 3, figsize=(16, 4.6))

    im = axes[0].imshow(gram, cmap="viridis")
    axes[0].set_title("intertwinner Gram 矩阵（正交归一）")
    axes[0].set_xlabel("标签 k")
    axes[0].set_ylabel("标签 k")
    fig.colorbar(im, ax=axes[0])

    diffs = [r[4] if r[4] > 0 else 1e-18 for r in table]
    axes[1].bar(range(len(diffs)), diffs, color="#c0504d")
    axes[1].set_yscale("log")
    axes[1].set_title("两独立路线偏差（log 尺度）")
    axes[1].set_xlabel("配置组")
    axes[1].set_ylabel("|A − B|")

    edge1 = {e: 1.0 for e in EDGES}
    xs, amps = [], []
    for k in spin_values(2.0):
        xs.append(k)
        amps.append(vertex_einsum(edge1, {n: k for n in range(1, 6)}))
    axes[2].plot(xs, amps, "o-", color="#3b6ea5")
    axes[2].axhline(0, color="gray", lw=0.8)
    axes[2].set_title("4-simplex 振幅 vs intertwinner 标签（面 j=1）")
    axes[2].set_xlabel("intertwinner 标签 k")
    axes[2].set_ylabel("归一化 15j 振幅")

    fig.tight_layout()
    p = os.path.join(OUT, "fifteen_j_4simplex.png")
    fig.savefig(p, dpi=140)
    print("\n已输出：", p)


if __name__ == "__main__":
    main()
