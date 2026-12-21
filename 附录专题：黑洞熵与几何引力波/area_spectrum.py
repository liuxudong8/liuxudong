# -*- coding: utf-8 -*-
"""
area_spectrum.py
================
H3 / 结框架下的面积算子本征值谱。

物理出发点
----------
结（knot）投影到三维空间形成稳定的自旋网络（spin network）。当一条携带
SU(2) 表示 j 的边穿过一个曲面（这里取黑洞视界），它对面积算符贡献一个
本征值。面积算符为

        A_hat = 8 pi gamma l_P^2  sum_i sqrt( j_i (j_i + 1) ),                 (1)

其中
    j_i  : 第 i 条穿孔边的自旋，j_i in {1/2, 1, 3/2, 2, ...}
    gamma: Barbero-Immirzi 参数（结的 framing / 手征几何参数）
    l_P  : Planck 长度

每个自旋 j 的磁量子数 m = -j, -j+1, ..., j，共 (2j+1) 个内部态，
但面积本征值只依赖 j，不依赖 m。

本脚本：
  1. 列出单穿孔面积量子 q_j = sqrt(j(j+1))；
  2. 枚举少量穿孔组合的面积能级（多重度）；
  3. 出图，直观展示离散面积谱。

单位：除特别说明，面积以 8 pi gamma l_P^2 为单位，即只画无量纲部分 q_j。
作者：刘旭东项目组（H3/结框架）
"""

import os
from itertools import combinations_with_replacement

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)

# 中文字体（Windows 常见黑体），缺失时回退默认
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


def area_quanta(jmax=4.0):
    """单穿孔面积量子 q_j = sqrt(j(j+1))，j = 1/2, 1, ..., jmax。"""
    js = np.arange(0.5, jmax + 1e-9, 1.0)
    q = np.sqrt(js * (js + 1.0))
    return js, q


def degeneracy(j):
    """自旋 j 的内部态（磁量子数）数目。"""
    return int(round(2 * j + 1))


def combined_levels(js_allowed, n_punctures=3, top_n=40):
    """
    枚举 n_punctures 个穿孔的组合面积能级与总多重度。

    总多重度 = 各自旋多重度之积（每个穿孔独立选磁量子数）。
    组合按面积排序，返回前 top_n 个能级。
    """
    levels = {}
    for combo in combinations_with_replacement(js_allowed, n_punctures):
        area = sum(np.sqrt(j * (j + 1.0)) for j in combo)
        mult = 1
        for j in combo:
            mult *= degeneracy(j)
        key = round(area, 9)
        levels[key] = levels.get(key, 0) + mult
    items = sorted(levels.items())[:top_n]
    areas = np.array([a for a, _ in items])
    mults = np.array([m for _, m in items], dtype=float)
    return areas, mults


def main():
    js, q = area_quanta(jmax=4.0)

    print("=" * 60)
    print("单穿孔面积量子  q_j = sqrt(j(j+1))，多重度 = 2j+1")
    print("=" * 60)
    for j, qj in zip(js, q):
        print(f"  j = {j:4.1f}   q_j = {qj:8.5f}   多重度 = {degeneracy(j)}")

    # 最小面积量子（j = 1/2）
    q_half = np.sqrt(0.5 * 1.5)
    print(f"\n最小面积量子 j=1/2 : q = {q_half:.6f}  (解析 sqrt(3)/2 = {np.sqrt(3)/2:.6f})")

    # ---------- 图 1：单穿孔面积量子 ----------
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.6))

    ax[0].bar(range(len(js)), q, color="#3b6ea5", alpha=0.85)
    ax[0].set_xticks(range(len(js)))
    ax[0].set_xticklabels([f"{j:g}" for j in js])
    ax[0].set_xlabel("穿孔边自旋 j")
    ax[0].set_ylabel(r"面积量子 $q_j=\sqrt{j(j+1)}$")
    ax[0].set_title("单穿孔面积量子（单位 $8\\pi\\gamma l_P^2$）")
    for i, qj in enumerate(q):
        ax[0].text(i, qj + 0.05, f"{qj:.3f}", ha="center", fontsize=8)

    # ---------- 图 2：三穿孔组合能级（茎状） ----------
    js_allowed = list(js[:5])  # 取前 5 个自旋做组合枚举
    areas, mults = combined_levels(js_allowed, n_punctures=3, top_n=40)
    ax[1].vlines(areas, 0, mults, color="#c0504d", lw=1.4)
    ax[1].scatter(areas, mults, color="#c0504d", s=18, zorder=3)
    ax[1].set_yscale("log")
    ax[1].set_xlabel(r"组合面积（单位 $8\pi\gamma l_P^2$）")
    ax[1].set_ylabel("能级多重度（对数轴）")
    ax[1].set_title("3 穿孔组合面积能级与多重度")

    fig.tight_layout()
    f1 = os.path.join(OUT, "area_spectrum.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)

    # ---------- 图 3：面积本征值的离散“阶梯” ----------
    fig2, ax2 = plt.subplots(figsize=(9, 4.2))
    for n in (1, 2, 3, 4):
        a, m = combined_levels(js_allowed, n_punctures=n, top_n=60)
        ax2.scatter(a, np.full_like(a, n), s=12 + 4 * m ** 0.25,
                    alpha=0.7, label=f"{n} 穿孔")
    ax2.set_yticks([1, 2, 3, 4])
    ax2.set_xlabel(r"面积本征值（单位 $8\pi\gamma l_P^2$）")
    ax2.set_ylabel("穿孔数")
    ax2.set_title("离散面积谱：点大小编码多重度")
    ax2.legend(loc="lower right")
    fig2.tight_layout()
    f2 = os.path.join(OUT, "area_levels_ladder.png")
    fig2.savefig(f2, dpi=140)
    plt.close(fig2)

    print(f"\n已输出：\n  {f1}\n  {f2}")


if __name__ == "__main__":
    main()
