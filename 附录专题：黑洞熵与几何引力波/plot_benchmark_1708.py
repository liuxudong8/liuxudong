# -*- coding: utf-8 -*-
"""
M6d-3 对拍 1708 图1：等边形 A_v λ^6（实，已含实口径）。
解析主阶 K cos(ω λ + β)，数值点来自 dense_lambda_run.npz。
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams["font.sans-serif"] = ["Microsoft YaHei"]
plt.rcParams["axes.unicode_minus"] = False

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")

# --- 独立 Hessian 常数（式56/式44），主阶解析（候选B，与数值自洽）---
K = 9.35211e-4
OMEGA = 10 * np.arccos(-0.25)          # 18.2348
PHASE = 0.324306                       # -0.5 arg det-H0（式44 口径）

lam = np.arange(1, 26)
an = K * np.cos(OMEGA * lam + PHASE)

# 慢振荡包络：OMEGA=3*2pi-0.6148，整数 λ 下
# cos(OMEGA λ+0.3243)=cos(0.6148 λ-0.3243)
w_alias = 0.61479
phi_env = -PHASE                       # -0.3243
xs = np.linspace(1, 25, 2000)
curve = K * np.cos(w_alias * xs + phi_env)

# --- 数值点 ---
d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
jnum = np.array(d["js"], float)
ynum = np.array(d["re"], float) * jnum ** 6

fig, ax = plt.subplots(figsize=(11, 6.5))
ax.plot(xs, curve, color="#2b9eb3", lw=1.4, alpha=0.8,
        label="解析主阶（慢振荡包络）")
ax.scatter(lam, an, facecolors="none", edgecolors="#2b9eb3", s=70, lw=1.6,
           label="解析渐近（整数 λ）")
ax.scatter(jnum, ynum, color="#c0392b", s=45, zorder=5,
           label="数值数据（精确相干顶点）")
ax.axhline(0, color="k", lw=0.8)
ax.set_xlabel(r"$\lambda$", fontsize=13)
ax.set_ylabel(r"$A_v(\lambda j_{ab},\vec n_{ab})\,\lambda^{6}$", fontsize=13)
ax.set_title("M6d-3 等边形相干顶点：数值 vs 独立 Hessian 解析（对拍 1708 图1）",
             fontsize=13)
ax.set_xlim(0.5, 25.5)
ax.set_ylim(-0.0011, 0.0011)
ax.legend(fontsize=11, loc="upper right")
ax.grid(alpha=0.25)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "benchmark_1708_fig1.png"), dpi=140)
print("saved benchmark_1708_fig1.png")

# --- 量化：在数值点上逐点对比 ---
print("\nλ | 数值        | 解析主阶    | 相对偏差(以解析振幅K归一)")
for j, y in zip(jnum, ynum):
    a = K * np.cos(OMEGA * j + PHASE)
    rel = (y - a) / K
    print(f"{int(j):2d} | {y:+.3e} | {a:+.3e} | {rel:+.3f}")
