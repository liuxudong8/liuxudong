# -*- coding: utf-8 -*-
"""
M6d-3 出图（对标 1708 图6 的高频呈现）
=====================================
面板1 log-log：|A_v| 与 C λ^-6 包络；
面板2（核心）：A_v λ^6 域，连续高频理论曲线（ω=10Θ，几何独立预测）+ 整数精确点；
面板3：归一化实部在 ±1 间振荡，渐近区拟合相位与 R²。
诚实标注：整数 j 点对高频振荡欠采样（SU(2) 面自旋最小增量 0.5 > 半周期），
故用连续理论曲线 + 数值点叠加，而非直接拟合 cos。
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams["font.sans-serif"] = ["Microsoft YaHei"]
plt.rcParams["axes.unicode_minus"] = False

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "output", "exact_lambda_run.npz")
OUT = os.path.join(HERE, "output", "exact_lambda_run.png")
OMEGA = 10 * np.arccos(-0.25)


def main():
    d = np.load(DATA)
    j = d["js"].astype(float)
    A = d["real"] + 1j * d["imag"]
    o = np.argsort(j)
    j, A = j[o], A[o]

    # 渐近区（j>=4）固定理论频率拟合 C、Φ
    m = j >= 4
    y = np.real(A[m]) * j[m] ** 6
    M = np.column_stack([np.cos(OMEGA * j[m]), np.sin(OMEGA * j[m])])
    coef, *_ = np.linalg.lstsq(M, y, rcond=None)
    C = np.hypot(*coef)
    Phi = np.arctan2(coef[1], coef[0])
    pred = M @ coef
    r2 = 1 - np.sum((y - pred) ** 2) / np.sum((y - y.mean()) ** 2)

    fig, ax = plt.subplots(1, 3, figsize=(16, 4.6))

    # 面板1 log-log 包络
    ax[0].loglog(j, np.abs(A), "o", color="#c0392b", label="精确数值 $|A_v|$")
    xx = np.linspace(1, 8, 100)
    ax[0].loglog(xx, C * xx ** (-6), "-", color="#2e86ab",
                 label=r"$C\,\lambda^{-6}$")
    ax[0].set_xlabel(r"$\lambda$（面自旋 $j$）")
    ax[0].set_ylabel(r"$|A_v|$")
    ax[0].set_title(r"包络衰减：$\lambda^{-6}$")
    ax[0].legend(); ax[0].grid(alpha=0.3, which="both")

    # 面板2 高频理论曲线 + 数值点（图6 风格）
    xd = np.arange(1, 8.01, 0.02)
    theory = C * np.cos(OMEGA * xd + Phi)
    ax[1].plot(xd, theory, "-", color="#2e86ab", lw=1,
               label=r"$C\cos(\lambda S_R+\Phi)$，$S_R=10\Theta$")
    ax[1].plot(j, np.real(A) * j ** 6, "o", color="#c0392b",
               label="精确数值点（整数 j）", zorder=5)
    ax[1].axhline(0, color="#999", lw=0.7)
    ax[1].set_xlabel(r"$\lambda$")
    ax[1].set_ylabel(r"$\mathrm{Re}(A_v)\lambda^6$")
    ax[1].set_title(r"真实高频振荡（理论曲线）与数值点")
    ax[1].legend(fontsize=9); ax[1].grid(alpha=0.3)

    # 面板3 归一化实部
    ax[2].plot(j, np.real(A) * j ** 6 / C, "o", color="#c0392b")
    ax[2].axhline(1, ls="--", color="#888"); ax[2].axhline(-1, ls="--", color="#888")
    ax[2].set_xlabel(r"$\lambda$")
    ax[2].set_title(f"归一化实部，Φ={Phi:.3f} rad，R²={r2:.2f}")
    ax[2].grid(alpha=0.3)

    fig.tight_layout()
    fig.savefig(OUT, dpi=140)
    print("保存", OUT)
    print(f"ω={OMEGA:.3f}（理论 10Θ），C={C:.3e}，Φ={Phi:.3f}，R²={r2:.3f}")


if __name__ == "__main__":
    main()
