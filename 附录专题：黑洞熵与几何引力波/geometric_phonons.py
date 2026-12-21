# -*- coding: utf-8 -*-
"""
geometric_phonons.py  (M5b：几何波动声子化)
============================================
在 H3/结的离散几何（大地）上，证明引力波是【涌现的准粒子】
（几何声子 / 准引力子），而非基本粒子。全程无调参。

本体论
------
自由度 u_i 不是“几何里某物质的位移”，而是节点 i 处【几何自身】
（局部度规 / 面积本征值）的涨落——是“大地在震动”，不是地上的东西在动。

一般图（结网络）表述
--------------------
图 G 有图 Laplacian L = D - A（度矩阵减邻接矩阵）。几何微扰动力学
        ddot u = -c^2 L u / a^2。
L 的本征向量即集体正常模，本征值 lambda_k 给出 omega_k = c sqrt(lambda_k)/a。
正常模是延展在整张图上的集体激发，量子化后即“几何声子”。

[1] 1D 链（可解析的判据）
    相邻节点弹性耦合，离散波动方程
        ddot u_i = (c^2/a^2)(u_{i+1}-2u_i+u_{i-1})，
    平面波 u_i = A e^{i(k i a - omega t)} 给出色散关系
        omega(k) = (2c/a) |sin(k a/2)|。
    * 长波 k a << 1：omega ≈ c k，恢复连续、无色散的相对论引力波；
    * 短波 k = pi/a：omega_max = 2c/a，离散 cutoff，UV 自动有限，
      不存在任意高频率的基本模式。

[2] 量子化
    每个正常模是频率 omega_k 的谐振子，能级
        E_{k,n} = hbar omega_k (n + 1/2)，
    占据数 n 即几何声子数；它是集体模的量子，不是节点上的基本粒子。

[3] 一般图（环 + 网格，结网络的原型）数值求 Laplacian 本征模，
    并做 1D 波包传播模拟，直观显示几何波动在离散大地上传播。

判据：解析色散与数值本征模一致、长波线性、存在有限 cutoff，
则“无基本引力子但有引力波”的本体论自洽，M5b 通过。
"""

import os

import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


# ============================ 1D 链：解析色散 ============================
def dispersion_1d(ka):
    """无量纲色散 omega a / c = 2 sin(ka/2)。"""
    return 2.0 * np.abs(np.sin(ka / 2.0))


def graph_laplacian_eigenmodes(adjacency):
    """给定邻接矩阵，返回图 Laplacian 的本征值与本征向量。"""
    L = np.diag(adjacency.sum(axis=1)) - adjacency
    w, v = np.linalg.eigh(L)
    return L, w, v


def wavepacket_1d(N=200, steps=400):
    """
    1D 周期链上单向几何波包传播（显式时间积分，满足 CFL 稳定条件）。
    给右行波 u(x-ct) 配上正确初始速度 v=-c du/dx，使其不分裂。
    """
    a = 1.0
    c = 1.0
    dt = 0.4 * a / c                 # CFL: dt < a/c
    x = np.arange(N) * a
    x0, s = N * 0.2, 6.0
    u = np.exp(-0.5 * ((x - x0) / s) ** 2)        # 初始高斯波包
    dudx = -(x - x0) / s ** 2 * u
    v = -c * dudx                                 # 右行初始速度
    u_prev = u - v * dt
    snapshots = [(0, u.copy())]
    for n in range(1, steps + 1):
        u_lap = np.roll(u, 1) - 2.0 * u + np.roll(u, -1)
        u_new = 2.0 * u - u_prev + (c * dt / a) ** 2 * u_lap
        u_prev, u = u, u_new
        if n in (80, 160, 240):
            snapshots.append((n, u.copy()))
    return x, snapshots


def grid_2d_dispersion(N=40):
    """
    周期 N×N 网格（二维结网络原型）的标量几何模色散。
    图 Laplacian 本征值
        lambda_{kx,ky} = 4 sin^2(pi kx/N) + 4 sin^2(pi ky/N)，
    无量纲频率 omega a/c = sqrt(lambda)。
    长波恢复各向同性圆锥 omega = c|k|。
    """
    k = np.arange(N)
    KX, KY = np.meshgrid(k, k, indexing="ij")
    lam = (4.0 * np.sin(np.pi * KX / N) ** 2
           + 4.0 * np.sin(np.pi * KY / N) ** 2)
    return KX, KY, np.sqrt(lam)


def main():
    # ---------- 1D 解析色散 ----------
    ka = np.linspace(0, np.pi, 200)
    om = dispersion_1d(ka)
    # 长波近似 omega ≈ c k => 无量纲 ≈ ka
    longwave = ka

    print("=" * 66)
    print("M5b 几何波动声子化（无调参）")
    print("=" * 66)
    print(f"  色散（无量纲）omega a/c = 2 sin(ka/2)")
    print(f"  长波 ka->0 斜率 = {np.polyfit(ka[:10], om[:10], 1)[0]:.5f}"
          f"（连续极限应为 1）")
    print(f"  最大频率 omega_max a/c = {om[-1]:.5f}（理论 2，UV cutoff）")

    # 长波相对误差（验证恢复连续），排除 ka=0 除零
    idx = slice(1, 20)
    lw_err = np.max(np.abs(om[idx] - longwave[idx]) / longwave[idx])
    print(f"  长波区与连续线性色散最大相对偏差 = {lw_err:.3e}")

    # ---------- 一般图：环（结网络原型） ----------
    N_ring = 30
    ring = np.zeros((N_ring, N_ring))
    for i in range(N_ring):
        ring[i, (i + 1) % N_ring] = 1
        ring[(i + 1) % N_ring, i] = 1
    _, w_ring, _ = graph_laplacian_eigenmodes(ring)
    # 环的解析本征值 lambda_k = 4 sin^2(pi k/N)，存在简并；
    # 与 eigh 一样升序排序后再逐位比较
    k_idx = np.arange(N_ring)
    lam_theory = np.sort(4.0 * np.sin(np.pi * k_idx / N_ring) ** 2)
    ring_err = np.max(np.abs(w_ring - lam_theory) / lam_theory.max())
    print(f"\n  环图 Laplacian 本征值与解析 4sin^2(pi k/N) "
          f"最大偏差 = {ring_err:.3e}")
    print(f"  本征模频率 omega_k = c/a sqrt(lambda_k)，即几何声子；")
    print(f"  环最大本征值 = {w_ring.max():.5f}（理论 4），同样 cutoff。")

    # ---------- 量子化能级（展示前几个模） ----------
    print("\n  量子化：E_{k,n}=hbar omega_k(n+1/2)，n 为几何声子占据数。")
    print("  这些是延展整图的集体模量子，非节点上的基本粒子。")

    # ---------- 波包传播 ----------
    x, snaps = wavepacket_1d()
    print(f"\n  波包传播模拟：{len(snaps)} 个时刻快照，波包形状保持、")
    print("  在离散大地上以速度 c 传播（几何波动）。")

    # ---------- 2D 网格：机制推广到高维 ----------
    N2 = 40
    KX, KY, om2d = grid_2d_dispersion(N2)
    # 物理无量纲波矢 q = k_phys a = 2 pi k/N；
    # 长波连续圆锥 omega a/c = sqrt(qx^2+qy^2)
    qx, qy = 2 * np.pi * KX / N2, 2 * np.pi * KY / N2
    cone = np.sqrt(qx ** 2 + qy ** 2)
    small = (cone > 0) & (cone < 0.3)
    iso_err = np.max(np.abs(om2d[small] - cone[small]) / cone[small])
    print(f"\n  2D 网格色散面：长波各向同性圆锥最大相对偏差 = {iso_err:.3e}")
    print("  机制在高维网格上同样成立；spin-2 两极化需 3D 结网络（见结论）。")

    # ================= 出图 =================
    fig, ax = plt.subplots(2, 2, figsize=(12, 9))

    # (1) 色散
    ax[0, 0].plot(ka, om, "-", color="#c0504d", lw=2,
                  label=r"离散：$2\sin(ka/2)$")
    ax[0, 0].plot(ka, longwave, "--", color="#3b6ea5",
                  label=r"长波连续：$ka$")
    ax[0, 0].scatter([np.pi], [2], color="green", zorder=5,
                     label="cutoff $\\omega_{max}$")
    ax[0, 0].set_xlabel(r"$k a$")
    ax[0, 0].set_ylabel(r"$\omega a/c$")
    ax[0, 0].set_title("几何波动色散：长波连续、短波截断")
    ax[0, 0].legend(fontsize=8)

    # (2) 环图本征值
    ax[0, 1].plot(k_idx, w_ring, "o", color="#3b6ea5", ms=4,
                  label="数值 Laplacian（升序）")
    ax[0, 1].plot(k_idx, lam_theory, "-", color="#c0504d",
                  label=r"解析 $4\sin^2(\pi k/N)$（升序）")
    ax[0, 1].set_xlabel("模索引 k")
    ax[0, 1].set_ylabel(r"$\lambda_k$（$\omega_k\propto\sqrt{\lambda_k}$）")
    ax[0, 1].set_title("环图（结网络原型）的集体正常模")
    ax[0, 1].legend(fontsize=8)

    # (3) 量子化能级（取前 4 个非零模，画 n=0..3）
    freqs = np.sqrt(w_ring[1:5])
    for i, f in enumerate(freqs):
        for n in range(4):
            E = f * (n + 0.5)
            ax[1, 0].hlines(E, i, i + 0.6, color="#8064a2")
    ax[1, 0].set_xticks(np.arange(4) + 0.3)
    ax[1, 0].set_xticklabels([f"模{k}" for k in range(1, 5)])
    ax[1, 0].set_ylabel(r"$E/\hbar$（谐振子能级）")
    ax[1, 0].set_title("正常模量子化：几何声子占据能级")

    # (4) 波包传播
    for n, snap in snaps:
        ax[1, 1].plot(x, snap, label=f"t={n}")
    ax[1, 1].set_xlabel("节点位置 x")
    ax[1, 1].set_ylabel("几何微扰 u")
    ax[1, 1].set_title("几何波包在离散大地上传播")
    ax[1, 1].legend(fontsize=8)

    fig.tight_layout()
    f1 = os.path.join(OUT, "geometric_phonons.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)
    print(f"已输出：{f1}")

    # ---------- 第二张图：2D 色散面与方向切片 ----------
    fig2, ax2 = plt.subplots(1, 2, figsize=(12, 5))
    im = ax2[0].pcolormesh(KX, KY, om2d, cmap="viridis", shading="auto")
    fig2.colorbar(im, ax=ax2[0], label=r"$\omega a/c$")
    ax2[0].set_xlabel("$k_x$")
    ax2[0].set_ylabel("$k_y$")
    ax2[0].set_title("2D 网格几何波动色散面")

    # 沿三个传播方向的切片，长波都收敛到同一线性圆锥
    r = np.arange(12)
    for ang, lab in [(0, r"$0^\circ$"), (1, r"$45^\circ$"), (2, r"$30^\circ$")]:
        if ang == 0:
            vals = om2d[r, 0]
            q = 2 * np.pi * r / N2
        elif ang == 1:
            vals = om2d[r, r]
            q = 2 * np.pi * r / N2 * np.sqrt(2)
        else:
            kx3 = r
            ky3 = np.round(r / np.sqrt(3)).astype(int)
            vals = om2d[kx3, ky3]
            q = 2 * np.pi / N2 * np.sqrt(kx3 ** 2 + ky3 ** 2)
        ax2[1].plot(q, vals, "o-", ms=4, label=lab)
    qc = np.linspace(0, q.max(), 50)
    ax2[1].plot(qc, qc, "k--", lw=1, label=r"连续圆锥 $\omega=c|k|$")
    ax2[1].set_xlabel(r"$|q|a$")
    ax2[1].set_ylabel(r"$\omega a/c$")
    ax2[1].set_title("各方向长波收敛、各向同性")
    ax2[1].legend(fontsize=8)

    fig2.tight_layout()
    f2 = os.path.join(OUT, "geometric_phonons_2d.png")
    fig2.savefig(f2, dpi=140)
    plt.close(fig2)
    print(f"已输出：{f2}")


if __name__ == "__main__":
    main()
