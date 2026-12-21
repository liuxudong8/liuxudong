# -*- coding: utf-8 -*-
"""
M6d-3 主驱动：固定几何，面自旋 j=λ j0，相干顶点 λ 序列对拍 Regge。
================================================================

理论（1708.01727 式44）：A_v(λ) ~ λ^{-6} N cos(λ S_R + 相位)，
    S_R = Σ_{a<b} j_ab Θ_ab = 10 (λ j0) Θ,  Θ=arccos(-1/4).
取实部，乘 λ^6 剥离包络，提取振荡频率对拍 S_R/λ = 10 j0 Θ。
"""
import numpy as np
import importlib.util
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


HERE = os.path.dirname(os.path.abspath(__file__))
cv = load("cv", os.path.join(HERE, "coherent_vertex.py"))
geom = load("geom", os.path.join(HERE, "simplex_geometry.py"))

plt.rcParams["font.sans-serif"] = ["Microsoft YaHei"]
plt.rcParams["axes.unicode_minus"] = False

J0 = 1
THETA = np.arccos(-0.25)

if __name__ == "__main__":
    # 逐点计算、即时打印（face_j=1..4，纯 Python 可承受）
    lambs = np.arange(1, 5, dtype=float)
    face_js = lambs * J0
    s_per_lambda = 10 * J0 * THETA
    print(f"Θ={THETA:.6f}, 理论 S_R/λ = {s_per_lambda:.6f}", flush=True)
    print(f"\n{'λ':>4} {'面j':>5} {'Re A_v':>14} {'A_v λ^6':>12}", flush=True)
    amp, re, scaled = [], [], []
    for l, j in zip(lambs, face_js):
        a = cv.coherent_vertex(j)
        amp.append(a); re.append(np.real(a)); scaled.append(np.real(a) * l**6)
        print(f"{l:>4.0f} {j:>5.0f} {np.real(a):>+14.3e} "
              f"{np.real(a)*l**6:>+12.3e}", flush=True)
    amp, re, scaled = np.array(amp), np.array(re), np.array(scaled)

    np.savez(os.path.join(HERE, "output", "semiclassical_driver.npz"),
             lambs=lambs, face_js=face_js, amp=amp, scaled=scaled,
             s_per_lambda=s_per_lambda)

    fig, ax = plt.subplots(1, 2, figsize=(13, 4.4))
    ax[0].plot(lambs, np.abs(amp), "o-", label="|A_v|")
    ax[0].plot(lambs, np.abs(amp)[0] * lambs[0]**6 / lambs**6, "--",
               label="λ$^{-6}$ 包络")
    ax[0].set_yscale("log"); ax[0].set_xlabel("λ"); ax[0].set_ylabel("振幅")
    ax[0].set_title("相干顶点衰减 vs λ$^{-6}$"); ax[0].legend()

    ax[1].plot(lambs, scaled, "o-", label="A_v λ$^6$（振荡）")
    ax[1].set_xlabel("λ"); ax[1].set_ylabel("归一化振幅")
    ax[1].set_title(f"剥离包络后振荡，理论频率 S_R/λ={s_per_lambda:.2f}")
    ax[1].legend()
    fig.tight_layout()
    out = os.path.join(HERE, "output", "semiclassical_driver.png")
    fig.savefig(out, dpi=140)
    print(f"\n图已存 {out}")
