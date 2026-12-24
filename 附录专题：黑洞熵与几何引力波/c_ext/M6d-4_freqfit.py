# -*- coding: utf-8 -*-
"""M6d-4 步骤2：振幅的频率分解（不依赖驻相点理论的判决性检验）。

若所有驻点都在 level 0（Re S = 0），则
    A(j) * j^6 = sum_k c_k exp(i theta_k j),   theta_k = Im S_k (mod 2*pi)
即有限个复指数之和。用 j=1..20 的精确振幅做：
  (a) 单频模型（对标 1708 的 K cos(omega j + phi)）残差；
  (b) 用实域驻点谱给出的 5 频模型残差；
  (c) 自由频率扫描（周期图），看功率峰落在哪里。
"""
import os

import numpy as np

import cx_action as cx

ROOT = cx.sa.ROOT
d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
j = np.asarray(d["js"], float)
A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
y = A * j ** 6

print("j 与 A*j^6：")
for k in range(len(j)):
    print(f"  j={int(j[k]):2d}  Re={y[k].real:+.4e}  Im={y[k].imag:+.4e}")


def lsq(theta):
    """最小二乘 y_j = sum_k c_k exp(i theta_k j)，返回 c 与残差。"""
    M = np.exp(1j * np.outer(j, theta))
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    res = y - M @ c
    return c, res


def report(name, theta):
    c, res = lsq(np.asarray(theta, float))
    rms = np.sqrt(np.mean(np.abs(res) ** 2))
    scale = np.sqrt(np.mean(np.abs(y) ** 2))
    print(f"\n[{name}]  频率 {np.round(theta,4)}")
    print(f"  系数 c = {np.round(c, 6)}")
    print(f"  残差 rms = {rms:.3e}   相对 rms = {rms/scale:.3e}")
    return c, res, rms


om = 10 * np.arccos(-0.25)
print(f"\nomega = 10*arccos(-1/4) = {om:.5f}；mod 2pi = {om % (2*np.pi):.5f}")

# (a) 单频（对标 1708）
report("单频 cos(omega j)", [om % (2 * np.pi)])

# (b) 实域驻点谱：Im S / 2*pi 归约
S_vals = [0.0, 1.2296, 11.3368, 18.2348, 30.8011]
th = sorted(set(round(v % (2 * np.pi), 6) for v in S_vals))
print("\n实域驻点 Im S mod 2pi =", th)
report("实域驻点谱 5 频", th)

# (c) 自由频率扫描
grid = np.linspace(0, 2 * np.pi, 2001)[:-1]
pow_ = []
for t in grid:
    c, _ = lsq([t])
    pow_.append(abs(c[0]))
pow_ = np.array(pow_)
top = np.argsort(pow_)[::-1][:6]
print("\n单频扫描最强峰：")
for t in sorted(grid[top]):
    print(f"  theta={t:.4f}  |c|={pow_[np.argmin(abs(grid-t))]:.4e}")
