# -*- coding: utf-8 -*-
"""M6d-4 步骤3：Prony / 矩阵铅笔，从 20 个精确样本里无预设地提取频率。

模型  y_j = A_j j^6 = sum_{k=1}^{K} c_k z_k^j,  z_k = exp(i theta_k)
若全部驻点 level 0，则 z_k 应在单位圆上且 theta_k = Im S_k。
"""
import os

import numpy as np

import cx_action as cx

ROOT = cx.sa.ROOT
d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
j = np.asarray(d["js"], float)
A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
y = A * j ** 6

jm, ys = j.astype(int), y
n = len(ys)


def proy(K):
    """矩阵铅笔：由 Hankel 矩阵的平移不变性求 z_k。"""
    L = n - K                      # 行数
    H0 = np.array([[ys[i + k] for k in range(K)] for i in range(L)])
    H1 = np.array([[ys[i + k + 1] for k in range(K)] for i in range(L)])
    U, s, Vh = np.linalg.svd(H0, full_matrices=False)
    U, s, Vh = U[:, :K], s[:K], Vh[:K, :]
    Z = (U.conj().T @ H1 @ Vh.conj().T) @ np.linalg.inv(
        (U.conj().T @ H0 @ Vh.conj().T))
    z = np.linalg.eigvals(Z)
    # 振幅
    M = np.array([[z[k] ** jj for k in range(K)] for jj in jm])
    c, *_ = np.linalg.lstsq(M, ys, rcond=None)
    res = ys - M @ c
    rms = np.sqrt(np.mean(np.abs(res) ** 2))
    return z, c, rms, s


print("奇异值谱（判有效秩）：")
for K in range(1, 8):
    z, c, rms, s = proy(K)
    th = np.sort(np.angle(z))
    print(f"\nK={K}: 残差 rms={rms:.3e}  相对={rms/np.sqrt(np.mean(abs(ys)**2)):.2e}")
    print(f"   |z| = {np.round(np.abs(z),4)}")
    print(f"   theta = {np.round(th,4)}")
    print(f"   |c|  = {np.round(np.abs(c),4)}")
    print(f"   Hankel 奇异值 = {np.round(s,3)}")
