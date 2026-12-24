# -*- coding: utf-8 -*-
"""M6d-4：绝对归一化闭合核算（M6d-4_驻相点全局搜索.md §17）

只算四件事，全部可复核：
 1. 几何鞍点的 Im W（principal 分支求和），与 10*arccos(1/4)=13.181161 的 mod 2pi 关系；
 2. 指数——(2jW, det(-H_S)) 与 (jW, det(-H_W)) 两种配对给出的前因子差 2^6；
 3. 实测包络 |B|max 对两条预测的比值（B = A j^6）；
 4. DC（原点）分量的实测上界，与 p0 比。
"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TP = 2 * np.pi


def main():
    # ---------- 1. 几何点 ----------
    g = np.load(os.path.join(OUT, "geom_vstar.npz"))
    m0 = np.asarray(g["m"]) if "m" in g.files else None
    if m0 is None:
        print("geom_vstar.npz keys:", g.files)
        v = np.asarray(g["v"])
        m0 = v
    m0 = np.asarray(m0, complex).reshape(12)
    W = cx.W(m0)
    S = 2 * W
    detW = np.linalg.det(-cx.hess_at(m0, h=1e-4))
    print("=== 1. 几何点 (geom_vstar.npz) ===")
    print(f"  |m_a| = {np.abs(m0.reshape(4,3)).max():.9f}  (v*=2arccos(1/4)={2*np.arccos(.25):.9f})")
    print(f"  grad|max = {np.abs(cx.grad_W(m0)).max():.2e}")
    print(f"  W  = {W.real:+.9f} {W.imag:+.9f} i")
    print(f"  S  = {S.real:+.9f} {S.imag:+.9f} i")
    print(f"  Im W        = {W.imag:+.9f}")
    print(f"  Im W mod 2pi= {W.imag - TP*np.round(W.imag/TP):+.9f}")
    sr = 10 * np.arccos(0.25)
    print(f"  10*arccos(1/4) = {sr:.9f};  mod 2pi = {sr - TP*np.floor(sr/TP):.9f}")
    print(f"  Im S = {S.imag:+.9f};  Im S mod 2pi = {S.imag - TP*np.round(S.imag/TP):+.9f}")
    print(f"  sqrt|det(-H_W)| = {np.sqrt(abs(detW)):.9f}   |det(-H_W)|={abs(detW):.9e}")
    print(f"  sqrt|det(-H_S)| = {np.sqrt(abs(detW)*2**12):.9f}  (=64*上式)")

    # ---------- 2. 两条预测 ----------
    jp_geo = 7.325453e-10      # 16 像 jp 总（含 5.3735 多重度）
    jp0 = 1.0 / (16 * np.pi ** 2) ** 4
    det_g = abs(detW)
    det_0 = 2.798160e-3
    A6 = (TP) ** 6
    pred_jW = A6 * jp_geo / np.sqrt(det_g)              # 指数 jW, H_W
    pred_jS = A6 * jp_geo / np.sqrt(det_g * 2 ** 12)    # 指数 jS=2jW, H_S
    p0_jW = A6 * jp0 / np.sqrt(det_0)
    print("\n=== 2. 前因子的两种配对（j=1 时的 |B|） ===")
    print(f"  (jW , det H_W): {pred_jW:.6e}")
    print(f"  (2jW, det H_S): {pred_jS:.6e}   = 上式/64")
    print(f"  origin (jW, det H_W): {p0_jW:.6e}")

    # ---------- 3. 实测 ----------
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(float)
    A = d["re"] + 1j * d["im"]
    B = A * js ** 6
    Bmax = np.abs(B).max()
    kmax = int(js[np.argmax(np.abs(B))])
    print("\n=== 3. 实测包络 ===")
    print(f"  |B|max = {Bmax:.6e}  (j={kmax})")
    kmin = int(js[np.argmin(np.abs(B))])
    print(f"  |B|min = {np.abs(B).min():.6e}  (j={kmin})")
    print(f"  |B|max / (jW,det H_W)   = {Bmax/pred_jW:.6f}")
    print(f"  |B|max / (2jW,det H_S)  = {Bmax/pred_jS:.6f}")
    print("  包络极大序列:", {int(j): float(f"{np.abs(B)[int(j)-1]:.4e}") for j in [5,10,15,20]})
    print("  包络极小序列:", {int(j): float(f"{np.abs(B)[int(j)-1]:.4e}") for j in [3,8,13,18]})

    # ---------- 4. 常数（原点）分量 ----------
    print("\n=== 4. 常分量（原点）拟合（对 B=A j^6 拟合） ===")
    for freqs in ([0.0, 0.614790, -0.614790], [0.0, 0.614790], [0.614790, -0.614790]):
        M = np.column_stack([np.exp(1j * f * js) for f in freqs])
        c, *_ = np.linalg.lstsq(M, B, rcond=None)
        r = B - M @ c
        print(f"  freqs={freqs}")
        print(f"    |c| = {np.array2string(np.abs(c),precision=4)}   relres={np.linalg.norm(r)/np.linalg.norm(B):.4f}")
    M = np.column_stack([np.ones_like(js), np.exp(1j * .614790 * js), np.exp(-1j * .614790 * js)])
    c, *_ = np.linalg.lstsq(M, B, rcond=None)
    print(f"  DC 实测 |c0| = {abs(c[0]):.4e};  p0 = {p0_jW:.4e};  DC/p0 = {abs(c[0])/p0_jW:.5f}")
    print(f"  (|c+|+|c-|) = {abs(c[1])+abs(c[2]):.4e};  /pg = {(abs(c[1])+abs(c[2]))/pred_jW:.4f}")


if __name__ == "__main__":
    main()
