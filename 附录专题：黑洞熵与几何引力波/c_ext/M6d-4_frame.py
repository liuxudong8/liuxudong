# -*- coding: utf-8 -*-
"""M6d-4：旋转框架下的实数振幅模型（MD §18.4）"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
PG = 8.520562e-4
a = 0.04345418075273


def main():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(float)
    B = (d["re"] + 1j * d["im"]) * js ** 6
    R = np.real(np.exp(-1j * a * js) * B)

    best = None
    for g in np.arange(0.60, 0.635, 0.00001):
        c, s = np.cos(g * js), np.sin(g * js)
        M = np.column_stack([c, s, c / js, s / js])
        co, *_ = np.linalg.lstsq(M, R, rcond=None)
        r = R - M @ co
        rn = np.linalg.norm(r)
        if best is None or rn < best[0]:
            best = (rn, co, g)
    rn, co, g = best
    A, Bs, Ac, As = co
    amp = np.hypot(A, Bs)
    psi = np.arctan2(-Bs, A)
    amp1 = np.hypot(Ac, As)
    psi1 = np.arctan2(-As, Ac)
    print("=== 旋转框架下的实数振幅 ===")
    print(f"  R(j) = e^-iaj B(j),  a = {a:.14f},  max|Im| = "
          f"{np.abs(np.imag(np.exp(-1j*a*js)*B)).max():.2e}")
    print(f"  R(j) = [A cos(gj+psi) + (A1/j) cos(gj+psi1)]")
    print(f"  A   = {amp:.6e}   psi  = {psi:+.6f}")
    print(f"  A1  = {amp1:.6e}   psi1 = {psi1:+.6f}")
    print(f"  g   = {g:.6f}   relres = {rn/np.linalg.norm(R):.5f}")
    print(f"  g/ImW_geo = {g/0.614790102:.5f}")
    print(f"\n  A/pg  = {amp/PG:.5f}")
    print(f"  |B|max/pg = {np.abs(B).max()/PG:.5f}   (模型峰值 (A+A1/j)/pg 在 j=16: "
          f"{(amp+amp1/16)/PG:.5f})")
    print("\n   j     R_data       R_model      diff")
    c, s = np.cos(g * js), np.sin(g * js)
    model = (A * c + Bs * s) + (Ac * c + As * s) / js
    for k in range(len(js)):
        print(f"  {int(js[k]):2d}  {R[k]:+.5e}  {model[k]:+.5e}  {R[k]-model[k]:+.2e}")
    print(f"\n  rms(R-model)/max|R| = {np.sqrt(np.mean((R-model)**2))/np.abs(R).max():.4f}")


if __name__ == "__main__":
    main()
