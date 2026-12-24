# -*- coding: utf-8 -*-
"""M6d-4 步骤4：复域驻相点全局搜索。

作用量 S = 2W 在 m in C^12（= (SL(2,C))^4 / gauge）上的临界点。
24 实维，多起点（Re m 球内、Im m 球内）阻尼 Newton，群元层面去重。

用法：
  python M6d-4_sweep.py [n_starts] [seed] [out_tag]
"""
import os
import sys
import time

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")


def starts_real_saddles():
    p = os.path.join(OUT, "saddles_real.npz")
    if not os.path.exists(p):
        return []
    return [m.astype(complex) for m in np.load(p)["m"]]


def main(n_starts=600, seed=1):
    rng = np.random.default_rng(seed)
    S_list = starts_real_saddles()

    st = [np.zeros(cx.N)]
    # 实驻点 + 小虚部扰动（找复域内的伙伴解）
    for m in S_list:
        st.append(m)
        for s in (0.15, 0.4, 1.0):
            st.append(m + 1j * s * rng.normal(size=cx.N))
    # 全域随机起点
    for k in range(n_starts):
        re = rng.normal(size=cx.N)
        re = re / (np.linalg.norm(re) + 1e-30) * rng.uniform(0, 3.6)
        im = rng.normal(size=cx.N)
        im = im / (np.linalg.norm(im) + 1e-30) * rng.uniform(0, 3.0)
        st.append(re + 1j * im)

    print(f"起点数 {len(st)}")
    found, t0 = [], time.time()
    for k, x0 in enumerate(st):
        try:
            m, ok, res = cx.newton(x0)
            good = ok and np.abs(cx.grad_W(m)).max() < 1e-9
        except Exception:
            good = False
        if good:
            found.append(m)
        if (k + 1) % 100 == 0:
            print(f"  {k+1}/{len(st)}  命中 {len(found)}  "
                  f"{time.time()-t0:.1f}s", flush=True)

    # 群元层面去重
    uniq = []
    for m in found:
        if not any(cx.same_pt(m, u, tol=1e-5) for u in uniq):
            uniq.append(m)

    print(f"\n收敛 {len(found)}，群元层面不同驻点 {len(uniq)}")

    rows = []
    for m in uniq:
        S = cx.S(m)
        Hs = 2.0 * cx.hess_W(m)
        ev = np.linalg.eigvals(Hs)
        rows.append((m, S, np.linalg.det(-Hs), np.abs(ev).min()))
    rows.sort(key=lambda r: (round(r[1].real, 4), round(r[1].imag, 4)))

    print("\n  #   max|Im m|   Re S      Im S      |det(-H_S)|  min|eig|  level")
    for i, (m, S, det, mn) in enumerate(rows):
        lvl = "0" if abs(S.real) < 1e-6 else f"{S.real:+.3f}"
        print(f" {i:3d}  {np.abs(m.imag).max():8.4f} {S.real:+9.4f} {S.imag:+9.4f} "
              f"{abs(det):11.3e} {mn:8.2e}  {lvl}")

    np.savez(os.path.join(OUT, "saddles_complex.npz"),
             m=np.array([r[0] for r in rows]),
             S=np.array([r[1] for r in rows]),
             det=np.array([r[2] for r in rows]),
             mineig=np.array([r[3] for r in rows]))
    print("\n已存 output/saddles_complex.npz")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 600
    sd = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    main(n, sd)
