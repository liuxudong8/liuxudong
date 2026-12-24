# -*- coding: utf-8 -*-
"""M6d-4 步骤8：宽盒搜索，专查 level-0 临界点是否还有漏网。

搜索盒放大到 |Re m_a| <= 8, |Im m_a| <= 8（原 sweep 是 3.6 / 3.0）。
目标：列出所有 Re S > -0.5 的临界类及其频率 f = Im S / 2pi，
直接回答"level-0 集合 = {0, 1.2296} 吗"。
"""
import os
import sys

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
NST = int(sys.argv[1]) if len(sys.argv) > 1 else 400
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 7
BOX_RE = float(sys.argv[3]) if len(sys.argv) > 3 else 8.0
BOX_IM = float(sys.argv[4]) if len(sys.argv) > 4 else 8.0


def classify(pts):
    cls = []
    for m in pts:
        for (c, ms) in cls:
            if cx.same_pt(m, ms[0], tol=1e-5):
                ms.append(m)
                break
        else:
            cls.append((None, [m]))
    return [(ms[0], len(ms)) for (_, ms) in cls]


def main():
    rng = np.random.default_rng(SEED)
    pts = []
    for k in range(NST):
        m0 = (rng.uniform(-BOX_RE, BOX_RE, cx.N)
              + 1j * rng.uniform(-BOX_IM, BOX_IM, cx.N))
        m, ok, res = cx.newton(m0, tol=1e-11, maxit=120, bound=9.0)
        if not ok:
            continue
        if np.abs(cx.grad_W(m)).max() > 1e-7:
            continue
        pts.append(m)
    print(f"收敛且通过梯度检验: {len(pts)} / {NST}")

    cls = classify(pts)
    print(f"去重后类数: {len(cls)}")

    rows = []
    for (m, n) in cls:
        S = cx.S(m)
        Ha = 2.0 * cx.hess_at(m)
        det = np.linalg.det(-Ha)
        rows.append((S.real, S.imag, abs(det), n, m))
    rows.sort(key=lambda r: -r[0])

    print("\n  Re S      Im S     f=ImS/2pi   |det(-H)|   计数")
    for (L, I, dd, n, m) in rows:
        f = I / (2 * np.pi)
        f -= round(f)
        print(f" {L:+9.5f} {I:+9.4f} {f:+9.4f}   {dd:11.4e}  {n:3d}")

    hi = [r for r in rows if r[0] > -0.5]
    print(f"\n>>> level-0 附近(|Re S|<0.5) 的类: {len(hi)}")
    for (L, I, dd, n, m) in hi:
        f = I / (2 * np.pi)
        f -= round(f)
        print(f"    Re S={L:+.6f}  Im S={I:+9.4f}  f={f:+.4f}  |det|={dd:.4e}")
    np.savez(os.path.join(OUT, "saddles_wide.npz"),
             m=np.array([r[4] for r in rows]),
             S=np.array([r[0] + 1j * r[1] for r in rows]),
             det=np.array([r[2] for r in rows]), cnt=np.array([r[3] for r in rows]))


if __name__ == "__main__":
    main()
