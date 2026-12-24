# -*- coding: utf-8 -*-
"""M6d-4 步骤9：真去重总清点（按群元，same_pt）。

合并三份数据：旧 15 实点、复域 20 类、宽盒 3 类；
用群元判等（含逐节点符号翻转、m->-m、对跖）得到真实的临界点列表，
再按 level=Re S 分层，列出每层的频率谱 f=ImS/2pi。
这是回答"leading 到底是几个模块"的最终账目。
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")


def load_all():
    pts = []
    for f, key in (("saddles_real.npz", "m"), ("saddles_complex.npz", "m"),
                   ("saddles_wide.npz", "m")):
        p = os.path.join(OUT, f)
        if os.path.exists(p):
            pts += [np.asarray(m, complex) for m in np.load(p)[key]]
    return pts


def main():
    pts = [m for m in load_all() if np.abs(cx.grad_W(m)).max() < 1e-6]
    print(f"梯度合格点: {len(pts)}")

    cls = []
    for m in pts:
        for c in cls:
            if cx.same_pt(m, c[0], tol=1e-5):
                c.append(m)
                break
        else:
            cls.append([m])
    print(f"群元真去重后: {len(cls)} 个不同的临界点\n")

    rows = []
    for c in cls:
        m = c[0]
        S = cx.S(m)
        det = np.linalg.det(-2.0 * cx.hess_at(m))
        rows.append((S.real, S.imag, abs(det), len(c), m))
    rows.sort(key=lambda r: (-r[0], r[1]))

    print("  #   Re S       Im S      f=ImS/2pi  |det(-H_S)|   副本")
    for k, (L, I, dd, n, m) in enumerate(rows):
        f = I / (2 * np.pi)
        f -= round(f)
        print(f" {k:2d} {L:+9.5f} {I:+9.4f} {f:+9.4f}  {dd:11.4e}  {n:3d}")

    lev = {}
    for r in rows:
        k = round(r[0], 4)
        lev.setdefault(k, []).append(r)
    print("\n分层:")
    for L in sorted(lev, reverse=True):
        fs = sorted({round((r[1] / (2 * np.pi)) % 1, 4) for r in lev[L]})
        print(f"  level {L:+.4f}: {len(lev[L])} 点, f 谱 = {fs}")

    np.savez(os.path.join(OUT, "saddle_inventory.npz"),
             S=np.array([r[0] + 1j * r[1] for r in rows]),
             det=np.array([r[2] for r in rows]),
             m=np.array([r[4] for r in rows]))


if __name__ == "__main__":
    main()
