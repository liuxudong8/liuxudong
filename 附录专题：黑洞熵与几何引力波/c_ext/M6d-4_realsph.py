# -*- coding: utf-8 -*-
"""M6d-4 步骤5：实域基本域穷举（找几何鞍点 S = i*S_Regge）。

上一轮实域搜索用 80 个起点、半径 2*pi 球，且未做基本域规范化，
漏掉了位于 |m_a| <= pi 的几何临界点。本脚本：
  - 起点：逐节点在半径 pi 球内均匀（真正的基本域），大规模；
  - 收敛后按矩阵对数规范化到 Re theta in [0, pi]（同一群元同一坐标）；
  - 按 (群元, S mod 4pi i) 去重；
  - 打印每个类的 Re S（判级）、Im S（频率）与 |det|。
"""
import os
import sys
import time

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")


def canon_node(v):
    """把实 m 节点规范化：theta = |m| -> 2*pi - theta（当 theta > pi），方向取反。"""
    v = np.asarray(v, complex)
    t = np.sqrt(np.dot(v, v))          # 实 m 下为 |m|
    if abs(t) < 1e-12:
        return v
    if t.real > np.pi:
        return -(2 * np.pi / t - 1) * v
    return v


def canon(m):
    m = np.asarray(m, complex)
    out = np.zeros(cx.N, complex)
    for a in cx.FREE:
        out[3 * (a - 1):3 * (a - 1) + 3] = canon_node(m[3 * (a - 1):3 * (a - 1) + 3])
    return out


def main(n_starts=3000, seed=2):
    rng = np.random.default_rng(seed)
    st = [np.zeros(cx.N)]
    for _ in range(n_starts):
        m = np.zeros(cx.N, complex)
        for a in cx.FREE:
            v = rng.normal(size=3)
            v = v / np.linalg.norm(v) * (np.pi * rng.random() ** (1 / 3))
            m[3 * (a - 1):3 * (a - 1) + 3] = v
        st.append(m)

    print(f"起点 {len(st)}（基本域）")
    found, t0 = [], time.time()
    for k, x0 in enumerate(st):
        try:
            m, ok, res = cx.newton(x0)
            if ok and np.abs(cx.grad_W(m)).max() < 1e-9:
                found.append(canon(m))
        except Exception:
            pass
        if (k + 1) % 500 == 0:
            print(f"  {k+1}/{len(st)} 命中 {len(found)}  {time.time()-t0:.0f}s",
                  flush=True)

    # 去重：群元 + S 模 4*pi*i
    cl = []
    for m in found:
        S = cx.S(m)
        dup = False
        for (u, Su) in cl:
            dS = (S - Su) / (4j * np.pi)
            if (abs(dS - round(dS.real)) < 1e-6 and abs(dS.imag) < 1e-6
                    and cx.same_pt(m, u, tol=1e-5)):
                dup = True
                break
        if not dup:
            cl.append((m, S))

    print(f"\n收敛 {len(found)}，去重后临界类 {len(cl)}\n")
    rows = sorted(cl, key=lambda r: (round(r[1].real, 3), round(r[1].imag, 3)))
    print("  #    Re S      Im S     |det(-H_S)|   min|eig|   节点角")
    for i, (m, S) in enumerate(rows):
        Hs = 2.0 * cx.hess_W(m)
        ev = np.linalg.eigvals(Hs)
        ang = [round(float(np.linalg.norm(m[3 * (a - 1):3 * a])), 3) for a in cx.FREE]
        print(f" {i:3d} {S.real:+9.4f} {S.imag:+9.4f} {abs(np.linalg.det(-Hs)):11.3e}"
              f" {np.abs(ev).min():9.2e}   {ang}")

    np.savez(os.path.join(OUT, "saddles_real_canon.npz"),
             m=np.array([r[0] for r in rows]),
             S=np.array([r[1] for r in rows]))
    print("\n已存 output/saddles_real_canon.npz")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    sd = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    main(n, sd)
