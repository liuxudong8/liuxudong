# -*- coding: utf-8 -*-
"""M6d-4 步骤15：几何点需要哪个转角？（一维解析扫描）

几何点判据（步骤14 的引理）：|f_ab| = 1 对全部 10 条 link。
在正则 4-simplex 上，由对称性每节点转角相同：m_a = v * n_a0（轴 = 与节点 0 共享面的法向）。
于是只剩一个参数 v。若几何点存在，则存在 v* 使全部 |f| = 1。

同时给出：v* 处的 Im S（应 = ±omega = ±10*arccos(-1/4)）。
"""
import numpy as np

import cx_action as cx

ALPHA = np.arccos(-0.25)
OM = 10 * ALPHA


def axes():
    ax = {}
    for a in cx.FREE:
        ax[a] = np.asarray(cx.sa.NORM[a][0], float)   # 与节点 0 共享面的法向
    return ax


def m_of(v, ax):
    m = np.zeros(cx.N)
    for a in cx.FREE:
        m[3 * (a - 1):3 * a] = v * ax[a]
    return m


def spread(v, ax):
    m = m_of(v, ax)
    f = np.abs([cx.link_amplitudes(m)[0][p] for p in cx.PAIRS])
    return np.abs(1 - f).max(), f, cx.S(m)


def main():
    ax = axes()
    print(f"alpha = arccos(-1/4) = {ALPHA:.6f},  omega = {OM:.6f}")
    print("轴 = 每节点与节点 0 共享面的法向\n")

    vs = np.linspace(0.05, np.pi * 1.2, 2400)
    sp = np.array([spread(v, ax)[0] for v in vs])
    k = np.argmin(sp)
    print(f"扫描 |f| 最大偏差的最小值: {sp[k]:.3e} @ v = {vs[k]:.6f}")
    # 细化
    lo, hi = max(vs[k] - 0.02, 0), vs[k] + 0.02
    vv = np.linspace(lo, hi, 4000)
    ss = np.array([spread(v, ax)[0] for v in vv])
    kk = np.argmin(ss)
    vst = vv[kk]
    d, f, S = spread(vst, ax)
    print(f"细化: v* = {vst:.6f}  max|1-|f|| = {ss[kk]:.3e}")
    print(f"  v*/alpha = {vst/ALPHA:.6f}   v*/(alpha/2) = {vst/(ALPHA/2):.6f}")
    print(f"  |f| = " + " ".join(f"{x:.4f}" for x in f))
    print(f"  S = {S.real:+.6f} {S.imag:+.6f}i   Im S/omega = {S.imag/OM:+.6f}")

    # 几个"名义"角度处的偏差，用于对照
    print("\n名义角度处的 |f| 偏差：")
    for name, v in (("alpha", ALPHA), ("alpha/2", ALPHA / 2),
                    ("arccos(-1/3)", np.arccos(-1/3)),
                    ("arccos(1/3)", np.arccos(1/3)),
                    ("pi-alpha", np.pi - ALPHA), ("v*", vst)):
        d, f, S = spread(v, ax)
        print(f"  {name:14s} v={v:.6f}  max|1-|f||={d:.4e}  "
              f"Im S={S.imag:+9.4f}  Im S/omega={S.imag/OM:+.4f}")

    # 若存在解，检查梯度
    m = m_of(vst, ax)
    print(f"\nv* 处的 |grad| = {np.abs(cx.grad_W(m)).max():.3e}")
    hess = -2.0 * cx.hess_at(m)
    print(f"det(-H_S) = {np.linalg.det(hess):.4e}  |det| = {abs(np.linalg.det(hess)):.4e}")
    np.savez(cx.sa.ROOT + r"\output\geom_vstar.npz", m=m, v=vst, S=S)


if __name__ == "__main__":
    main()
