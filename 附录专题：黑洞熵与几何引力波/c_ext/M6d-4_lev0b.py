# -*- coding: utf-8 -*-
"""M6d-4 步骤19（修正版）：level-0 = 原点 + 几何点及其 16 个符号翻转像。

要点
----
1. 「第三类」不是新驻点：|m_a| = 3.6470 = 2*pi - v* 的点是几何点在某些节点上
   做 G_a -> -G_a（m_a -> (2*pi-|m_a|)*n_a）的**符号翻转像**。
2. 但符号翻转像不能合并：单节点翻转时该节点 4 条 link 各变号、乘积变号 4 次
   = +1，故 exp(jW) 不变；而群元素不同 => 基本域 |m_a|<2*pi 内它们是互不
   相同的临界点，各有各的前因子。故几何族应有 2^4 = 16 个像，权重
   prod_a [jac(v*) + jac(2pi-v*)]，因 jac 两支不等，有效多重度 < 16。
3. 原点自身：翻转 -> -I 落在 |m|=2*pi 边界，jac=0，不贡献，故多重度 1。
"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TWO_PI = 2 * np.pi
VSTAR = 2 * np.arccos(0.25)


def haar_jac(dm):
    r = np.linalg.norm(np.asarray(dm).real)
    if r < 1e-8:
        return 1.0 / (16 * np.pi ** 2)
    return np.sin(r / 2) ** 2 / (4 * np.pi ** 2 * r ** 2)


def jac_prod(m):
    d = cx.split(m)
    return float(np.prod([haar_jac(d[a]) for a in cx.FREE]))


def flip_node(m, a):
    m = m.copy()
    v = m[3 * (a - 1):3 * (a - 1) + 3]
    r = np.linalg.norm(v)
    m[3 * (a - 1):3 * (a - 1) + 3] = (TWO_PI - r) * v / r
    return m


def main():
    d0 = np.load(os.path.join(OUT, "geom_vstar.npz"))
    m0, ok, res = cx.newton(d0["m"].astype(complex), tol=1e-13, maxit=300, bound=12.0)
    print(f"几何点（geom_vstar.npz）: ok={ok}  residual={res:.2e}")
    print("  |m_a| = " + " ".join(
        f"{np.linalg.norm(cx.split(m0)[a]):.6f}" for a in cx.FREE)
        + f"   (v* = {VSTAR:.6f})")
    W0 = cx.W(m0)
    print(f"  W = {W0:+.8f}")

    j1 = haar_jac(np.array([VSTAR, 0, 0]))
    j2 = haar_jac(np.array([TWO_PI - VSTAR, 0, 0]))
    print(f"\njac(v*) = {j1:.6e}   jac(2pi-v*) = {j2:.6e}   比 = {j2/j1:.6f}")
    print(f"有效多重度 (j1+j2)^4/j1^4 = {((j1+j2)/j1)**4:.6f}")

    imgs = []
    for mask in range(16):
        m = m0.copy()
        for i, a in enumerate(cx.FREE):
            if (mask >> i) & 1:
                m = flip_node(m, a)
        m, ok, rs = cx.newton(m, tol=1e-13, maxit=200, bound=12.0)
        if not ok:
            print(f"  mask {mask}: 未收敛 res={rs:.1e} —— 跳过")
            continue
        imgs.append(dict(mask=mask, m=m, W=cx.W(m),
                         det=np.linalg.det(-cx.hess_at(m)),
                         jp=jac_prod(m), res=rs))

    print(f"\n收敛的像: {len(imgs)} / 16")
    print(" mask  res      |m_a|                    jp           |det|        argdet   ImW")
    for r in imgs:
        nm = " ".join(f"{np.linalg.norm(cx.split(r['m'])[a]):.4f}" for a in cx.FREE)
        print(f"  {r['mask']:2d}  {r['res']:.0e}  {nm}  {r['jp']:.4e}  "
              f"{abs(r['det']):.6e}  {np.angle(r['det']):+.4f}  {r['W'].imag:+.4f}")

    dts = np.array([abs(r["det"]) for r in imgs])
    jps = np.array([r["jp"] for r in imgs])
    print(f"\n|det| 相对散布 {dts.max()/dts.min()-1:.3%}   （应恒等，超出即 hess_at 噪声）")
    print(f"jp 求和/jp(mask=0) = {jps.sum()/jps[0]:.4f}   "
          f"理论 {((j1+j2)/j1)**4:.4f}")

    # 原点
    mz = np.zeros(cx.N, complex)
    Wz = cx.W(mz)
    detz = np.linalg.det(-cx.hess_at(mz))
    Jz = jac_prod(mz)
    print(f"\n原点: W={Wz:+.1e}  |det|={abs(detz):.6e}  arg={np.angle(detz):+.4f}  jp={Jz:.4e}")

    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]

    def P(j, which):
        pre = (TWO_PI / j) ** 6
        s = 0j
        if "o" in which:
            s += pre / np.sqrt(detz) * Jz * np.exp(j * Wz)
        if "g1" in which:
            r = imgs[0]
            s += pre / np.sqrt(r["det"]) * r["jp"] * np.exp(j * r["W"])
        if "g16" in which:
            for r in imgs:
                s += pre / np.sqrt(r["det"]) * r["jp"] * np.exp(j * r["W"])
        return s

    print("\n j  |A_exact|    origin:|A_pred|  |C|   o+g1:|A_pred|  |C|   o+g16:|A_pred|  |C|")
    tab = {"o": [], "og1": [], "og16": []}
    for j, Ae in zip(js, A):
        po = P(j, "o"); p1 = P(j, "og1"); p16 = P(j, "og16")
        tab["o"].append(Ae / po); tab["og1"].append(Ae / p1); tab["og16"].append(Ae / p16)
        print(f"{j:2d} {abs(Ae):.4e}  {abs(po):.4e} {abs(tab['o'][-1]):.4f}  "
              f"{abs(p1):.4e} {abs(tab['og1'][-1]):.4f}  "
              f"{abs(p16):.4e} {abs(tab['og16'][-1]):.4f}")

    print("\n汇总 |C|:")
    for k in tab:
        C = np.abs(np.array(tab[k]))
        print(f"  {k:5s}: 中位 {np.median(C):.4f}  范围 {C.min():.4e}–{C.max():.4f}")
    Cg = np.abs(np.array(tab["og16"]))
    print(f"\n几何族（16 像）相对原点的贡献比 |A_geo16/A_origin| :")
    for j, Ae in zip(js, A):
        g = P(j, "g16"); o = P(j, "o")
        print(f"   j={j:2d}  {abs(g/o):.4f}  ∠{np.angle(g/o):+.4f}")


if __name__ == "__main__":
    main()
