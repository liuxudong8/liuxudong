# -*- coding: utf-8 -*-
"""M6d-4：level-0 第二支（Im W = -0.614790 那一支）是否存在？（MD §17）

数据要的两个模：Im W = +0.614790 与 -0.614790（mod 2pi），Re W = 0，等幅。
本脚本：
  A. 几何点逐 link 的 arg H_ab（看符号结构）；
  B. 对几何点做 3 类像：m -> -m；|m_a| -> 2pi-|m_a|（径向反射）；|m_a| -> |m_a|+2pi（符号翻转像），
     每个都算 canonical（principal log）W，打印 Re/Im；
  C. 小规模随机 level-0 搜索，按 canonical Im W 分组统计。
判据：Im W 只在 mod 2pi 下有意义（整数 j 下 exp(ijW) 不变）。
"""
import os
import sys
import time
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TP = 2 * np.pi
TGT = 0.614790102


def imw(m):
    W = cx.W(m)
    return W, W.imag - TP * np.round(W.imag / TP)


def show(tag, m):
    g = np.abs(cx.grad_W(m)).max()
    W, im = imw(m)
    print(f"  {tag:26s} grad={g:.1e}  ReW={W.real:+.8f}  ImW={W.imag:+.8f}  (mod2pi {im:+.8f})")


def images(m):
    d = cx.split(m)
    out = {}
    mm = m.copy()
    for a in cx.FREE:
        mm[3 * (a - 1):3 * (a - 1) + 3] *= -1
    out["m -> -m (全反)"] = mm
    for a in cx.FREE:
        v = mm.copy()
        dv = cx.split(v)
        v[3 * (a - 1):3 * (a - 1) + 3] = -dv[a]
        out[f"node {a} 反"] = v
    # 符号翻转像：G_a -> -G_a 等价 |m_a| -> |m_a| + 2pi
    for a in cx.FREE:
        v = m.copy()
        dv = cx.split(v)
        r = np.linalg.norm(dv[a])
        v[3 * (a - 1):3 * (a - 1) + 3] = (dv[a] / r) * (r + TP)
        out[f"node {a} 符号翻转"] = v
    # 径向反射到另一支 2pi-|m|
    for a in cx.FREE:
        v = m.copy()
        dv = cx.split(v)
        r = np.linalg.norm(dv[a])
        v[3 * (a - 1):3 * (a - 1) + 3] = (dv[a] / r) * (TP - r)
        out[f"node {a} 径向反射"] = v
    return out


def main(n_start=400, seed=23, tmax=200.0):
    g = np.load(os.path.join(OUT, "geom_vstar.npz"))
    m0 = np.asarray(g["m"], complex).reshape(12)
    print("=== A. 几何点逐 link 相位 ===")
    H, G = cx.link_amplitudes(m0)
    tot = 0.0
    for p in cx.PAIRS:
        a = np.angle(H[p])
        tot += a
        print(f"  link {p}:  |H|={abs(H[p]):.9f}  arg={a:+.6f}")
    print(f"  sum arg = {tot:+.9f}   ImW={cx.W(m0).imag:+.9f}  ReW={cx.W(m0).real:+.2e}")

    print("\n=== B. 几何点的像（canonical 分支） ===")
    show("原几何点", m0)
    for tag, mm in images(m0).items():
        show(tag, mm)

    print("\n=== C. 随机 level-0 搜索（canonical ImW 分组） ===")
    rng = np.random.default_rng(seed)
    found = []
    t0 = time.time()
    conv = 0
    for it in range(n_start):
        if time.time() - t0 > tmax:
            print(f"  (时间到 {it} 起点)")
            break
        rad = np.exp(rng.uniform(np.log(0.3), np.log(4.0)))
        m = np.zeros(cx.N, complex)
        for a in cx.FREE:
            w = rng.normal(size=3) + 1j * rng.normal(size=3)
            m[3 * (a - 1):3 * (a - 1) + 3] = w / np.linalg.norm(w) * rad * np.exp(1j * rng.uniform(0, TP))
        m, ok, res = cx.newton(m, tol=1e-11, maxit=120, bound=12.0)
        if not ok:
            continue
        conv += 1
        W = cx.W(m)
        if abs(W.real) > 1e-6:
            continue
        im = W.imag - TP * np.round(W.imag / TP)
        dup = any(abs(im - f[1]) < 1e-6 and np.abs(cx.split(m)[1] - cx.split(f[0])[1]).max() < 1e-6 for f in found)
        if not dup:
            found.append((m, im, W))
            print(f"  #{len(found)-1}: ReW={W.real:+.1e} ImW={W.imag:+.6f} (mod2pi {im:+.6f}) "
                  f"|m|={' '.join(f'{np.linalg.norm(cx.split(m)[a]):.4f}' for a in cx.FREE)}")
    print(f"  起点 {n_start} 收敛 {conv} level-0 类 {len(found)}  用时 {time.time()-t0:.0f}s")
    print(f"\n  目标值 ±{TGT:.6f}: 命中 {sum(1 for f in found if abs(abs(f[1])-TGT) < 1e-4)} 个")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    main(n_start=n)
