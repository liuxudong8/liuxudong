# -*- coding: utf-8 -*-
"""M6d-12：用 psi=arg A mod pi 的 j-线性系数去反查鞍点配对。

问题（M6d-11 §2 留下）：若 A 的主导是两支非共轭鞍点 sigma, sigma'，
则 arg A 的 j-线性系数 = (Im S_sigma + Im S_sigma')/2（S 口径）。
实测 psi = +0.043454181。故问：26 类里是否存在这样的配对？

同时给出"反解表"：要解释 psi，每个类的伙伴必须落在 Im S = 2psi - ImS_i (mod 2pi)，
再看最近的现有类差多远。
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
PSI = 0.04345418075273


def load_classes():
    pts = []
    for f, key in (("saddles_real.npz", "m"), ("saddles_complex.npz", "m"),
                   ("saddles_wide.npz", "m")):
        p = os.path.join(OUT, f)
        if os.path.exists(p):
            pts += [np.asarray(m, complex) for m in np.load(p)[key]]
    good = [m for m in pts if np.abs(cx.grad_W(m)).max() < 1e-6]
    cls = []
    for m in good:
        for c in cls:
            if cx.same_pt(m, c[0], tol=1e-5):
                c.append(m)
                break
        else:
            cls.append([m])
    return good, cls


def wrap(x, per):
    """把 x 折到 [-per/2, per/2)"""
    return (x + per / 2.0) % per - per / 2.0


def main():
    good, cls = load_classes()
    print(f"[0] 梯度合格点 {len(good)}，群元真去重后 {len(cls)} 类\n")
    rows = []
    for c in cls:
        S = cx.S(c[0])
        rows.append((S.real, S.imag, len(c), c[0]))
    rows.sort(key=lambda r: (r[1], -r[0]))

    print("[1] 类表（按 Im S 升序；S 口径，指数 j*S）")
    print("  #     Re S      Im S      ImS mod 2pi   重数")
    ims = []
    for k, (re, im, cnt, m) in enumerate(rows):
        ims.append(im)
        print(f" {k:2d} {re:+9.5f} {im:+10.6f} {wrap(im,2*np.pi):+12.6f} {cnt:4d}")

    ims = np.array(ims)
    neg = [(k, ims[k]) for k in range(len(ims)) if ims[k] < -1e-9]
    print(f"\n[2] Im S < 0 的类：{len(neg)} 个 -> {[f'{v:+.4f}' for _,v in neg]}")
    print("    按 e^{-j ImS} 它们随 j 增长；除 n_sigma=0 外，按 Re S 排序的框架作废。")

    # ---- [3] 直接配对检索：avg = (ImSi+ImSj)/2 是否 ≡ ±psi (mod pi)
    print(f"\n[3] 配对检索：目标 avg = psi = {PSI:+.9f}（模 pi，允许 ±）")
    best = []
    n = len(ims)
    for i in range(n):
        for j in range(i+1, n):
            avg = 0.5 * (ims[i] + ims[j])
            for sgn in (+1, -1):
                d = abs(wrap(avg - sgn * PSI, np.pi))
                best.append((d, i, j, avg, sgn))
    best.sort()
    print("  最接近的 8 对：")
    print("    |偏差|      #i  #j     ImSi       ImSj       avg       符号  avg mod pi")
    for d, i, j, avg, sgn in best[:8]:
        print(f"    {d:9.6f}  {i:3d} {j:3d} {ims[i]:+10.5f} {ims[j]:+10.5f} "
              f"{avg:+10.6f}   {sgn:+d}   {wrap(avg,np.pi):+.6f}")
    if best[0][0] < 1e-6:
        print("  ==> 命中：psi 有一个精确配对")
    else:
        print(f"  ==> 无命中。最接近者偏差 {best[0][0]:.6f} rad = "
              f"{np.degrees(best[0][0]):.3f} deg，已是 {best[0][0]/PSI:.2f} 倍 psi 本身")

    # ---- [4] 反解表：每个类需要的伙伴位置
    print("\n[4] 反解表：能解释 psi 的伙伴必须落在 ImS_partner = 2psi - ImSi (mod 2pi)")
    print("  #    ImS_i      需求值(折回)     最近类(ImS)     差距")
    uniq = np.array(sorted(set(np.round(ims, 9))))
    for k in range(n):
        need = wrap(2 * PSI - ims[k], 2 * np.pi)
        dists = np.abs(wrap(uniq - need, 2 * np.pi))
        t = int(np.argmin(dists))
        print(f" {k:2d} {ims[k]:+11.6f} {need:+14.6f} {uniq[t]:+14.6f} {dists[t]:10.6f}")

    # ---- [5] 若指数其实是 j*W = j*S/2（旧口径），目标变成 avg(ImW) = psi
    print("\n[5] 若指数为 j*S (本文 §13.1 的 MC 判决)，目标已如 [3]；")
    print("    若指数为 j*S/2，则需 avg(ImS)/2 = psi，即 avg(ImS) = 2psi：")
    best2 = []
    for i in range(n):
        for j in range(i+1, n):
            avg = 0.5 * (ims[i] + ims[j])
            for sgn in (+1, -1):
                best2.append((abs(wrap(avg - 2 * sgn * PSI, np.pi)), i, j, avg))
    best2.sort()
    for d, i, j, avg in best2[:3]:
        print(f"    偏差 {d:.6f}  ({i},{j}) avg={avg:+.6f}  目标 {2*PSI:+.6f}")

    np.savez(os.path.join(OUT, "psi_pairing.npz"),
             imS=ims,
             reS=np.array([r[0] for r in rows]),
             mult=np.array([r[2] for r in rows]),
             psi=PSI, best=np.array(best[:20], dtype=object))
    print("\n已写", os.path.join(OUT, "psi_pairing.npz"))


if __name__ == "__main__":
    main()