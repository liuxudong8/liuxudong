# -*- coding: utf-8 -*-
"""M6d-4 步骤20：level-0 的宽搜索——统计 Re W = 0 的驻点总数与总前因子。

动机：level-0（Re W = 0，即 10 条 link 全部 |H_ab| = 1）是 Re W 的全局最大，
必须渐近主导。可数清的是
    原点（jp = 1.6081e-9）+ 几何点族（16 像，总 jp = 7.349e-10）
=> 总前因子 <= 1.457 x 原点  =>  |A_exact/A_pred| >= 0.686。
但实测 |C| 落在 [0.021, 0.46]，连这个上界都够不到。
本脚本从大量随机起点做 Newton，看 level-0 到底有多少个、总 jp 有多大。
"""
import os
import sys
import time
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TWO_PI = 2 * np.pi
FOUR_PI = 4 * np.pi


def haar_jac(dm):
    r = np.linalg.norm(np.asarray(dm).real)
    if r < 1e-8:
        return 1.0 / (16 * np.pi ** 2)
    return np.sin(r / 2) ** 2 / (4 * np.pi ** 2 * r ** 2)


def jac_prod(m):
    d = cx.split(m)
    return float(np.prod([haar_jac(d[a]) for a in cx.FREE]))


def reduce4pi(m):
    m = np.asarray(m, complex).copy()
    d = cx.split(m)
    for a in cx.FREE:
        v = d[a]
        r = np.linalg.norm(v)
        if r > 1e-12:
            v = v - np.round(r / FOUR_PI) * FOUR_PI * v / r
        m[3 * (a - 1):3 * (a - 1) + 3] = v
    return m


def main(n_start=1200, seed=11, tmax=200.0, re_floor=1e-6):
    rng = np.random.default_rng(seed)
    mz = np.zeros(cx.N, complex)
    J0 = jac_prod(mz)
    det0 = np.linalg.det(-cx.hess_at(mz, h=1e-4))
    print(f"原点基准: jp = {J0:.6e}  |det| = {abs(det0):.6e}", flush=True)

    t0 = time.time()
    lev = []          # (m, W, det, jp, g)
    tot = conv = 0
    for it in range(n_start):
        if time.time() - t0 > tmax:
            print(f"（时间到，跑了 {it} 个起点）", flush=True)
            break
        tot += 1
        # 起点：半径在对数尺度上取 0.3 .. 4.0，实/虚都随机
        rad = np.exp(rng.uniform(np.log(0.3), np.log(4.0)))
        v = rng.normal(size=3)
        v = v / np.linalg.norm(v) * rad
        m = np.zeros(cx.N, complex)
        for a in cx.FREE:
            w = rng.normal(size=3) + 1j * rng.normal(size=3)
            m[3 * (a - 1):3 * (a - 1) + 3] = w / np.linalg.norm(w) * rad \
                * np.exp(1j * rng.uniform(0, TWO_PI))
        m = reduce4pi(m)
        m, ok, res = cx.newton(m, tol=1e-11, maxit=120, bound=12.0)
        if not ok:
            continue
        conv += 1
        m = reduce4pi(m)
        W = cx.W(m)
        if abs(W.real) > re_floor:
            continue
        det = np.linalg.det(-cx.hess_at(m, h=1e-4))
        if not np.isfinite(det) or abs(det) < 1e-12:
            continue
        g = cx.groups(m)
        dup = any(max(np.abs(g[a2] - u[4][a2]).max() for a2 in cx.NODES) < 1e-7
                  for u in lev)
        if not dup:
            lev.append((m, W, det, jac_prod(m), g))

    lev.sort(key=lambda r: -r[3])
    print(f"\n起点 {tot}  收敛 {conv}  level-0 群元类 {len(lev)}  "
          f"用时 {time.time()-t0:.1f}s")
    print("  jp            jp/jp0     |det|       argdet     |m_a|")
    for (m, W, det, jp, g) in lev:
        nm = " ".join(f"{np.linalg.norm(cx.split(m)[a]):.4f}" for a in cx.FREE)
        print(f"  {jp:.4e}  {jp/J0:8.4f}  {abs(det):.6e}  {np.angle(det):+.4f}  {nm}")

    js = np.array([r[3] for r in lev])
    print(f"\n总 jp = {js.sum():.6e} = {js.sum()/J0:.4f} x 原点 jp")
    print(f"（旧账只算 原点+1 个几何代表：{1+3.7221e-11/J0:.4f} x；"
          f"16 像口径：{1+7.349e-10/J0:.4f} x）")
    print("=> |C| 的下界 1/(总 jp/原点 jp x sqrt 修正) ≈ "
          f"{1/(js.sum()/J0):.4f}")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    sd = int(sys.argv[2]) if len(sys.argv) > 2 else 11
    main(n_start=n, seed=sd)
