# -*- coding: utf-8 -*-
"""M7a-1：两个规则 4-simplex 沿一个四面体胶合。

不增加耦合参数：W_double = W_A + W_B，两个顶点共享一个四面体群元，
整体只固定一次 SU(2) 规范。10+10 个面链接中，共享四面体的 4 个三角面
转为内部面；边界三角面数为 12，独立面链接总数为 16，面链接出现次数为 20。

检查：
1. 原点 level-0 鞍点在胶合后是否仍为驻点、是否产生 Hessian 零模；
2. 第二个 level-0 鞍点能否延拓为双胞腔驻点，以及其涨落谱；
3. 胶合曲率、Fibonacci 面数和二面积分支是否存在。

注意：这是振荡驻相作用量。实对称 Hessian 只用于局部零模/符号检查，
不把它冒充完整 Stokes/thimble 分析。
"""
from pathlib import Path

import numpy as np
from scipy.linalg import logm

import cx_action as cx

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output"
OUT.mkdir(exist_ok=True)

# A 的局部 0..4 -> 全局 0..4；B 的局部 0..4 -> 全局 4..8。
CELLS = (np.array([0, 1, 2, 3, 4]), np.array([4, 5, 6, 7, 8]))
NODES = tuple(range(9))
FREE = tuple(range(1, 9))
N = 24


def split(m):
    d = {0: np.zeros(3, complex)}
    for a in FREE:
        d[a] = np.asarray(m[3 * (a - 1):3 * a], complex)
    return d


def groups(m):
    d = split(m)
    return {a: cx.Gfun(d[a]) for a in NODES}


def W_grad(m):
    """双胞腔全纯 W 及解析梯度。规范仅固定全局节点 0。"""
    d = split(m)
    G = {a: cx.Gfun(d[a]) for a in NODES}
    dG = {a: cx.dGfun(d[a]) for a in FREE}
    g = np.zeros(N, complex)
    W = 0.0 + 0.0j
    for cell in CELLS:
        for (a, b) in cx.PAIRS:
            ga, gb = int(cell[a]), int(cell[b])
            psi = cx.PSI[(a, b)]
            Gia, Gib = np.linalg.inv(G[ga]), np.linalg.inv(G[gb])
            hab = np.vdot(psi, Gia @ G[gb] @ psi)
            W += np.log(hab)
            for node, is_left in ((ga, True), (gb, False)):
                if node == 0:
                    continue
                for k in range(3):
                    if is_left:
                        num = np.vdot(psi, -Gia @ dG[node][k] @ Gia @ G[gb] @ psi)
                    else:
                        num = np.vdot(psi, Gia @ dG[node][k] @ psi)
                    g[3 * (node - 1) + k] += num / hab
    return W, g


def W(m):
    return W_grad(m)[0]


def grad(m):
    return W_grad(m)[1]


def hessian(m, h=1e-5):
    """指数坐标中的复对称 Hessian；零模在局部坐标变换下不变。"""
    m = np.asarray(m, complex)
    g0 = grad(m)
    H = np.zeros((N, N), complex)
    for j in range(N):
        e = np.zeros(N, complex)
        e[j] = 1j * h
        H[:, j] = (grad(m + e) - g0) / (1j * h)
    return 0.5 * (H + H.T)


def newton(m0, tol=2e-10, maxit=100, bound=16.0):
    m = np.asarray(m0, complex).copy()
    res = float(np.abs(grad(m)).max())
    history = [res]
    for _ in range(maxit):
        if res < tol:
            return m, True, res, np.asarray(history)
        try:
            step = np.linalg.solve(hessian(m), grad(m))
        except np.linalg.LinAlgError:
            return m, False, res, np.asarray(history)
        if not np.all(np.isfinite(step)):
            return m, False, res, np.asarray(history)
        lam = 1.0
        accepted = False
        for _ in range(32):
            cand = m - lam * step
            if np.abs(cand).max() > bound or not np.all(np.isfinite(cand)):
                lam *= 0.5
                continue
            r2 = float(np.abs(grad(cand)).max())
            if np.isfinite(r2) and r2 < res * (1.0 + 1e-4):
                accepted = True
                break
            lam *= 0.5
        if not accepted:
            return m, False, res, np.asarray(history)
        m, res = cand, r2
        history.append(res)
    return m, res < 1e-8, res, np.asarray(history)


def m_from_group(U):
    """log U = i m.sigma/2 的主支指数坐标。"""
    L = logm(U)
    return np.array([-1j * (L[0, 1] + L[1, 0]),
                     L[0, 1] - L[1, 0],
                     -2j * L[0, 0]], complex)


def second_level_zero_start():
    """把第二个单胞腔 level-0 点作整体左规范变换后胶合。

    A 的共享节点为 G4；B 原规范中局部 0=I，故对 B 全部群元左乘 G4，
    使 B 的局部 0 与 A 的局部 4 相同。单胞腔 link 振幅对该左规范不变。
    """
    data = np.load(OUT / "saddles_real.npz")["m"]
    mg = None
    for m in data:
        S = cx.S(m)
        if abs(S.real) < 1e-7 and abs(S.imag - 1.229580) < 2e-5:
            mg = np.asarray(m, complex)
            break
    if mg is None:
        raise RuntimeError("找不到 Im S=1.229580 的第二个 level-0 单胞腔驻点")
    G = cx.groups(mg)
    Q = G[4]
    global_G = {a: G[a] for a in range(5)}
    for b in range(1, 5):
        global_G[4 + b] = Q @ G[b]
    # 全局 4 已经是 Q=G4；B 的局部 0 与它认同。
    global_G[4] = Q
    m0 = np.zeros(N, complex)
    for a in FREE:
        m0[3 * (a - 1):3 * a] = m_from_group(global_G[a])
    return mg, m0


def spectra(m, steps=(1e-4, 1e-5)):
    real_eigs, complex_eigs = [], []
    for h in steps:
        H = hessian(m, h=h)
        Hr = 0.5 * (H.real + H.real.T)
        real_eigs.append(np.linalg.eigvalsh(Hr))
        complex_eigs.append(np.linalg.eigvals(H))
    return np.asarray(real_eigs), np.asarray(complex_eigs)


def gradient_selftest():
    """随机复点解析梯度对拍中心有限差分。"""
    rng = np.random.default_rng(7)
    m = rng.normal(size=N) * 0.2 + 1j * rng.normal(size=N) * 0.1
    ga = grad(m)
    gn = np.zeros(N, complex)
    h = 1e-6
    for j in range(N):
        e = np.zeros(N, complex)
        e[j] = h
        gn[j] = (W(m + e) - W(m - e)) / (2 * h)
    absolute = float(np.abs(ga - gn).max())
    relative = float(absolute / np.abs(gn).max())
    return absolute, relative


def main():
    fd_abs, fd_rel = gradient_selftest()
    print(f"解析梯度/有限差分：max abs={fd_abs:.3e}, relative={fd_rel:.3e}")
    print("双胞腔：9 个独立四面体节点，固定 1 个整体规范，24 个变量")
    print("边界三角面=12，内部三角面=4，独立面链接=16，链接出现次数=20")
    delta = np.arccos(0.25)
    deficit = 2 * np.pi - 2 * delta
    print(f"规则胶合：单胞腔内二面角 delta={delta:.12f}，内部亏角={deficit:.12f} rad")

    origin = np.zeros(N, complex)
    go = float(np.abs(grad(origin)).max())
    print(f"\n原点：|grad W|={go:.3e}, W={W(origin)}")
    ro, co = spectra(origin)
    for h, w in zip((1e-4, 1e-5), ro):
        print(f"h={h:.1e}: max(Re eig)={w.max():+.10f}, "
              f"min|eig|={np.min(np.abs(w)):.10f}")
        print(np.array2string(w, precision=8, max_line_width=140))

    mg, start = second_level_zero_start()
    print(f"\n第二 level-0 点延拓起点：单胞腔 S={cx.S(mg)}")
    print(f"胶合起点 |grad W|={np.abs(grad(start)).max():.6e}")
    saddle, ok, res, hist = newton(start)
    print(f"Newton ok={ok}, residual={res:.3e}, iterations={len(hist)-1}")
    print(f"双胞腔 W={W(saddle)}, S={2*W(saddle)}")

    if ok:
        rs, cs = spectra(saddle)
        for h, w in zip((1e-4, 1e-5), rs):
            print(f"h={h:.1e}: max(Re eig)={w.max():+.10f}, "
                  f"min|eig|={np.min(np.abs(w)):.10f}")
            print(np.array2string(w, precision=8, max_line_width=140))
    else:
        rs = np.full((2, N), np.nan)
        cs = np.full((2, N), np.nan, complex)

    fib = np.array([1, 2, 3, 5, 8, 13, 21, 34, 55])
    for count, name in ((12, "boundary"), (4, "internal"), (16, "distinct links"),
                        (20, "link incidences"), (9, "tetrahedra")):
        print(f"{name}: {count}, Fibonacci={bool(np.any(fib == count))}")

    np.savez(
        OUT / "M7a-1_double_cell_gate.npz",
        gradient_fd_absolute=fd_abs,
        gradient_fd_relative=fd_rel,
        origin=origin,
        origin_gradient=go,
        origin_real_eigenvalues=ro,
        origin_complex_eigenvalues=co,
        single_second_level_zero=mg,
        double_start=start,
        double_saddle=saddle,
        double_newton_ok=ok,
        double_residual=res,
        double_newton_history=hist,
        double_real_eigenvalues=rs,
        double_complex_eigenvalues=cs,
        boundary_triangles=12,
        internal_triangles=4,
        distinct_links=16,
        link_incidences=20,
        tetrahedra=9,
        interior_dihedral=delta,
        internal_deficit=deficit,
    )


if __name__ == "__main__":
    main()
