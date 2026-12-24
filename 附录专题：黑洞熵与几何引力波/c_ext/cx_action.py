# -*- coding: utf-8 -*-
"""复化作用量（全纯）+ 解析梯度。M6d-4 驻相点全局搜索的地基。

物理振幅（反平行规范，5 节点 = 4-simplex 的 5 个四面体，10 面）：

    A(j) = int prod_a dg_a  prod_{a<b} <psi_ab| g_a^{-1} g_b |psi_ab>^{2j}
         = int exp( j * S(m) ),      S(m) = 2 * sum_{a<b} log H_ab(m),
    H_ab(m) = <psi_ab| G_a^{-1} G_b |psi_ab>,   G_a = exp(i m_a.sigma/2),

psi_ab = ket(-n_ab)。gauge 固定节点 0：G_0 = I。

要点：
1. G(m) 是 m 的**整函数**（cos(theta/2)、sin(theta/2)/theta 都是 theta^2=m.m
   的整函数），故 G_a ∈ SL(2,C) 的解析延拓无分支问题。
2. H_ab 用 G_a^{-1}（不是 dagger），这是 <psi| 不作共轭的复化，全纯。
3. S 的值依赖 log 分支，但 Re S 与 grad S 不依赖；且整数 j 下
   exp(j*S) 对分支 (2*pi*i) 不变（j*4*pi*i*k -> 1）。故 saddle 判级与
   振幅相位均无分支歧义。
4. 与旧 su2_action.action 的关系：sa.action = S = 2*W，实 m 上逐位相等于
   S(m)。cx_action.S 在实 m 上应与之一致（模块自检里对拍）。
"""
import os
import sys

import numpy as np

import su2_action as sa

N = 12
FREE = sa.FREE  # (1,2,3,4)
NODES = sa.NODES

SIG1, SIG2, SIG3 = sa.SIG1, sa.SIG2, sa.SIG3
PAULI = sa.PAULI
EYE = sa.EYE

# 固定几何：10 个面的反平行法向与旋量
NORM = sa.NORM
PSI = {}
for _a in NODES:
    for _b in NODES:
        if _a < _b:
            PSI[(_a, _b)] = sa.ket(-NORM[_a][_b])
PAIRS = [(a, b) for a in NODES for b in NODES if a < b]


def _t_of(mv):
    mv = np.asarray(mv, complex)
    return np.dot(mv, mv)


def Gfun(mv):
    """exp(i mv.sigma/2) 的整函数形式，mv in C^3。"""
    mv = np.asarray(mv, complex)
    t = _t_of(mv)
    if abs(t) < 1e-8:
        c = 1.0 - t / 8.0 + t * t / 384.0
        so = 0.5 - t / 48.0 + t * t / 3840.0
    else:
        th = np.sqrt(t)
        c = np.cos(th / 2.0)
        so = np.sin(th / 2.0) / th
    ms = sum(mv[k] * PAULI[k] for k in range(3))
    return c * EYE + 1j * so * ms


def dGfun(mv):
    """dG/dmv_k, k=0,1,2（解析）。返回 (3,2,2) 复数组。"""
    mv = np.asarray(mv, complex)
    t = _t_of(mv)
    if abs(t) < 1e-8:
        c = 1.0 - t / 8.0
        so = 0.5 - t / 48.0
        dsdt = -1.0 / 48.0 + t / 1920.0
    else:
        th = np.sqrt(t)
        c = np.cos(th / 2.0)
        so = np.sin(th / 2.0) / th
        dsdt = c / (4.0 * t) - so / (2.0 * t)
    ms = sum(mv[k] * PAULI[k] for k in range(3))
    out = np.zeros((3, 2, 2), complex)
    for k in range(3):
        dck = -0.5 * mv[k] * so           # d/dv_k cos(theta/2) = -(v_k) sin/ (2 theta)
        dsk = 2.0 * mv[k] * dsdt          # d/dv_k [sin/theta], dt/dv_k = 2 v_k
        out[k] = dck * EYE + 1j * (dsk * ms + so * PAULI[k])
    return out


def split(m):
    m = np.asarray(m, complex)
    d = {0: np.zeros(3, complex)}
    for a in FREE:
        d[a] = m[3 * (a - 1):3 * (a - 1) + 3]
    return d


def groups(m):
    d = split(m)
    return {a: Gfun(d[a]) for a in NODES}


def link_amplitudes(m):
    """H_ab = <psi|G_a^{-1}G_b|psi>。"""
    G = groups(m)
    H = {}
    for (a, b) in PAIRS:
        psi = PSI[(a, b)]
        Gi = np.linalg.inv(G[a])
        H[(a, b)] = np.vdot(psi, Gi @ G[b] @ psi)
    return H, G


def W(m):
    """W(m) = sum log H_ab（主支）。Re W 与分支无关。"""
    H, _ = link_amplitudes(m)
    return sum(np.log(H[p]) for p in PAIRS)


def S(m):
    """S = 2W（= 实 m 上旧 su2_action.action 的值）。"""
    return 2.0 * W(m)


def grad_W(m, analytic=True):
    """dW/dm_k（12 复分量）。analytic=True 用解析式。"""
    if not analytic:
        h = 1e-6
        g = np.zeros(N, complex)
        m = np.asarray(m, complex)
        for i in range(N):
            ep = m.copy(); ep[i] += h
            em = m.copy(); em[i] -= h
            g[i] = (W(ep) - W(em)) / (2 * h)
        return g

    H, G = link_amplitudes(m)
    d = split(m)
    dGs = {a: dGfun(d[a]) for a in FREE}
    g = np.zeros(N, complex)
    for (a, b) in PAIRS:
        psi = PSI[(a, b)]
        Gi_a = np.linalg.inv(G[a])
        Gi_b = np.linalg.inv(G[b])
        hab = H[(a, b)]
        for a2 in (a, b):
            if a2 == 0:
                continue              # gauge 节点固定
            for k in range(3):
                if a2 == a:
                    num = np.vdot(psi, -Gi_a @ dGs[a][k] @ Gi_a @ G[b] @ psi)
                else:
                    num = np.vdot(psi, Gi_a @ dGs[b][k] @ psi)
                g[3 * (a2 - 1) + k] += num / hab
    return g


def grad_S(m):
    return 2.0 * grad_W(m)


def hess_W(m, h=1e-6):
    """Hessian d^2W/dm_i dm_j（复对称）。全纯函数用复步长微分，机器精度。"""
    m = np.asarray(m, complex)
    Hh = np.zeros((N, N), complex)
    g0 = grad_W(m)
    for j in range(N):
        mj = m.copy(); mj[j] += 1j * h
        Hh[:, j] = (grad_W(mj) - g0) / (1j * h)
    Hh = 0.5 * (Hh + Hh.T)
    return Hh


def newton(m0, tol=1e-11, maxit=120, bound=9.0):
    """复 Newton 解 grad W = 0。返回 (m, ok, res)。bounded，防跑飞。"""
    m = np.asarray(m0, complex).copy()
    try:
        res = np.abs(grad_W(m)).max()
    except np.linalg.LinAlgError:
        return m, False, np.inf
    for _ in range(maxit):
        if res < tol:
            return m, True, res
        try:
            J = hess_W(m)
            step = np.linalg.solve(J, grad_W(m))
        except np.linalg.LinAlgError:
            return m, False, res
        if not np.all(np.isfinite(step)):
            return m, False, res
        lam = 1.0
        ok_step = False
        for _t in range(30):
            cand = m - lam * step
            if np.abs(cand).max() > bound or not np.all(np.isfinite(cand)):
                lam *= 0.5
                continue
            try:
                r2 = np.abs(grad_W(cand)).max()
            except np.linalg.LinAlgError:
                lam *= 0.5
                continue
            if np.isfinite(r2) and r2 < res * (1.0 + 1e-4):
                ok_step = True
                break
            lam *= 0.5
        if not ok_step:
            break
        m = cand
        res = r2
    return m, res < 1e-9, res


def gkey(m):
    """群元表示，用于去重（对每节点整体符号不敏感）。"""
    return groups(m)


def W_at(m, delta):
    """以临界点 m 为基点的右乘局部坐标：g_a = G_a(m) * exp(i delta_a.sigma/2)。

    这是"在临界点处的法坐标"，delta=0 即该点；Haar 测度在 delta=0 处
    Jacobian = 1，故 Gaussian 前因子只由这里的 Hessian 决定，
    与 m 的参数化分支（m -> m+4pi n、m -> -m、对跖映射）无关。
    """
    G = groups(m)
    d = {0: np.zeros(3, complex)}
    for a in FREE:
        d[a] = np.asarray(delta[3 * (a - 1):3 * (a - 1) + 3], complex)
    U = {a: Gfun(d[a]) for a in NODES}
    W = 0.0 + 0j
    for (a, b) in PAIRS:
        psi = PSI[(a, b)]
        W += np.log(np.vdot(psi, np.linalg.inv(U[a]) @ np.linalg.inv(G[a])
                            @ G[b] @ U[b] @ psi))
    return W


def grad_W_at(m, delta, h=1e-4):
    """dW/ddelta，**中心复步**：(W(d+ih)-W(d-ih))/(2ih)。

    M6d-36：旧版是前向差分 (W(d+ih)-W(d))/(ih)，误差 O(h)，且二阶差分再除一次 h
    会把舍入放大到 1e-3 量级 —— 使 |det(-2H)| 带 0.3%~0.5% 系统误差
    （原点 11.4945 vs 收敛值 11.4625631699）。中心版本误差 O(h^2)，无相消放大。
    """
    out = np.zeros(N, complex)
    for i in range(N):
        e = np.zeros(N, complex); e[i] = 1j * h
        out[i] = (W_at(m, delta + e) - W_at(m, delta - e)) / (2j * h)
    return out


def hess_at(m, h=1e-4, hin=None):
    """临界点处的法坐标 Hessian（与参数化分支无关）。

    M6d-36：内外两层都改中心差分。h=1e-4 时 |det(-2H)| 在 h=1e-3..3e-5 上一致到 1e-6。
    已验：tr H = -8（与 m、与几何无关，7 个点）。
    """
    if hin is None:
        hin = h
    Hh = np.zeros((N, N), complex)
    for j in range(N):
        e = np.zeros(N, complex); e[j] = 1j * h
        Hh[:, j] = (grad_W_at(m, e, h=hin) - grad_W_at(m, -e, h=hin)) / (2j * h)
    return 0.5 * (Hh + Hh.T)


def same_pt(m1, m2, tol=1e-6):
    g1, g2 = groups(m1), groups(m2)
    if max(np.abs(g1[a] - g2[a]).max() for a in NODES) < tol:
        return True
    # 单节点符号翻转（m -> m + 4*pi*n 给出 G -> +-G）
    for mask in range(1, 32):
        ok = True
        for a in NODES:
            s = -1.0 if (mask >> a) & 1 else 1.0
            if np.abs(s * g1[a] - g2[a]).max() > tol:
                ok = False
                break
        if ok:
            return True
    return False


if __name__ == "__main__":
    m0 = np.zeros(N)
    print("S(0)   =", S(m0))
    print("W(0)   =", W(m0))
    print("grad(0) 模 =", np.abs(grad_W(m0)).max())

    rng = np.random.default_rng(7)
    # 实 m：完整解析式 vs 旧模块（含 log 主支一致性）
    for _ in range(5):
        mr = rng.normal(size=N) * 1.2
        print("实m 对拍  S_new - S_old =",
              f"{abs(S(mr) - sa.action(mr)):.2e}",
              " (Im 差也应在分支跳变处为 2*pi*2 倍数)",
              f"{ (S(mr) - sa.action(mr)).imag:.2e}")
    # 解析梯度 vs 有限差分
    for _ in range(3):
        mr = rng.normal(size=N) * 1.2 + 1j * rng.normal(size=N) * 0.7
        ga = grad_W(mr, analytic=True)
        gn = grad_W(mr, analytic=False)
        print("grad 解析 vs FD 相对偏差 =",
              f"{np.abs(ga - gn).max() / max(np.abs(gn).max(), 1e-30):.2e}")
