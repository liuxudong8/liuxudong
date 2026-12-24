# -*- coding: utf-8 -*-
"""M6d-37：Q3 相对相位的误差棒（此前从未算过，只有点估计）。

给定 phi，模型对 c 是线性的，所以参数协方差可以直接拿：
    sigma^2 = SSE/(N - 2*K),  Cov = sigma^2 (M^H M)^-1
再 MC 传播到 arg(c1/c0) 与 |c1/c0|。目的只有一个：0.0060 rad 这个差
到底是不是"没命中"，还是"这个比较本来就只有几度分辨力"。
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
THETA = 1.2296
OM = 10 * np.arccos(-0.25)
PHI_OM = OM % (2 * np.pi)
RNG = np.random.default_rng(20261225)


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    return j, (np.asarray(d["re"]) + 1j * np.asarray(d["im"])) * j ** 6


def design(j, phi, theta, order):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        cols.append(w * np.exp(1j * phi * j))
        cols.append(w * np.exp(1j * (phi + theta) * j))
    return np.stack(cols, 1)


def fit_real(y, j, phi, theta, order):
    M = design(j, phi, theta, order)
    W = np.concatenate([np.hstack([M.real, -M.imag]),
                        np.hstack([M.imag, M.real])], 0)   # 20xK and 20xK
    b = np.concatenate([y.real, y.imag])
    sol, *_ = np.linalg.lstsq(W, b, rcond=None)
    r = b - W @ sol
    n, kk = W.shape
    K = kk // 2
    s2 = float(r @ r) / (n - kk)
    cov = s2 * np.linalg.inv(W.T @ W)
    rel = np.sqrt(np.mean(abs(y - M @ (sol[:K] + 1j * sol[K:])) ** 2)
                  / np.mean(abs(y) ** 2))
    return sol, cov, rel, K


def ratio_stats(sol, cov, k, nmc=20000):
    L = np.linalg.cholesky(cov + 1e-300 * np.eye(len(sol)))
    s = sol[:, None] + L @ RNG.standard_normal((len(sol), nmc))
    # 列排布：前 K 列 Re(c)，后 K 列 Im(c)；c[0]=module A, c[1]=module B
    cA = s[0] + 1j * s[k]
    cB = s[1] + 1j * s[k + 1]
    ph = np.angle(cB / cA)
    rr = abs(cB) / abs(cA)
    return ph, rr


def main():
    j, y = load()
    inv = np.load(os.path.join(OUT, "saddle_inventory.npz"))
    f = np.load(os.path.join(OUT, "c1_nextorder.npz"))
    d0 = np.linalg.det(-2.0 * cx.hess_at(np.zeros(cx.N, complex)))
    S, ms = inv["S"], inv["m"]
    lev0 = [i for i in range(len(S)) if abs(S[i].real) < 1e-6]
    i1 = [i for i in lev0 if abs(S[i].imag) > 1e-6][0]
    d1 = np.linalg.det(-2.0 * cx.hess_at(np.asarray(ms[i1], complex)))
    pred = 0.5 * (np.angle(d0) - np.angle(d1))
    rho_pred = float(np.sqrt(abs(complex(f["det0"])) / abs(complex(f["detg"]))))
    print(f"鞍点预言: arg(c1/c0) = {pred:+.6f}   |c1/c0| = {rho_pred:.6f}")
    print(f"           (arg det0 = {np.angle(d0):+.6f}, arg det1 = {np.angle(d1):+.6f})")
    print(f"           arg det0+arg det1 = {np.angle(d0)+np.angle(d1):+.2e}, "
          f"|d0|/|d1|-1 = {abs(d0)/abs(d1)-1:+.2e}\n")

    print(f"{'order':>5} {'phi*':>8} {'rel':>7} {'arg(c1/c0)':>12} {'+-1s':>8} "
          f"{'gap/sigma':>10} {'|c1/c0|':>9} {'+-1s':>7} {'P(|gap|>obs)':>12}")
    out = {}
    for order in (1, 2, 3):
        best = (9.0, None)
        for p in np.linspace(0, 2 * np.pi, 2400, endpoint=False):
            _, _, rel, k = fit_real(y, j, p, THETA, order)
            if rel < best[0]:
                best = (rel, p)
        rel, phi = best
        sol, cov, _, k = fit_real(y, j, phi, THETA, order)
        ph, rr = ratio_stats(sol, cov, k)
        ph0 = float(np.angle(sol[1] + 1j * sol[k + 1]) - np.angle(sol[0] + 1j * sol[k]))
        sp = float(ph.std())
        gap = ph0 - pred
        frac = float(np.mean(abs(ph - pred) > abs(gap)))
        out[order] = (phi, rel, ph0, sp, gap, float(rr.mean()), float(rr.std()), frac)
        print(f"{order:5d} {phi:8.4f} {rel:7.2%} {ph0:+12.4f} {sp:8.4f} "
              f"{gap/sp:+10.2f} {rr.mean():9.4f} {rr.std():7.4f} {frac:12.3f}")
        q = np.percentile(ph, [5, 16, 50, 84, 95])
        qr = np.percentile(rr, [5, 16, 50, 84, 95])
        print("      ph 分位 5/16/50/84/95: " + " ".join(f"{v:+.4f}" for v in q)
              + f"  [84-16 半宽 {(q[3]-q[1])/2:.4f}]")
        print("      rr 分位 5/16/50/84/95: " + " ".join(f"{v:.4f}" for v in qr)
              + f"  [84-16 半宽 {(qr[3]-qr[1])/2:.4f}]")

    # 固定 phi = omega mod 2pi 的对照（不做 phi 扫描，看结论是否依赖 phi*）
    print(f"\n固定 phi = omega mod 2pi = {PHI_OM:.4f}:")
    for order in (1, 2, 3):
        sol, cov, rel, k = fit_real(y, j, PHI_OM, THETA, order)
        ph, rr = ratio_stats(sol, cov, k)
        ph0 = float(np.angle(sol[1] + 1j * sol[k + 1]) - np.angle(sol[0] + 1j * sol[k]))
        print(f"  order={order}: rel={rel:7.2%}  arg={ph0:+.4f}+-{ph.std():.4f}  "
              f"gap={ph0-pred:+.4f} ({(ph0-pred)/ph.std():+.1f}s)  "
              f"|c1/c0|={rr.mean():.4f}+-{rr.std():.4f}")

    o = out[1]
    print(f"\n判据: 0.0060 rad = {abs(o[4]):.4f} rad ({abs(o[4])*180/np.pi:.2f} deg)"
          f" ; 1 sigma = {o[3]*180/np.pi:.2f} deg ; gap = {o[4]/o[3]:+.2f} sigma")
    print(f"      同阶 |c1/c0| - rho_pred = {o[5]-rho_pred:+.4f} "
          f"(= {(o[5]-rho_pred)/o[6]:+.1f} sigma)")

    np.savez(os.path.join(OUT, "M6d-37_q3_cov.npz"),
             pred=pred, rho_pred=rho_pred,
             orders=np.array([1, 2, 3]),
             vals=np.array([[out[k][i] for i in range(8)] for k in (1, 2, 3)]))


if __name__ == "__main__":
    main()