# -*- coding: utf-8 -*-
"""M6d-4 步骤14：幂次判决（MC 直积积分）。

A_exact(1) 由 15j_N 组装给出 = 2.8073e-4 + 1.2207e-5 i。
本脚本直接算  I(mu) = ∫ prod_{a=1..4} dg_a prod_{a<b} f_ab^mu,
    f_ab = <psi_ab| G_a^{-1} G_b | psi_ab>,  Haar 归一化 ∫dg=1, g_0=I。
mu=1 -> 指数 j·W；mu=2 -> 指数 j·2W。哪个等于 A_exact(1)，幂次即定。

Haar 采样：四元数 q 均匀分布在 S^3，g = q0 + i(q1 s1 + q2 s2 + q3 s3)。
"""
import os
import sys
import numpy as np

import cx_action as cx

PSI, PAIRS, NODES = cx.PSI, cx.PAIRS, cx.NODES


def rand_su2(n, rng):
    q = rng.normal(size=(n, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    G = np.zeros((n, 2, 2), complex)
    G[:, 0, 0] = q[:, 0] + 1j * q[:, 3]
    G[:, 1, 1] = q[:, 0] - 1j * q[:, 3]
    G[:, 0, 1] = 1j * q[:, 1] + q[:, 2]
    G[:, 1, 0] = 1j * q[:, 1] - q[:, 2]
    return G


def inv2(G):
    Gi = np.empty_like(G)
    Gi[:, 0, 0] = G[:, 1, 1]
    Gi[:, 1, 1] = G[:, 0, 0]
    Gi[:, 0, 1] = -G[:, 0, 1]
    Gi[:, 1, 0] = -G[:, 1, 0]
    return Gi


def sample_mean(n, mu, rng, chunk=200000):
    """返回 I(mu) 的 MC 估计与标准误。"""
    s1 = 0.0 + 0.0j
    s2 = 0.0 + 0.0j
    done = 0
    while done < n:
        c = min(chunk, n - done)
        G = {a: rand_su2(c, rng) for a in cx.FREE}
        G[0] = np.zeros((c, 2, 2), complex)
        G[0][:, 0, 0] = 1.0
        G[0][:, 1, 1] = 1.0
        Gi = {a: inv2(G[a]) for a in NODES}
        val = np.ones(c, complex)
        for (a, b) in PAIRS:
            psi = PSI[(a, b)]
            # M = Gi_a @ G_b
            M = np.einsum("nij,njk->nik", Gi[a], G[b])
            # f = psi^dag M psi  (vdot)
            f = (np.conj(psi)[0] * (M[:, 0, 0] * psi[0] + M[:, 0, 1] * psi[1])
                 + np.conj(psi)[1] * (M[:, 1, 0] * psi[0]
                                      + M[:, 1, 1] * psi[1]))
            val *= f ** mu
        s1 += val.sum()
        s2 += (np.abs(val) ** 2).sum()
        done += c
    mean = s1 / n
    var = np.abs(s2 / n - np.abs(mean) ** 2)
    se = np.sqrt(var / n)
    return mean, se


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
    rng = np.random.default_rng(20261223)
    d = np.load(os.path.join(cx.sa.ROOT, "output", "dense_lambda_run.npz"))
    A1 = d["re"][0] + 1j * d["im"][0]
    print(f"样本数 {n}")
    print(f"A_exact(j=1) = {A1:+.6e}   |A|={abs(A1):.4e}")
    for mu in (1, 2):
        m, se = sample_mean(n, mu, rng)
        print(f"mu={mu}: I = {m:+.6e}  |I|={abs(m):.4e}  "
              f"se={se:.2e}   |I/A|={abs(m)/abs(A1):.4e}  "
              f"arg(I/A)={np.angle(m/A1):+.3f}")


if __name__ == "__main__":
    main()
