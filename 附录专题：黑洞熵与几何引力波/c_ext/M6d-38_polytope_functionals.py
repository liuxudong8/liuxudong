# -*- coding: utf-8 -*-
"""M6d-38：给"选载体"一个问题：有没有任何无参数几何泛函能选出多胞体？

候选：3D 五个柏拉图立体 + 4D 五个正则多胞体（5/8/16/24/600-cell），全部单位外接球。
泛函（都不含可调参数）：
  F1 covering radius rho，用"同 N 随机点集的 rho"归一 → rho/rho_rand（<1 优于随机）
  F2 设计强度 t*（球面上前 t 阶矩精确各向同性的最大 t），整数
  F3 体积分数 V/V_ball（"离球多近"= 最朴素的"致密"）
  F4 顶点间 |cos| 的取值集合（判"代数干净度"）
关键问题不是"谁赢"，而是：这些泛函是否随 N 单调。若单调，则它们没有选择能力。
"""
import itertools
import os

import numpy as np
from scipy.spatial import ConvexHull

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
RNG = np.random.default_rng(20261225)
NDIR = 40000
TOL = 1e-10


def sgn(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def norm(V):
    V = np.asarray(V, float)
    return V / np.linalg.norm(V, axis=1, keepdims=True)


def vertices():
    phi = (1 + 5 ** 0.5) / 2
    P = {}
    # ---- 3D ----
    t = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    P["3D tetra(A4)"] = norm(t)
    P["3D cube(Oh)"] = norm(list(itertools.product((1, -1), repeat=3)))
    P["3D octa(Oh)"] = norm(np.vstack([np.eye(3), -np.eye(3)]))
    ic = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            ic += [(0, s1 * 1, s2 * phi), (s1 * 1, s2 * phi, 0), (s2 * phi, 0, s1 * 1)]
    P["3D icosa(Ih)"] = norm(ic)
    dd = list(itertools.product((1, -1), repeat=3))
    for s1 in (1, -1):
        for s2 in (1, -1):
            dd += [(0, s1 / phi, s2 * phi), (s1 / phi, s2 * phi, 0), (s2 * phi, 0, s1 / phi)]
    P["3D dodeca(Ih)"] = norm(dd)
    # ---- 4D ----
    E = np.eye(5)
    X = E - E.mean(0)
    _, _, Vt = np.linalg.svd(X, full_matrices=False)
    P["4D 5cell(A4)"] = norm(X @ Vt[:4].T)
    P["4D 8cell(B4)"] = norm(list(itertools.product((1, -1), repeat=4)))
    P["4D 16cell(B4)"] = norm(np.vstack([np.eye(4), -np.eye(4)]))
    q = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (1, -1):
                for s2 in (1, -1):
                    v = np.zeros(4)
                    v[i], v[j] = s1, s2
                    q.append(v)
    P["4D 24cell(F4)"] = norm(q)
    pts = []
    for s in itertools.product((1, -1), repeat=4):
        pts.append(np.array(s) * 0.5)
    pts += list(np.eye(4)) + list(-np.eye(4))
    base = np.array([phi / 2, 0.5, 0.5 / phi, 0.0])
    for p in itertools.permutations(range(4)):
        if sgn(p) != 1:
            continue
        for sg in itertools.product((1, -1), repeat=3):
            v = base.copy()
            v[:3] *= np.array(sg)
            pts.append(v[list(p)])
    V6 = norm(pts)
    P["4D 600cell(H4)"] = V6
    return P


def sphere_dirs(d, n):
    u = RNG.standard_normal((n, d))
    return u / np.linalg.norm(u, axis=1, keepdims=True)


def covering(V, U):
    m = (U @ V.T).max(1)
    return float(np.arccos(np.clip(m, -1, 1)).max()), U[int(np.argmax(np.arccos(np.clip(m, -1, 1))))]


def refine(V, u, niter=300):
    u = u.copy()
    h = 0.2
    f = (V @ u).max()
    for _ in range(niter):
        i = int(np.argmax(V @ u))
        g = V[i]
        step = h * (g - (g @ u) * u)
        un = u - step
        nn = np.linalg.norm(un)
        if nn < 1e-12:
            break
        un /= nn
        fn = (V @ un).max()
        if fn < f:
            u, f = un, fn
        else:
            h *= 0.7
    return u, f


def cov_radius(V, U, nstart=24):
    ang = np.arccos(np.clip((U @ V.T).max(1), -1, 1))
    best = 0.0
    for k in np.argsort(ang)[-nstart:]:
        _, fk = refine(V, U[k], 300)
        best = max(best, float(np.arccos(np.clip(fk, -1, 1))))
    return best


def design_strength(V, U):
    d = V.shape[1]
    devs = []
    for t in range(1, 13):
        mu = 0.0
        if t % 2 == 0:
            # 球面 S^{d-1} 上 E[(x.u)^{2m}] = (2m-1)!! / [d(d+2)...(d+2m-2)]
            m = t // 2
            num = np.prod([2 * k + 1 for k in range(m)])
            den = np.prod([d + 2 * k for k in range(m)])
            mu = float(num / den)
        s = ((U @ V.T) ** t).mean(1)
        devs.append(float(np.abs(s - mu).max()))
    tstar = 0
    for i, dv in enumerate(devs):
        if dv < TOL:
            tstar = i + 1
        else:
            break
    return tstar, devs


def main():
    P = vertices()
    print(f"{'candidate':16s} {'N':>4} {'d':>2} {'t*':>3} {'rho':>8} {'rho/rand':>9} "
          f"{'V/Vball':>8} {'t*/log2N':>9}  distinct |cos|")
    rows = []
    for name, V in P.items():
        N, d = V.shape
        U = sphere_dirs(d, NDIR)
        rho = cov_radius(V, U, 32)
        rnd = []
        for _ in range(12):
            W = norm(RNG.standard_normal((N, d)))
            rnd.append(cov_radius(W, U, 8))
        rho_r = rho / float(np.mean(rnd))
        tstar, devs = design_strength(V, U)
        vol = ConvexHull(V).volume
        ball = {3: 4 * np.pi / 3, 4: np.pi ** 2 / 2}[d]
        cs = np.unique(np.round(np.abs(np.clip(V @ V.T, -1, 1)), 10))
        cs = cs[cs < 1 - 1e-9]
        rows.append((name, N, d, tstar, rho, rho_r, vol / ball, tstar / np.log2(N), cs, devs))
        print(f"{name:16s} {N:4d} {d:2d} {tstar:3d} {rho:8.4f} {rho_r:9.4f} "
              f"{vol/ball:8.4f} {tstar/np.log2(N):9.3f}  "
              + ", ".join(f"{c:.6f}" for c in cs))

    print("\n各阶矩偏差 max_u |mean(v.u)^t - mu_t|（设计强度判据 tol=1e-10）：")
    print(f"{'candidate':16s}" + "".join(f"{t:>9d}" for t in range(2, 13)))
    for r in rows:
        print(f"{r[0]:16s}" + "".join(f"{dv:9.1e}" for dv in r[9][1:12]))

    print("\n按各泛函排序（好 -> 差）：")
    for key, idx, rev in (("rho/rand 小者优", 5, False), ("V/Vball 大者优", 6, True),
                          ("t* 大者优", 3, True), ("t*/log2N 大者优", 7, True)):
        order = sorted(rows, key=lambda r: r[idx], reverse=rev)
        print(f"  {key}: " + " > ".join(r[0].split("(")[0].strip() for r in order[:5]))

    print("\n单调性检查（同一维内，泛函对 N 的秩相关）：")
    for d in (3, 4):
        sub = [r for r in rows if r[2] == d]
        Ns = np.array([r[1] for r in sub], float)
        for idx, lab in ((5, "rho/rand"), (6, "V/Vball"), (3, "t*")):
            y = np.array([r[idx] for r in sub], float)
            rk = lambda x: np.argsort(np.argsort(x)).astype(float)
            rho_s = np.corrcoef(rk(Ns), rk(y))[0, 1]
            print(f"  d={d}  {lab:8s} 与 N 的 Spearman = {rho_s:+.2f}")

    np.savez(os.path.join(OUT, "M6d-38_polytopes.npz"),
             names=np.array([r[0] for r in rows]),
             N=np.array([r[1] for r in rows]),
             d=np.array([r[2] for r in rows]),
             tstar=np.array([r[3] for r in rows]),
             rho=np.array([r[4] for r in rows]),
             rho_rel=np.array([r[5] for r in rows]),
             volfrac=np.array([r[6] for r in rows]))


if __name__ == "__main__":
    main()