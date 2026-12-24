# -*- coding: utf-8 -*-
"""M6d-4 步骤21：按 Im S 重排 + Ampère 交数的数值反演。

口径（务必记清）
  S = 2W,  A(j) = ∫ e^{jS};  |e^{jS}| = e^{-j Im S}
  => 主导性由 Im S 决定（不是 Re W）。
  log 分支使 S -> S + 4*pi*i，故 Im S 定义在 mod 4*pi；本脚本把 Im W
  归约到 (-pi,pi]，于是 Im S = 2 Im W ∈ (-2pi,2pi]。

做法
  1. 枚举全部临界类（沿用步骤18的候选 + Newton + 群元去重），逐类算
     Re S, Im S, det(-H_W), jac_prod。
  2. 按 Im S 升序排列；Im S<0 的类按 e^{-j Im S} 会随 j 增长，必须 n=0。
  3. **Ampère 反演**：把精确振幅写成线性组合
         A_exact(j) = λ * Σ_σ n_σ * (2π/j)^6 * jp_σ/sqrt(det_σ) * exp(i j S_σ)
     n_σ 取小整数、λ 一个公共复常数。用正交匹配追踪（OMP）逐列挑选，
     每挑一列就拟合一次 λ，看残差与 λ 是否收敛到 |λ|=1、n 为小整数。
     若成功，则"2.56"就是一个可指认的记账错误；若失败，则鞍点分解本身有问题。
"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TP = 2 * np.pi
FOUR_PI = 4 * np.pi
FREE = cx.FREE


def haar_jac(dm):
    r = float(np.linalg.norm(np.asarray(dm).real))
    return 1 / (16 * np.pi ** 2) if r < 1e-8 else \
        np.sin(r / 2) ** 2 / (4 * np.pi ** 2 * r ** 2)


def jac_prod(m):
    d = cx.split(m)
    return float(np.prod([haar_jac(d[a]) for a in FREE]))


def reduce4pi(m):
    m = np.asarray(m, complex).copy()
    d = cx.split(m)
    for a in FREE:
        v = d[a]
        r = np.linalg.norm(v)
        if r > 1e-12:
            v = v - np.round(r / FOUR_PI) * FOUR_PI * v / r
        m[3 * (a - 1):3 * (a - 1) + 3] = v
    return m


def wred(W):
    return W.real + 1j * ((W.imag + np.pi) % TP - np.pi)


def enumerate_classes():
    pts = []
    for f in ("saddles_complex.npz", "saddles_real.npz", "geom_vstar.npz"):
        p = os.path.join(OUT, f)
        if not os.path.exists(p):
            continue
        d = np.load(p)
        if "m" in d.files:
            m = d["m"]
            pts += [m.astype(complex)] if m.ndim == 1 else \
                [x.astype(complex) for x in m]
    classes = []
    for m0 in pts:
        m, ok, res = cx.newton(reduce4pi(m0), tol=1e-12, maxit=300, bound=12.0)
        if not ok:
            continue
        m = reduce4pi(m)
        W = cx.W(m)
        det = np.linalg.det(-cx.hess_at(m, h=1e-4))
        if not np.isfinite(det) or abs(det) < 1e-12:
            continue
        g = cx.groups(m)
        dup = False
        for c in classes:
            if max(np.abs(g[a] - c["g"][a]).max() for a in cx.NODES) < 1e-7:
                dup = True
                break
        if dup:
            continue
        Wr = wred(W)
        classes.append(dict(m=m, W=Wr, S=2 * Wr, det=det, jp=jac_prod(m),
                            g=g, res=res))
    return classes


def main():
    cls = enumerate_classes()
    cls.sort(key=lambda c: c["S"].imag)
    print(f"临界类 {len(cls)} 个（按 Im S 升序）\n")
    print("  #  Re S      Im S     |det(-H_W)|  arg det   jp         ImS<0?")
    for i, c in enumerate(cls):
        print(f" {i:2d} {c['S'].real:+8.4f} {c['S'].imag:+8.4f}  "
              f"{abs(c['det']):10.4e} {np.angle(c['det']):+8.4f}  "
              f"{c['jp']:.3e}  {'是(须 n=0)' if c['S'].imag < -1e-9 else ''}")

    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]

    def basis(selector):
        cols, names = [], []
        for i in selector:
            c = cls[i]
            col = np.array([(TP / j) ** 6 / np.sqrt(c["det"]) * c["jp"]
                            * np.exp(1j * j * c["S"]) for j in js])
            cols.append(col)
            names.append(i)
        return np.array(cols).T, names

    def omp(selector, iters=8):
        M, names = basis(selector)
        r = A.copy()
        chosen, coefs = [], []
        print("\n  OMP: 每步挑一列并与 A 做最小二乘")
        print("  步 选中的类  ReS/ImS         λ            |λ|    残差||r||/||A||")
        for it in range(iters):
            best, bi = -1, -1
            for k in range(M.shape[1]):
                col = M[:, k]
                nrm = np.linalg.norm(col)
                if nrm < 1e-30:
                    continue
                sc = abs(np.vdot(col, r)) / nrm
                if sc > best:
                    best, bi = sc, k
            if bi < 0:
                break
            chosen.append(bi)
            Mc = M[:, chosen]
            x, *_ = np.linalg.lstsq(Mc, A, rcond=None)
            r = A - Mc @ x
            lam = x[np.argmax(np.abs(x))]
            c = cls[names[bi]]
            print(f"  {it+1:2d}  #{names[bi]:2d}     {c['S'].real:+7.4f}/"
                  f"{c['S'].imag:+7.4f}  {lam.real:+.4f}{lam.imag:+.4f}i  "
                  f"{abs(lam):7.4f}   {np.linalg.norm(r)/np.linalg.norm(A):.3e}")
            if np.linalg.norm(r) / np.linalg.norm(A) < 1e-12:
                break
        # 最终系数（相对最大的那个，看是否小整数/半整数）
        x, *_ = np.linalg.lstsq(M[:, chosen], A, rcond=None)
        k0 = np.argmax(np.abs(x))
        lam = x[k0]
        print(f"\n  最终 λ = {lam.real:+.4f}{lam.imag:+.4f}i  (|λ|={abs(lam):.4f})")
        print("  相对系数 x/λ:")
        for k, bi in enumerate(chosen):
            ratio = x[k] / lam
            print(f"    #{names[bi]:2d}  ReS={cls[names[bi]]['S'].real:+7.4f} "
                  f"ImS={cls[names[bi]]['S'].imag:+7.4f}   "
                  f"x/λ = {ratio.real:+.3f}{ratio.imag:+.3f}i  |.|={abs(ratio):.3f}")
        return chosen, x, lam

    all_idx = list(range(len(cls)))
    pos_idx = [i for i, c in enumerate(cls) if c["S"].imag > -1e-9]
    print(f"\n=== 用全部 {len(all_idx)} 类 ===")
    omp(all_idx)
    print(f"\n=== 只用 Im S >= 0 的 {len(pos_idx)} 类 ===")
    omp(pos_idx)


if __name__ == "__main__":
    main()
