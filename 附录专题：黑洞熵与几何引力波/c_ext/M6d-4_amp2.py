# -*- coding: utf-8 -*-
"""M6d-4 步骤22：定点搜 Re S = -2*pi/5 的伙伴鞍点 + 带排除的 Ampère 反演。

先修正步骤21里我自己的一个推断错误：
  |A|j^6 的极小在 j = 3,8,13,18 —— **间距恰好 5.0，不是 5.11**，
  且 j=5,10,15,20（=0 mod 5）都是极大。故调制周期精确是 5，
  要求伙伴鞍点的 Re S 满足  exp(i j Re S) 以 5 为周期
      => Re S = ±2*pi/5 = ±1.256637（mod 4*pi），即 Re W = ±pi/5 = ±0.628319。
  上一节写的 Re W = -0.6148 是拿 2*pi/omega 推的，读数来源错了，此处作废。
  Re S 是分支无关的，所以这个判据是硬的。
"""
import os
import time
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TP = 2 * np.pi
FOUR_PI = 4 * np.pi
FREE = cx.FREE
TARGET = -2 * np.pi / 5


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


class Book:
    def __init__(self):
        self.cls = []

    def add(self, m):
        m = reduce4pi(m)
        W = cx.W(m)
        det = np.linalg.det(-cx.hess_at(m, h=1e-4))
        if not np.isfinite(det) or abs(det) < 1e-12:
            return None
        g = cx.groups(m)
        for c in self.cls:
            if max(np.abs(g[a] - c["g"][a]).max() for a in cx.NODES) < 1e-7:
                return None
        Wr = wred(W)
        rec = dict(m=m, S=2 * Wr, det=det, jp=jac_prod(m), g=g)
        self.cls.append(rec)
        return rec


def main(n_start=1000, seed=5, tmax=140.0):
    bk = Book()
    for f in ("saddles_complex.npz", "saddles_real.npz", "geom_vstar.npz"):
        p = os.path.join(OUT, f)
        if not os.path.exists(p):
            continue
        d = np.load(p)
        if "m" in d.files:
            ms = [d["m"].astype(complex)] if d["m"].ndim == 1 else \
                [x.astype(complex) for x in d["m"]]
            for m0 in ms:
                m, ok, _ = cx.newton(reduce4pi(m0), tol=1e-12, maxit=300, bound=12.0)
                if ok:
                    bk.add(m)
    print(f"库内（旧候选）{len(bk.cls)} 类", flush=True)

    rng = np.random.default_rng(seed)
    t0 = time.time()
    hit = []
    for it in range(n_start):
        if time.time() - t0 > tmax:
            print(f"（时间到，{it} 个起点）", flush=True)
            break
        rad = np.exp(rng.uniform(np.log(0.25), np.log(4.5)))
        m = np.zeros(cx.N, complex)
        for a in FREE:
            w = rng.normal(size=3) + 1j * rng.normal(size=3)
            m[3 * (a - 1):3 * (a - 1) + 3] = w / np.linalg.norm(w) * rad \
                * np.exp(1j * rng.uniform(0, TP))
        m, ok, _ = cx.newton(reduce4pi(m), tol=1e-11, maxit=120, bound=12.0)
        if not ok:
            continue
        r = bk.add(m)
        if r is not None and abs(r["S"].real - TARGET) < 0.05:
            hit.append(r)
            print(f"  >> 命中 Re S = {r['S'].real:+.6f}  Im S = {r['S'].imag:+.4f}"
                  f"  jp = {r['jp']:.3e}", flush=True)

    cls = sorted(bk.cls, key=lambda c: c["S"].imag)
    print(f"\n总库 {len(cls)} 类（按 Im S 升序）")
    print("  #  Re S      Im S     |det|       argdet    jp         ImS<0")
    for i, c in enumerate(cls):
        print(f" {i:2d} {c['S'].real:+8.4f} {c['S'].imag:+8.4f} "
              f"{abs(c['det']):10.3e} {np.angle(c['det']):+8.4f} "
              f"{c['jp']:.3e}  {'Y' if c['S'].imag < -1e-9 else ''}")

    near = [(i, c) for i, c in enumerate(cls) if abs(c["S"].real - TARGET) < 0.05]
    print(f"\nRe S 落在 -2pi/5 = {TARGET:+.6f} +-0.05 的类: {len(near)} 个")
    for i, c in near:
        print(f"   #{i}  Re S={c['S'].real:+.6f}  Im S={c['S'].imag:+.4f}  "
              f"jp={c['jp']:.3e}  1/sqrt|det|={1/np.sqrt(abs(c['det'])):.3f}")

    # ---------- Ampère 反演（带排除） ----------
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]

    M = np.array([[(TP / j) ** 6 / np.sqrt(c["det"]) * c["jp"]
                   * np.exp(1j * j * c["S"]) for j in js] for c in cls]).T

    print("\nOMP（选过的列不再重复）:")
    r = A.copy()
    pool = list(range(len(cls)))
    chosen = []
    print("  步 类   Re S/Im S          λ                    |λ|      残差/||A||")
    for it in range(7):
        best, bi = -1, -1
        for k in pool:
            nrm = np.linalg.norm(M[:, k])
            if nrm < 1e-300:
                continue
            sc = abs(np.vdot(M[:, k], r)) / nrm
            if sc > best:
                best, bi = sc, k
        if bi < 0:
            break
        chosen.append(bi)
        pool.remove(bi)
        x, *_ = np.linalg.lstsq(M[:, chosen], A, rcond=None)
        r = A - M[:, chosen] @ x
        lam = x[np.argmax(np.abs(x))]
        c = cls[bi]
        print(f"  {it+1:2d} #{bi:2d} {c['S'].real:+8.4f}/{c['S'].imag:+7.4f}  "
              f"{lam.real:+.4f}{lam.imag:+.4f}i  {abs(lam):8.4f}  "
              f"{np.linalg.norm(r)/np.linalg.norm(A):.3e}")
        if np.linalg.norm(r) / np.linalg.norm(A) < 1e-6:
            break
    x, *_ = np.linalg.lstsq(M[:, chosen], A, rcond=None)
    k0 = int(np.argmax(np.abs(x)))
    lam = x[k0]
    print(f"\n  λ = {lam.real:+.5f}{lam.imag:+.5f}i   |λ| = {abs(lam):.5f}")
    print("  n_σ = x/λ:")
    for k, bi in enumerate(chosen):
        q = x[k] / lam
        print(f"   #{bi:2d} Re S={cls[bi]['S'].real:+8.4f} "
              f"Im S={cls[bi]['S'].imag:+7.4f}   n = {q.real:+.4f}"
              f"{q.imag:+.4f}i  |n|={abs(q):.4f}")


if __name__ == "__main__":
    main()
