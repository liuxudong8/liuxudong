# -*- coding: utf-8 -*-
"""M6d-4：频率判决（M6d-4 驻相点全局搜索.md §17）

约定（cx_action docstring）：A(j)=int exp(j S), S=2 sum log H_ab
  => |exp(jS)| = exp(j Re S)   Re S = 衰减率（Re S<=0）
  =>       相位 = exp(i j Im S)  Im S = 频率，且 Im S 只在 mod 2pi 有意义（整数 j）

本脚本只问一件事：B(j)=A(j)j^6 里那两个不衰减（|lambda|=1）的模，频率到底是多少？
方法：正交化 2 模扫描（含/不含 1/j 次阶），给出 f1,f2 与残差，再与候选值对表：
  0                (原点, Im S=0)
 +1.22958          (几何族 16 像, Im S = 2*0.614790)
 +-0.614790        (=(2pi-omega) mod 2pi 的左/右)
 +-0.628319        (= pi/5 = 2pi/10)
  2pi/5 = 1.256637
"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
OM = 10 * np.arccos(-0.25)
TWO = 0.614790          # = (2pi - omega) mod 2pi
GEO = 2 * TWO           # = 1.229580，几何族 Im S
CAND = {
    "0": 0.0,
    "geo 1.22958": GEO,
    "2(2pi-w) 1.22958": GEO,
    "pi/5 0.628319": np.pi / 5,
    "2pi/5 1.256637": 2 * np.pi / 5,
    "0.614790": TWO,
    "omega mod 2pi 5.66840": OM - 2 * np.pi,
}


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(float)
    A = d["re"] + 1j * d["im"]
    return js, A, A * js ** 6


def basis(js, f, order=0):
    cols = [np.exp(1j * f * js)]
    if order >= 1:
        cols.append(np.exp(1j * f * js) / js)
    return np.column_stack(cols)


def resid_fixed(js, B, freqs, order=0):
    M = np.column_stack([basis(js, f, order) for f in freqs])
    c, *_ = np.linalg.lstsq(M, B, rcond=None)
    r = B - M @ c
    return c, np.linalg.norm(r) / np.linalg.norm(B)


def scan2d(js, B, flo, fhi, n, order=0):
    """两模自由扫描：先投掉 f1，再对每个 f2 做一维投影（精确正交化）。"""
    fs = np.linspace(flo, fhi, n)
    nb = np.linalg.norm(B)
    best = (None, 1e9, None)
    for f1 in fs:
        M1 = basis(js, f1, order)
        Q1, _ = np.linalg.qr(M1)
        u = B - Q1 @ (Q1.conj().T @ B)
        nu = np.linalg.norm(u) ** 2
        E2 = np.exp(1j * np.outer(fs, js))
        num = np.abs(E2.conj() @ u) ** 2
        den = np.sum(np.abs(E2) ** 2, axis=1)
        r = np.sqrt(np.maximum(nu - num / den, 0)) / nb
        k = int(np.argmin(r))
        if r[k] < best[1]:
            best = (f1, r[k], fs[k])
    return best


def main():
    js, A, B = load()
    nb = np.linalg.norm(B)
    print(f"|B| in [{np.abs(B).min():.4e},{np.abs(B).max():.4e}]  ||B||={nb:.4e}")
    print(f"omega={OM:.6f}  omega mod 2pi={OM-2*np.pi:.6f}  2pi-that={2*np.pi-(OM-2*np.pi):.6f}")

    print("\n=== A) 指定频率组的相对残差（0 阶：纯两模） ===")
    print("  freqs                        relres")
    for name, fs in [
        ("(0, 1.22958)", [0.0, GEO]),
        ("(0, 0.614790)", [0.0, TWO]),
        ("(+0.614790, -0.614790)", [TWO, -TWO]),
        ("(+0.628319, -0.628319)", [np.pi / 5, -np.pi / 5]),
        ("(0, 1.256637)", [0.0, 2 * np.pi / 5]),
        ("(0, 1.22958, -1.22958)", [0.0, GEO, -GEO]),
        ("(0, 0.628319, -0.628319)", [0.0, np.pi / 5, -np.pi / 5]),
        ("(0, 0.614790, -0.614790)", [0.0, TWO, -TWO]),
    ]:
        c, rr = resid_fixed(js, B, fs, 0)
        print(f"  {name:34s} {rr:.4e}   |c|={np.array2string(np.abs(c),precision=4)}")

    print("\n=== B) 两模自由扫描（0 阶） ===")
    for lo, hi, n in [(0.3, 1.5, 1201), (-1.5, 1.5, 2401)]:
        f1, rr, f2 = scan2d(js, B, lo, hi, n, 0)
        print(f"  range[{lo},{hi}] -> f1={f1:.5f} f2={f2:.5f} relres={rr:.4e}")

    print("\n=== C) 两模自由扫描（含 1/j 次阶） ===")
    for lo, hi, n in [(0.3, 1.5, 601)]:
        f1, rr, f2 = scan2d(js, B, lo, hi, n, 1)
        print(f"  range[{lo},{hi}] -> f1={f1:.5f} f2={f2:.5f} relres={rr:.4e}")

    print("\n=== D) 候选频率的细扫（f2 扫描，f1 固定 0；含 1/j） ===")
    for f1fix in [0.0]:
        for order in [0, 1]:
            best = (None, 1e9, None)
            for f2 in np.linspace(0.2, 1.5, 26001):
                c, rr = resid_fixed(js, B, [f1fix, f2], order)
                if rr < best[1]:
                    best = (f2, rr, c)
            f2, rr, c = best
            print(f"  order={order}: f2={f2:.5f} relres={rr:.4e} |c0|={abs(c[0]):.4e} |c1|={abs(c[1]) if len(c)>1 else 0:.4e}")

    print("\n=== E) 单模最好的频率（看是否存在单模主导） ===")
    best = (None, 1e9, None)
    for f in np.linspace(-3, 3, 60001):
        c, rr = resid_fixed(js, B, [f], 0)
        if rr < best[1]:
            best = (f, rr, c)
    print(f"  f={best[0]:.5f} relres={best[1]:.4e} |c|={abs(best[2][0]):.4e}")


if __name__ == "__main__":
    main()
