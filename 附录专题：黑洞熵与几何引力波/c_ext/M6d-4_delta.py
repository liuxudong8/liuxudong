# -*- coding: utf-8 -*-
"""M6d-4：δ 检验——相位斜率是不是 j·f 的分数偏移？（MD §18）

要判的两件事：
  (1) theta_j = arg B(j) mod pi 是否严格线性（斜率常数）？若是，则 1/j 型次阶被排除，
      漂移只能来自一个"频率偏移"(= 两模的平均频率)，而不是 (2j+1) 型改正。
  (2) t_j = theta_j/(j f)（f = Im W_geo = 0.614790102）是否收敛？
      注意口径：真正的 (j+δ)f 偏移要求 [theta(j+1)-theta(j)] mod pi = f，于是 t_j -> 1；
      若 t_j 收敛到别的常数 c，则意味着"线性相位，斜率 = c f"，不是 δ 偏移。

另外用两模自由拟合给出 (m ± g) 的数值与误差：m = 两模平均频率，g = 半间距。
"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
F = 0.614790102
PI = np.pi


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    return d["js"].astype(float), (d["re"] + 1j * d["im"]) * d["js"].astype(float) ** 6


def unwrap_mod_pi(th):
    out = [th[0]]
    for k in range(1, len(th)):
        d = th[k] - out[-1]
        d = d - PI * np.round(d / PI)
        out.append(out[-1] + d)
    return np.array(out)


def lsq(M, y):
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    return c, np.sqrt(np.mean(r ** 2))


def main():
    js, B = load()
    n = len(js)
    print("=== 0) 原始数据 ===")
    print(f"  j=1..{int(js[-1])}   |B| in [{np.abs(B).min():.3e},{np.abs(B).max():.3e}]")

    th = np.array([np.angle(b) for b in B])
    th = th - PI * np.round(th / PI)          # mod pi, 落在 (-pi/2, pi/2]
    TH = unwrap_mod_pi(th)

    print("\n=== 1) theta_j = arg B mod pi，增量，t_j = theta/(j f) ===")
    print("   j     |B|        arg B      theta_j    d(theta)   t_j=th/(j f)")
    for k in range(n):
        d = TH[k] - TH[k - 1] if k else float("nan")
        print(f"  {int(js[k]):2d}  {abs(B[k]):.3e}  {np.angle(B[k]):+.5f}  "
              f"{TH[k]:+.5f}  {d:+.5f}  {TH[k]/(js[k]*F):+.5f}")
    dd = np.diff(TH)
    print(f"\n  增量统计: mean={dd.mean():+.6f}  std={dd.std():.2e}  min={dd.min():+.6f} max={dd.max():+.6f}")
    print(f"  mean/f = {dd.mean()/F:+.6f}   (δ 偏移应为 1.0)")

    print("\n=== 2) 相位模型比较（theta 对 j 拟合） ===")
    for sel, tag in [(np.ones(n, bool), "全部 j"),
                     (np.abs(B) > 0.1 * np.abs(B).max(), "剔除深谷 |B|<10%max")]:
        j = js[sel]
        y = TH[sel]
        print(f"  [{tag}]  n={sel.sum()}")
        for name, M in [("theta = a j + b", np.column_stack([j, np.ones_like(j)])),
                        ("theta = a j + b + c/j", np.column_stack([j, np.ones_like(j), 1 / j])),
                        ("theta = b + c/j", np.column_stack([np.ones_like(j), 1 / j])),
                        ("theta = b (常数)", np.ones((len(j), 1)))]:
            c, rms = lsq(M, y)
            s = "  ".join(f"{v:+.6f}" for v in c)
            print(f"    {name:24s} -> {s}   rms={rms:.2e}"
                  + (f"   a/f={c[0]/F:+.5f}" if M.shape[1] >= 2 and name.startswith("theta = a j + b") else ""))

    print("\n=== 3) t_j 的收敛性（用拟合斜率，而不是逐点） ===")
    sel = np.abs(B) > 0.1 * np.abs(B).max()
    c, rms = lsq(np.column_stack([js[sel], np.ones(sel.sum())]), TH[sel])
    for jj in [5, 10, 15, 20]:
        m = js == jj
        if m.any():
            print(f"  j={jj:2d}: theta={TH[m][0]:+.5f}  (a j + b)={c[0]*jj+c[1]:+.5f}  "
                  f"t_j={TH[m][0]/(jj*F):+.5f}  拟合斜率/f={c[0]/F:+.5f}")
    print(f"  线性拟合斜率 a={c[0]:+.6f} => a/f={c[0]/F:+.6f}；等价 δ_eff={c[0]/F:+.6f}")
    print("  注：真正的 (j+δ)f 偏移会给出 a/f=1；a/f=1 与 a/f=0.07 是两件不同的事。")

    print("\n=== 4) 两模自由拟合的精细定位（m ± g） ===")
    best = None
    for f1 in np.arange(-0.75, -0.40, 0.002):
        c1 = np.exp(1j * f1 * js)
        Q, _ = np.linalg.qr(c1[:, None])
        u = B - Q @ (Q.conj().T @ B)
        nu = np.linalg.norm(u) ** 2
        f2s = np.arange(0.45, 0.85, 0.002)
        E = np.exp(1j * np.outer(f2s, js))
        num = np.abs(E.conj() @ u) ** 2
        den = np.sum(np.abs(E) ** 2, axis=1)
        r = np.sqrt(np.maximum(nu - num / den, 0))
        k = int(np.argmin(r))
        if best is None or r[k] < best[2]:
            best = (f1, f2s[k], r[k])
    f1, f2, r = best
    m, g = 0.5 * (f1 + f2), 0.5 * (f2 - f1)
    M = np.column_stack([np.exp(1j * f1 * js), np.exp(1j * f2 * js)])
    c, *_ = np.linalg.lstsq(M, B, rcond=None)
    rr = np.linalg.norm(B - M @ c) / np.linalg.norm(B)
    print(f"  f1={f1:+.4f}  f2={f2:+.4f}  relres={rr:.4f}")
    print(f"  m=(f1+f2)/2={m:+.5f}   g=(f2-f1)/2={g:+.5f}")
    print(f"  |c1|={abs(c[0]):.4e}  |c2|={abs(c[1]):.4e}")
    print(f"  g/ImW_geo = {g/F:.5f}   g/(2pi/10)={g/(2*PI/10):.5f}")
    print(f"  m/1 = {m:+.5f}")

    print("\n=== 5) 残差里还剩什么（两模后） ===")
    res = B - M @ c
    print(f"  ||res||/||B|| = {rr:.4f}")
    for name, Mx in [("+1/j 每模", np.column_stack([M, M / js[:, None]])),
                     ("+第三模 f=0.0435", np.column_stack([M, np.exp(1j * 0.0435 * js)]))]:
        cx_, *_ = np.linalg.lstsq(Mx, B, rcond=None)
        r2 = np.linalg.norm(B - Mx @ cx_) / np.linalg.norm(B)
        print(f"  {name:20s} relres={r2:.4f}")


if __name__ == "__main__":
    main()
