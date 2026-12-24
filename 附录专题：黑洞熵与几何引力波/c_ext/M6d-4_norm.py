# -*- coding: utf-8 -*-
"""M6d-4 步骤13：绝对归一化闭合（j·W 口径）。

对 level-0 的每个临界类 s（W = 局部坐标法 Hessian 口径，Haar Jacobian=1）：
    A_pred(j) = Σ_s (2π/j)^6 · [det(-H_W(s))]^{-1/2} · exp(j·W_s)
与精确 15j_N 组装 A_exact(j) 逐 j 相除，看比值 C(j) 是否为 j 无关的复常数。
若 |C| 有 log j 斜率 -> 幂次读数错；若 arg C 漂 -> 频率读数错。
"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")


def collect_m():
    pts = []
    for f in ("saddles_complex.npz", "saddles_real.npz", "geom_vstar.npz"):
        p = os.path.join(OUT, f)
        if not os.path.exists(p):
            continue
        d = np.load(p)
        if "m" in d.files:
            m = d["m"]
            if m.ndim == 1:
                pts.append(m.astype(complex))
            else:
                pts += [x.astype(complex) for x in m]
    return pts


def haar_jac(dm):
    """归一化 Haar 在 m 坐标下的密度 sin^2(|m|/2)/(4*pi^2*|m|^2)。"""
    r = np.linalg.norm(np.asarray(dm).real)
    if r < 1e-8:
        return 1.0 / (16 * np.pi ** 2)
    return np.sin(r / 2) ** 2 / (4 * np.pi ** 2 * r ** 2)


def jac_prod(m):
    d = cx.split(m)
    return np.prod([haar_jac(d[a]) for a in cx.FREE])


def main():
    pts = collect_m()
    print(f"输入临界点 {len(pts)}")

    rows = []
    for m in pts:
        try:
            g = np.abs(cx.grad_W(m)).max()
        except Exception:
            continue
        if not np.isfinite(g) or g > 1e-7:
            continue
        W = cx.W(m)
        H = cx.hess_at(m)              # Hessian of W
        det = np.linalg.det(-H)
        rows.append((m, W, det))
    print(f"收敛且非退化 {len(rows)}")

    # 按群元去重（不考虑 log 分支：整数 j 下 exp(jW) 对分支不变）
    uniq = []
    for (m, W, det) in rows:
        dup = False
        for u in uniq:
            if cx.same_pt(m, u[0]):
                dup = True
                break
        if not dup:
            uniq.append((m, W, det))
    uniq.sort(key=lambda r: (-r[1].real, r[1].imag))
    print(f"去重后 {len(uniq)} 类\n")
    print("    Re W     Im W   ImW/2pi mod1   |det(-H_W)|   arg det")
    for (m, W, det) in uniq:
        f = W.imag / (2 * np.pi)
        f = f - np.floor(f)
        print(f"  {W.real:+7.4f} {W.imag:+8.4f}   {f:+8.4f}   "
              f"{abs(det):11.4e}   {np.angle(det):+7.4f}")

    # level-0 子集
    lev0 = [u for u in uniq if abs(u[1].real) < 1e-3]
    print(f"\nlevel-0 类 {len(lev0)} 个")
    for (m, W, det) in lev0:
        print(f"   W={W:+.6f}  |det|={abs(det):.4f}  arg={np.angle(det):+.4f}"
              f"  prod_jac={jac_prod(m):.4e}")

    # 精确振幅
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]

    print("\n j   |A_exact|     |A_pred|     |A_pr|   |C|      arg C")
    Cs, js_ok = [], []
    for j, Ae in zip(js, A):
        Ap = 0.0 + 0.0j
        for (m, W, det) in lev0:
            Ap += (2 * np.pi / j) ** 6 / np.sqrt(det) * jac_prod(m) \
                * np.exp(j * W)
        C = Ae / Ap
        Cs.append(C)
        js_ok.append(j)
        print(f"{j:2d}  {abs(Ae):.4e}  {abs(Ap):.4e}  {abs(Ap):.4e}  "
              f"{abs(C):.4e}  {np.angle(C):+8.4f}")
        np.savez(os.path.join(OUT, "norm_closure.npz"),
                 js=np.array(js_ok), C=np.array(Cs), lev0W=np.array(
                     [u[1] for u in lev0]), lev0det=np.array(
                     [u[2] for u in lev0]))

    Cs = np.array(Cs); js_ok = np.array(js_ok, float)
    lc = np.log(np.abs(Cs))
    print(f"\n|C|: 中位 {np.median(np.abs(Cs)):.4e}  "
          f"min {np.abs(Cs).min():.4e}  max {np.abs(Cs).max():.4e}  "
          f"离散 x{np.abs(Cs).max()/np.abs(Cs).min():.1f}")
    X = np.vstack([np.ones_like(js_ok), np.log(js_ok)]).T
    c, *_ = np.linalg.lstsq(X, lc, rcond=None)
    r = lc - X @ c
    print(f"fit log|C| = a + p·log j :  p = {c[1]:+.4f}   "
          f"rms(去掉 p) = {np.sqrt((r**2).mean()):.3f}")
    print(f"arg C: 中位 {np.median(np.angle(Cs)):+.4f}  "
          f"散布(去中位) {np.abs(np.angle(Cs)-np.median(np.angle(Cs))).max():.4f}")
    print(f"完全常数假设: log|C| 的 rms = {lc.std():.3f} "
          f"(= {100*(np.exp(lc.std())-1):.0f}%)")


if __name__ == "__main__":
    main()
