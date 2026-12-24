# -*- coding: utf-8 -*-
"""M6d-4 步骤18：level-0 临界点的**完整枚举**与比值重算。

上一版（M6d-4_norm.py）用 same_pt 去重，把符号翻转（G_a -> -G_a，即
m_a -> m_a + 2*pi*n）当同一类合并。但被积函数 e^{jW} 在单节点符号翻转下
不变（该节点 4 条 link 各变号，乘积变号 4 次 = +1），而群元素不同 =>
**在群流形上是不同的临界点，各有各的 Gaussian，不能合并**。
本脚本：
  1. 每个候选点按 4*pi 周期归约到最小 |m_a|；
  2. Newton 收到 1e-12；
  3. 按群元（5 个 G，不做符号合并）严格去重 -> "群元类"；
  4. 同时给出符号类（same_pt）以显示合并关系；
  5. 只保留 |m_a| <= 2*pi 的点（基本域）；
  6. 逐类打印 W / det(-H) / jac_prod / 各 |m_a|；
  7. A_pred 分别按「群元类」与「符号类」求和，与精确 15j 组装相除。
"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
TWO_PI = 2 * np.pi
FOUR_PI = 4 * np.pi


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


def reduce4pi(m):
    """逐节点减去 4*pi 的整数倍，使 |m_a| 最小。G 以 4*pi 为周期。"""
    m = np.asarray(m, complex).copy()
    d = cx.split(m)
    for a in cx.FREE:
        v = d[a]
        r = np.linalg.norm(v)
        if r > 1e-12:
            n = np.round(r / FOUR_PI)
            v = v - n * FOUR_PI * v / r
        m[3 * (a - 1):3 * (a - 1) + 3] = v
    return m


def haar_jac(dm):
    r = np.linalg.norm(np.asarray(dm).real)
    if r < 1e-8:
        return 1.0 / (16 * np.pi ** 2)
    return np.sin(r / 2) ** 2 / (4 * np.pi ** 2 * r ** 2)


def jac_prod(m):
    d = cx.split(m)
    return float(np.prod([haar_jac(d[a]) for a in cx.FREE]))


def norms(m):
    d = cx.split(m)
    return np.array([np.linalg.norm(d[a]) for a in cx.FREE])


def same_group(g1, g2, tol=1e-7):
    return max(np.abs(g1[a] - g2[a]).max() for a in cx.NODES) < tol


def main():
    pts = collect_m()
    print(f"输入候选 {len(pts)}")

    rows = []
    for m in pts:
        m = reduce4pi(m)
        m, ok, res = cx.newton(m, tol=1e-12, maxit=200, bound=12.0)
        if not ok or not np.isfinite(res):
            continue
        m = reduce4pi(m)
        W = cx.W(m)
        det = np.linalg.det(-cx.hess_at(m))
        if not np.isfinite(det) or abs(det) < 1e-14:
            continue
        rows.append(dict(m=m, W=W, det=det, g=cx.groups(m),
                         norm=norms(m), jp=jac_prod(m), res=res))
    print(f"收敛到 grad<1e-9 且非退化 {len(rows)} 个")

    # --- 群元严格去重（不合并符号）---
    cls = []
    for r in rows:
        for c in cls:
            if same_group(r["g"], c[0]["g"]):
                c.append(r)
                break
        else:
            cls.append([r])
    print(f"按群元严格去重（不合并符号翻转）: {len(cls)} 类")

    # --- 符号类（same_pt 口径，作对照）---
    sym = []
    for c in cls:
        for s in sym:
            if cx.same_pt(c[0]["m"], s[0][0]["m"], tol=1e-7):
                s.append(c)
                break
        else:
            sym.append([c])
    print(f"按符号翻转合并（= 旧 same_pt 口径）: {len(sym)} 符号类\n")

    print("每个群元类（代表点）:")
    print("   ReW      ImW   |det(-H)|    argdet    prod_jac     |m_a| (4 个自由节点)   基本域?")
    rep = []
    for c in cls:
        r = c[0]
        inbulk = bool(np.all(r["norm"] < TWO_PI - 1e-9))
        rep.append((r, len(c), inbulk))
        nm = " ".join(f"{x:.4f}" for x in r["norm"])
        print(f" {r['W'].real:+8.4f} {r['W'].imag:+8.4f} "
              f"{abs(r['det']):10.4e} {np.angle(r['det']):+8.4f} "
              f"{r['jp']:.4e}   {nm}   {'是' if inbulk else '否'}   x{len(c)}")

    lev = [(r, n, ib) for (r, n, ib) in rep if abs(r["W"].real) < 1e-3]
    print(f"\nlevel-0 群元类: {len(lev)} 个（其中基本域内 "
          f"{sum(1 for _,_,ib in lev if ib)} 个）")
    for r, n, ib in lev:
        print(f"   W={r['W']:+.6f}  |det|={abs(r['det']):.6e}  "
              f"arg={np.angle(r['det']):+.4f}  jp={r['jp']:.4e}  "
              f"|m|={np.array2string(r['norm'], precision=4)}  x{n}")

    # --- 精确振幅 ---
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(int)
    A = d["re"] + 1j * d["im"]

    def apred(js_list, classes, mult):
        out = []
        for j in js_list:
            s = 0.0 + 0.0j
            for r in classes:
                s += mult(r) * (TWO_PI / j) ** 6 / np.sqrt(r["det"]) \
                    * r["jp"] * np.exp(j * r["W"])
            out.append(s)
        return np.array(out)

    sets = {
        "A: 基本域内全部群元类": (lambda L: apred(js, [r for r in L if np.all(r["norm"] < TWO_PI - 1e-9)], lambda r: 1)),
        "B: 全部群元类(不筛基本域)": (lambda L: apred(js, L, lambda r: 1)),
        "C: 旧口径(符号类, 只算代表)": (lambda L: apred(js, [g[0][0] for g in sym if abs(g[0][0]["W"].real) < 1e-3], lambda r: 1)),
    }

    print("\n j  |A_exact|    " + "".join(f"{k.split(':')[0]}:|C|  argC   " for k in sets))
    res = {k: [] for k in sets}
    for i, j in enumerate(js):
        line = f"{j:2d}  {abs(A[i]):.4e}  "
        for k, fn in sets.items():
            Ap = fn([r for r, _, _ in lev])[i]
            C = A[i] / Ap if Ap != 0 else np.nan
            res[k].append(C)
            line += f"{abs(C):.4e} {np.angle(C):+7.3f}  "
        print(line)

    print("\n汇总（非相消区 = |C| 不在极小值附近的中位数）:")
    for k in sets:
        C = np.array(res[k])
        ab = np.abs(C)
        med = np.median(ab)
        print(f"  {k}: |C| 中位 {med:.4f}  min {ab.min():.4e} "
              f"max {ab.max():.4f}   argC 中位 {np.median(np.angle(C)):+.4f}")

    np.savez(os.path.join(OUT, "lev0_complete.npz"),
             W=np.array([r["W"] for r, _, _ in lev]),
             det=np.array([r["det"] for r, _, _ in lev]),
             jp=np.array([r["jp"] for r, _, _ in lev]),
             norm=np.array([r["norm"] for r, _, _ in lev]),
             inside=np.array([ib for _, _, ib in lev]))


if __name__ == "__main__":
    main()
