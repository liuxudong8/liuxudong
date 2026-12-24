# -*- coding: utf-8 -*-
"""M6d-4 步骤7：判级 + 预算（全局）。

对全域搜索得到的每个临界类，用**法坐标 Hessian**（与 m 分支无关）给出：
  - level  L = Re S          （贡献 ~ e^{j L}）
  - freq  f = Im S mod 2*pi   （贡献相位 e^{i j f}）
  - 前因子 |det(-H_S)|^{-1/2}
并算"最大可修复量"：|Δr| <= (|det H_0|/|det H_s|)^{1/2} e^{j(L_s - L_0)}
与实测所需修补量（r=0.6 需 +0.4）比较。
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")


def collect():
    pts = []
    for f, key in (("saddles_real.npz", "m"), ("saddles_complex.npz", "m")):
        p = os.path.join(OUT, f)
        if os.path.exists(p):
            pts += [m.astype(complex) for m in np.load(p)[key]]
    return pts


def main():
    pts = collect()
    print(f"输入临界点 {len(pts)}")

    rows = []
    for m in pts:
        if np.abs(cx.grad_W(m)).max() > 1e-7:
            continue
        S = cx.S(m)
        Ha = 2.0 * cx.hess_at(m)
        det = np.linalg.det(-Ha)
        ev = np.linalg.eigvals(Ha)
        rows.append((m, S, det, np.abs(ev).min()))

    # 主参考：原点
    i0 = min(range(len(rows)), key=lambda i: abs(rows[i][1]))
    S0, det0 = rows[i0][1], rows[i0][2]
    print(f"参考(原点): S={S0:.3e}  det(-H)={det0:.4e}")

    # 去重：level + freq + det 近似相同视为同一类
    uniq = []
    for r in rows:
        same = False
        for u in uniq:
            dlev = abs(r[1].real - u[1].real)
            dph = (r[1].imag - u[1].imag) / (2 * np.pi)
            dph = abs(dph - round(dph))
            ddet = abs(abs(r[2]) / abs(u[2]) - 1)
            if dlev < 1e-4 and dph < 1e-4 and ddet < 2e-2:
                same = True
                break
        if not same:
            uniq.append(r)

    uniq.sort(key=lambda r: -r[1].real)
    print(f"\n去重后 {len(uniq)} 个类\n")
    hdr = ("  Re S     Im S    f=ImS/2pi  |det(-H_S)|  pref   "
           "|Δr|@10    |Δr|@20")
    print(hdr)
    out = []
    for (m, S, det, mn) in uniq:
        pref = np.sqrt(abs(det0 / det))
        lvl = S.real - S0.real
        d10 = pref * np.exp(10 * lvl)
        d20 = pref * np.exp(20 * lvl)
        f = S.imag / (2 * np.pi)
        f = f - round(f)
        print(f" {S.real:+8.4f} {S.imag:+8.4f} {f:+9.4f}  {abs(det):10.3e}"
              f" {pref:7.3f} {d10:9.2e} {d20:9.2e}")
        out.append((S.real, S.imag, abs(det), pref, d10, d20))

    np.savez(os.path.join(OUT, "saddle_budget.npz"),
             rows=np.array([[o[0], o[1], o[2], o[3], o[4], o[5]] for o in out]))


if __name__ == "__main__":
    main()
