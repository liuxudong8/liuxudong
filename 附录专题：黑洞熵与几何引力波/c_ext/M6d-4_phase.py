# -*- coding: utf-8 -*-
"""M6d-4：精确线性相位的结构（MD §18）

已测（本批，机器精度）：
    arg B(j) = a j  (mod pi)，a = 0.043454，逐点增量标准差 9e-14，加 c/j 项 c = 0
=>  B(j) = e^{i a j} * R(j)，R 实。

本脚本：
 1) 定 a 到 14 位；
 2) 令 R = Re(e^{-iaj} B)，报 max|Im| 验证"实"成立；
 3) 对 R 拟合 A cos(g j + psi)（g 自由，可带 1/j 包络），定 g；
 4) 检查 g 与候选：ImW_geo=0.614790102、pi/5=0.628318531、14a、15a、13a；
 5) 给 a 做闭式搜索（a 对 pi/q、X/q、(X-Y)/q 的最佳逼近）。
"""
import os
import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
F = 0.614790102
PI = np.pi


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    js = d["js"].astype(float)
    return js, (d["re"] + 1j * d["im"]) * js ** 6


def unwrap_mod_pi(th):
    out = [th[0]]
    for k in range(1, len(th)):
        d = th[k] - out[-1]
        out.append(out[-1] + d - PI * np.round(d / PI))
    return np.array(out)


def fit_cos(js, R, env=False):
    """R = (A + B/j) cos(g j + psi)，非线性 in g；对给定 g 线性解 A,B。"""
    def solve(g, e):
        c = np.cos(g * js)
        s = np.sin(g * js)
        if e:
            M = np.column_stack([c, s, c / js, s / js])
        else:
            M = np.column_stack([c, s])
        co, *_ = np.linalg.lstsq(M, R, rcond=None)
        r = R - M @ co
        return np.linalg.norm(r), co

    best = None
    for g in np.arange(0.45, 0.80, 0.0002):
        rn, co = solve(g, env)
        if best is None or rn < best[0]:
            best = (rn, co, g)
    # 细化
    g0 = best[2]
    for g in np.arange(g0 - 0.0004, g0 + 0.0004, 0.000002):
        rn, co = solve(g, env)
        if rn < best[0]:
            best = (rn, co, g)
    return best


def main():
    js, B = load()
    th = np.array([np.angle(b) for b in B])
    th = th - PI * np.round(th / PI)
    TH = unwrap_mod_pi(th)
    a = (TH[-1] - TH[0]) / (js[-1] - js[0])
    print("=== 1) 精确斜率 a ===")
    print(f"  a = {a:.14f}")
    print(f"  a*19 = {a*19:.14f}   theta20-theta1 = {TH[-1]-TH[0]:.14f}")

    print("\n=== 2) R = Re(e^{-i a j} B) 是否为实 ===")
    R = np.real(np.exp(-1j * a * js) * B)
    I = np.imag(np.exp(-1j * a * js) * B)
    print(f"  max|Im| = {np.abs(I).max():.3e}   max|B| = {np.abs(B).max():.3e}"
          f"   ratio = {np.abs(I).max()/np.abs(B).max():.2e}")
    print("   j      R(j)")
    for k in range(len(js)):
        print(f"  {int(js[k]):2d}  {R[k]:+.6e}")

    print("\n=== 3) R 的余弦拟合 ===")
    rn, co, g = fit_cos(js, R, env=False)
    print(f"  两参:  g = {g:.6f}  A={np.hypot(co[0],co[1]):.6e}  psi={np.arctan2(-co[1],co[0]):+.6f}  "
          f"relres={rn/np.linalg.norm(R):.5f}")
    rn2, co2, g2 = fit_cos(js, R, env=True)
    print(f"  带 1/j 包络: g = {g2:.6f}  relres={rn2/np.linalg.norm(R):.5f}")
    print(f"    A={co2[0]:.4e}  B={co2[2]:.4e}  (cos 分量)")

    print("\n=== 4) g 与候选对照 ===")
    for name, v in [("ImW_geo", F), ("pi/5", PI / 5), ("2pi/10", 2 * PI / 10),
                    ("14a", 14 * a), ("15a", 15 * a), ("13a", 13 * a),
                    ("a*14.15", a * 14.15)]:
        print(f"  {name:10s} = {v:.6f}   g/v = {g/v:.6f}   (差 {100*(g-v)/v:+.2f}%)")

    print("\n=== 5) a 的闭式搜索 ===")
    X = {"pi": PI, "arccos(1/4)": np.arccos(.25), "arccos(-1/4)": np.arccos(-.25),
         "v*": 2 * np.arccos(.25), "omega": 10 * np.arccos(-.25), "1": 1.0, "2pi": 2 * PI}
    best = []
    for nm, xv in X.items():
        for q in range(1, 3001):
            e = abs(a - xv / q) / a
            if e < 2e-4:
                best.append((e, f"{nm}/{q}"))
    for nm, xv in X.items():
        for n in range(1, 400):
            for q in range(1, 400):
                e = abs(a - n * xv / q) / a
                if e < 1e-5:
                    best.append((e, f"{n}*{nm}/{q}"))
    best.sort()
    if best:
        for e, s in best[:12]:
            print(f"  {s:28s}  相对差 {e:.2e}")
    else:
        print("  在 1e-5 内没有简单闭式（q<=3000 或 n,q<=400）")
    print(f"\n  a*1e6 = {a*1e6:.3f}   pi/a = {PI/a:.6f}   2pi/a = {2*PI/a:.6f}   1/a = {1/a:.6f}")


if __name__ == "__main__":
    main()
