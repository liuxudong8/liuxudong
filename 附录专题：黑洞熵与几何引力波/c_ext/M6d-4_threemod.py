# -*- coding: utf-8 -*-
"""M6d-4 步骤11：level-0 完整模块集 {0, +theta, -theta} 的检验。

疑点：步骤10 里 phi* = 5.7125 顽固偏离 omega mod 2pi = 5.6684，
且不随 1/j 阶数收敛 —— 说明"缺一个模块"，而不是"缺高阶项"。

账目事实：level-0 的非原点两点频率为 f = +0.1957 与 f = 0.8044 = -0.1957(mod 1)，
即 Im S 的 +1.2296 与 4pi-1.2296 = 11.3368，是一对共轭。步骤10 只用了 +theta。
本脚本对比"含/不含共轭伙伴"的各种组合。
"""
import os

import numpy as np

import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
THETA = 1.2296
OM = 10 * np.arccos(-0.25)


def load():
    d = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
    j = np.asarray(d["js"], float)
    A = np.asarray(d["re"]) + 1j * np.asarray(d["im"])
    return j, A * j ** 6


def run(y, j, freqs, order, label):
    cols = []
    for k in range(order + 1):
        w = j ** (-k)
        for f in freqs:
            cols.append(w * np.exp(1j * f * j))
    M = np.stack(cols, 1)
    c, *_ = np.linalg.lstsq(M, y, rcond=None)
    r = y - M @ c
    rel = np.sqrt(np.mean(abs(r) ** 2) / np.mean(abs(y) ** 2))
    print(f"  {label:38s} 残差={rel:7.3%}")
    return rel, c, M


def main():
    j, y = load()
    print(f"omega = {OM:.5f},  mod 2pi = {OM % (2*np.pi):.5f},  theta = {THETA}\n")

    print("A  不含共轭伙伴（步骤10 的口径）")
    run(y, j, [0.0, THETA], 0, "{0,+t}")
    run(y, j, [0.0, THETA], 1, "{0,+t} + 1/j")
    run(y, j, [0.0, THETA], 3, "{0,+t} + 1/j^3")

    print("\nB  含共轭伙伴 {0,±t}（无自由相位）")
    for o in (0, 1, 2, 3):
        run(y, j, [0.0, THETA, -THETA], o,
            "{0,+t,-t}" + ("" if o == 0 else f" + 1/j^{o}"))

    print("\nC  对照：omega 支")
    run(y, j, [OM, -OM], 0, "±omega")
    run(y, j, [0.0, OM, -OM], 0, "{0,±omega}")
    run(y, j, [0.0, THETA, -THETA, OM, -OM], 1, "{0,±t,±omega} + 1/j")

    print("\nD  B 组最优模型的系数结构")
    for o in (1,):
        rel, c, M = run(y, j, [0.0, THETA, -THETA], o, "{0,+t,-t} + 1/j")
    print(f"   |c0|={abs(c[0]):.6e}  |c+|={abs(c[1]):.6e}  |c-|={abs(c[2]):.6e}")
    print(f"   |c+|/|c0| = {abs(c[1])/abs(c[0]):.4f},  "
          f"|c-|/|c+| = {abs(c[2])/abs(c[1]):.4f}")
    print(f"   arg c+ = {np.angle(c[1]):+.4f},  arg c- = {np.angle(c[2]):+.4f}")

    # 逐点残差
    r = y - M @ c
    print("\n   逐点残差 (|r|/|y|):")
    print("   " + " ".join(f"{abs(r[k])/abs(y[k]):5.1%}" for k in range(len(j))))


if __name__ == "__main__":
    main()
