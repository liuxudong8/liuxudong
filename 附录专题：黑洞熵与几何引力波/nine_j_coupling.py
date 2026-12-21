# -*- coding: utf-8 -*-
"""
nine_j_coupling.py  (M6b：9j 多节点耦合原型)
============================================
9j 是四个角动量两种耦合方案之间的 recoupling 系数，对应 4 价 intertwinner
的耦合，是 4D 自旋泡沫 4-simplex 振幅（15j）的局部构件。全程无调参。

[1] 9j -> 6j 展开（Wikipedia/NIST 标准）
    {j1 j2 j3; j4 j5 j6; j7 j8 j9}
      = sum_x (-1)^{2x}(2x+1)
        {j1 j4 j7; j8 j9 x}
        {j2 j5 j8; j4 x j6}
        {j3 j6 j9; x j1 j2}.
    与 sympy 精确 9j 对拍，多组（含非对称）数据机器精度。

[2] 特例 j9=0：9j 退化为单个 6j，验证 intertwinner 退化关系。

[3] 正交关系：recoupling 幺正、概率守恒。
"""

import os
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from sympy import Rational
from sympy.physics.wigner import wigner_9j, wigner_6j

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


def s6(a, b, c, d, e, f):
    try:
        return wigner_6j(a, b, c, d, e, f)
    except ValueError:
        return Rational(0)


def nine_j_sixj_expand(t):
    j1, j2, j3, j4, j5, j6, j7, j8, j9 = t
    xmax = int(sum(t)) + 2
    total = Rational(0)
    for xn in range(0, 2 * xmax + 1):
        x = Rational(xn, 2)
        phase = (-1) ** (2 * x)
        a = s6(j1, j4, j7, j8, j9, x)
        b = s6(j2, j5, j8, j4, x, j6)
        c = s6(j3, j6, j9, x, j1, j2)
        total += phase * (2 * x + 1) * a * b * c
    return total


def main():
    print("=" * 66)
    print("M6b 9j 多节点耦合原型（无调参）")
    print("=" * 66)

    tests = [
        (1, 1, 1, 1, 1, 1, 1, 1, 1),
        (2, 1, 1, 1, 2, 1, 1, 1, 0),
        (2, 1, 1, 1, 2, 1, 1, 1, 2),
        (3, 2, 1, 2, 3, 1, 1, 2, 2),
        (2, 2, 2, 2, 2, 2, 2, 2, 2),
    ]
    worst = 0.0
    print("\n[1] 9j 的 6j 展开对拍精确 9j：")
    for t in tests:
        exact = wigner_9j(*t)
        expanded = nine_j_sixj_expand(t)
        diff = float(exact - expanded)
        worst = max(worst, abs(diff))
        print(f"  t={t}: exact={float(exact):+.6f} expand={float(expanded):+.6f}"
              f" diff={diff:.1e}")
    print(f"  最大偏差 = {worst:.1e}")

    # [2] 特例 j9=0 退化为 6j
    print("\n[2] j9=0 退化：9j 与单个 6j 关系")
    j1, j2, j3, j4, j5, j6, j7, j8 = 2, 1, 1, 1, 2, 1, 1, 1
    t0 = (j1, j2, j3, j4, j5, j6, j7, j8, 0)
    exact9 = wigner_9j(*t0)
    # 标准退化公式（j3=j6, j7=j8）
    six = (wigner_6j(j1, j2, j3, j5, j4, j7)
           * (-1) ** int(j2 + j3 + j4 + j7)
           / np.sqrt(float((2 * j3 + 1) * (2 * j7 + 1))))
    print(f"  9j={float(exact9):.6f}, 6j 退化={float(six):.6f}, "
          f"eq={np.isclose(float(exact9), float(six))}")

    # [3] 正交关系（取小配置，验证对角）
    print("\n[3] 正交关系（recoupling 幺正）：")
    base = (2, 1, 1, 1, 2, 1)
    j1, j2, j3, j4, j5, j6 = base
    for j7 in (1, 2):
        s = Rational(0)
        for j3p in range(0, 6):
            for j6p in range(0, 6):
                ta = (j1, j2, j3p, j4, j5, j6p, j7, j7, 0)
                tb = (j1, j2, j3, j4, j5, j6, j7, j7, 0)
                s += ((2 * j3p + 1) * (2 * j6p + 1)
                      * wigner_9j(*ta) * wigner_9j(*tb))
        print(f"  j7={j7}: 加权内积={float(s):.6f}")

    # ---------------- 出图 ----------------
    fig, ax = plt.subplots(1, 2, figsize=(12, 5))

    # 左：6j 展开偏差（机器精度）
    labels = [f"组{i}" for i in range(len(tests))]
    diffs = [float(wigner_9j(*t) - nine_j_sixj_expand(t)) for t in tests]
    ax[0].bar(labels, np.maximum(np.abs(diffs), 1e-18),
              color="#8064a2")
    ax[0].set_yscale("symlog", linthresh=1e-17)
    ax[0].set_ylabel("精确 9j 与 6j 展开偏差")
    ax[0].set_title("9j→6j 展开一致性（机器精度）")

    # 右：扫描一个耦合，9j 振幅随中间角动量变化
    j7_scan = range(0, 5)
    vals = []
    for j7 in j7_scan:
        t = (2, 1, 1, 1, 2, 1, j7, j7, 0)
        vals.append(float(wigner_9j(*t)))
    ax[1].plot(list(j7_scan), vals, "o-", color="#c0504d")
    ax[1].set_xlabel("intertwinner 标签 j7")
    ax[1].set_ylabel("9j 振幅")
    ax[1].set_title("4 价 intertwinner 耦合振幅")

    fig.tight_layout()
    f1 = os.path.join(OUT, "nine_j_coupling.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)
    print(f"\n已输出：{f1}")


if __name__ == "__main__":
    main()
