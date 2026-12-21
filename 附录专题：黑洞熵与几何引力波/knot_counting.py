# -*- coding: utf-8 -*-
"""
knot_counting.py
================
H3 / 结框架下的黑洞微观态计数（自旋网络 = 结的投影）。

正确的计数约定（关键）
----------------------
1. 穿孔（puncture）是【可区分的】（bulk 微分同胚给出的拓扑缺陷）；
2. 每个穿孔选自旋 j in {1/2,1,3/2,...} 与磁量子数 m in {-j,...,j}，m != 0；
3. 面积贡献 a_j = sqrt(j(j+1))（物理面积再乘 8 pi gamma l_P^2）；
4. 投影约束（projection constraint）：所有穿孔 sum m = 0。

一、纯 j=1/2（可精确解析）
   n 个穿孔满足 sum m=0，需 n/2 个向上、n/2 个向下，态数
        D(n) = C(n, n/2)（n 偶数）。
   Stirling：
        ln C(n,n/2) = n ln2 - (1/2) ln n + (1/2) ln(2/pi) + O(1/n)。
   因面积 A ∝ n，故对数修正为 -1/2 ln A。

二、多自旋一般情形
   用带投影的稀疏动态规划（面积 bin × 总投影 M），逐穿孔层扩展，
   数值上同样应看到 -1/2 ln A（综述公式(60)：净因子 1/sqrt(A)）。

本脚本独立复现上述两条，并：
  - 用精确 gammaln 与 Stirling 双向核对；
  - 拟合 S = c1 A + c0 + c_log ln A，检验 c_log -> -1/2；
  - 反推匹配 Bekenstein-Hawking 定律的 Immirzi 参数。

注意：这是“运动学”微观态计数，不含连续场论引力子圈；后者见
sen_heatkernel.py。两者差异是对拍核心。
"""

import os
from math import lgamma, log

import numpy as np
from scipy.special import gammaln
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


# ============================ Part A：纯 j=1/2 ============================
def log_binomial(n, k):
    """精确 ln C(n,k)，用 gammaln。"""
    return gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)


def spin_half_counting(n_max=400):
    """
    返回 n（偶数穿孔）、面积代理变量 A∝n、精确熵、Stirling 熵。
    面积以单穿孔 a_{1/2}=sqrt3/2 为单元，即 A_agent = n。
    """
    ns = np.arange(2, n_max + 1, 2, dtype=float)
    S_exact = np.array([log_binomial(int(n), int(n // 2)) for n in ns])
    # Stirling 显式到 -1/2 ln n
    S_stirling = ns * log(2.0) - 0.5 * np.log(ns) + 0.5 * log(2.0 / np.pi)
    return ns, S_exact, S_stirling


# ============================ Part B：多自旋 DP ============================
def multispin_counting(A_max=12.0, dA=0.02, j_max=6.0):
    """
    可区分穿孔 + 投影约束的稀疏 DP。

    状态字典 dp[(area_bin, M_half)] = 权重；
    M_half = 2m（整数），投影约束 M_half=0。
    每加一个穿孔应用一次完整单穿孔转移（可区分 => 按层）。
    返回面积网格上、投影为 0 的累积态数 N(A)。
    """
    js = np.arange(0.5, j_max + 1e-9, 1.0)
    # 单穿孔类型：(面积 bin, M_half=2m)，m 为非零半整数
    moves = []
    for j in js:
        step = int(round(np.sqrt(j * (j + 1.0)) / dA))
        for mh in range(1, int(2 * j) + 1):  # m_half = ±1,...,±2j
            moves.append((step, mh))
            moves.append((step, -mh))

    K = int(np.ceil(A_max / dA))
    # layer：当前穿孔数的状态；total：所有穿孔数累积
    layer = {(0, 0): 1.0}
    total = {(0, 0): 1.0}
    for _ in range(K):  # 穿孔数上限（每穿孔至少占 1 bin）
        nxt = {}
        for (ab, mh), w in layer.items():
            for step, dmh in moves:
                ab2 = ab + step
                if ab2 > K:
                    continue
                key = (ab2, mh + dmh)
                nxt[key] = nxt.get(key, 0.0) + w
        if not nxt:
            break
        for key, w in nxt.items():
            total[key] = total.get(key, 0.0) + w
        layer = nxt

    # 只取投影 M_half=0，按面积 bin 累积
    counts = np.zeros(K + 1)
    for (ab, mh), w in total.items():
        if mh == 0:
            counts[ab] += w
    edges = np.arange(K + 1) * dA
    cum = np.cumsum(counts)
    return edges, cum


def fit_three(A, S, A_min):
    m = A >= A_min
    X = np.column_stack([A[m], np.ones(m.sum()), np.log(A[m])])
    c1, c0, c_log = np.linalg.lstsq(X, S[m], rcond=None)[0]
    return c1, c0, c_log


def main():
    # ---------- Part A ----------
    ns, S_exact, S_stir = spin_half_counting(n_max=400)
    # 拟合精确熵：S = c1 n + c0 + c_log ln n
    m = ns >= 40
    X = np.column_stack([ns[m], np.ones(m.sum()), np.log(ns[m])])
    c1, c0, c_log = np.linalg.lstsq(X, S_exact[m], rcond=None)[0]

    print("=" * 64)
    print("Part A 纯 j=1/2：可区分穿孔 + 投影约束")
    print("=" * 64)
    print(f"  线性系数 c1 = {c1:.6f}（理论 ln2 = {log(2):.6f}）")
    print(f"  常数   c0 = {c0:.6f}（理论 0.5 ln(2/pi) = {0.5*log(2/np.pi):.6f}）")
    print(f"  对数   c_log = {c_log:.6f}  （目标 -0.5）")
    print(f"  Stirling 与精确熵最大偏差：{np.max(np.abs(S_exact-S_stir)):.3e}")

    # 无投影对照：2^n（说明投影约束是 -1/2 来源）
    S_noproj = ns * log(2.0)
    print("\n  无投影约束时熵 = n ln2（纯线性，无对数项）；")
    print("  投影约束 C(n,n/2) 经 Stirling 才产生 -1/2 ln n。")

    # ---------- Part B ----------
    print("\n" + "=" * 64)
    print("Part B 稀疏 DP（可区分 + 投影 M=0）：交叉验证")
    print("=" * 64)
    # B1：纯 j=1/2 DP，大范围（n~300），独立复现 -1/2，验证 DP 实现
    e1, c1cum = multispin_counting(A_max=260.0, dA=0.05, j_max=0.5)
    mk1 = c1cum > 0
    A1, S1 = e1[mk1], np.log(c1cum[mk1])
    _, _, cl1 = fit_three(A1, S1, A_min=60.0)
    print(f"  B1 纯 j=1/2 DP（A<=260）：c_log = {cl1:.5f}"
          f"（目标 -0.5，独立交叉验证 DP）")

    # B2：多自旋 DP（状态数随自旋爆炸，只能取 A<=12，渐近未到）
    edges, cum = multispin_counting(A_max=12.0, dA=0.02, j_max=6.0)
    mask = cum > 0
    A_b, S_b = edges[mask], np.log(cum[mask])
    c1b, c0b, c_log_b = fit_three(A_b, S_b, A_min=5.0)
    print(f"  B2 多自旋 DP（A<=12）：c_log = {c_log_b:.5f}（有限尺寸，渐近未到；")
    print(f"     解析公式(60)保证 A→∞ 净因子 1/sqrt(A) => -1/2）")

    # B1 大范围 c_log 收敛曲线
    mins = np.arange(30.0, 100.1, 10.0)
    clogs_1 = [fit_three(A1, S1, am)[2] for am in mins]

    # ---------- Immirzi（纯 j=1/2 口径） ----------
    # 物理面积 = 4 pi gamma sqrt3 n lP^2；熵 = n ln2。
    # 要求 S = A/(4 lP^2) => gamma = ln2/(2 pi sqrt3)
    gamma_half = log(2.0) / (2.0 * np.pi * np.sqrt(3.0))
    print(f"\n  纯 j=1/2 Immirzi 参数 gamma = ln2/(2 pi sqrt3) = {gamma_half:.6f}")

    # ================= 出图 =================
    fig, ax = plt.subplots(1, 2, figsize=(12.5, 4.6))

    ax[0].plot(ns, S_exact, ".", ms=3, color="#3b6ea5",
               label="精确 $\\ln C(n,n/2)$")
    ax[0].plot(ns, S_stir, "-", color="#c0504d", lw=1.2,
               label=r"Stirling：$n\ln2-\frac{1}{2}\ln n+\cdots$")
    ax[0].plot(ns, S_noproj, "--", color="gray", lw=1,
               label="无投影 $n\\ln2$")
    ax[0].set_xlabel("穿孔数 n（面积代理变量，∝ A）")
    ax[0].set_ylabel("熵 S")
    ax[0].set_title("纯 j=1/2：投影约束产生 $-1/2$ 对数项")
    ax[0].legend()

    ax[1].axhline(-0.5, color="green", ls="--", label="目标 $-1/2$")
    ax[1].plot(mins, clogs_1, "o-", color="#3b6ea5",
               label="纯 j=1/2 DP（大范围）")
    ax[1].set_xlabel("拟合下限 $A_{\\min}$")
    ax[1].set_ylabel(r"$c_{\log}$")
    ax[1].set_title("DP 独立交叉验证：围绕 $-1/2$")
    ax[1].legend()

    fig.tight_layout()
    f1 = os.path.join(OUT, "knot_counting.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)
    print(f"\n已输出：{f1}")
    return c_log, c_log_b


if __name__ == "__main__":
    main()
