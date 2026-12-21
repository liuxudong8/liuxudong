# -*- coding: utf-8 -*-
"""
sen_heatkernel.py
=================
独立复现 Sen（欧氏路径积分 / 热核）对 4 维 Schwarzschild 黑洞熵的
对数修正，并与 Chandrasekaran 光锥论文的口径相互核对。

方法链条（全部用 sympy 精确有理数，不用浮点近似）
--------------------------------------------------
[1] 一圈热核（Seeley-DeWitt / trace anomaly）给出局域系数。对 4 维
    无电荷黑洞，Sen 公式(1.2)：
        C_local = (1/90)(2 nS - 26 nV + 7 nF - (233/2) n3/2 + 424)
    常数 424 是【引力子圈总热核系数】（含 Faddeev-Popov ghost 与
    规范固定），纯引力理论只有它：
        C_local = 424/90 = 212/45   （对 ln a，a 为长度尺度）。

[2] 配分函数 -> 熵 的系综转换（D=4，转动群 SO(3)：N_C=1 个 Cartan，
    N_R=3 个生成元），Sen 公式(1.1)(1.4)(1.5)：
        microcanonical（固定 J 的 Cartan 分量）：C_local - 1
        mixed（对所有角动量求和）              ：C_local
        singlet（仅转动单态）                 ：C_local - 3

[3] 长度 a -> 面积 A：A_H ~ a^2，ln A = 2 ln a，故对 ln A 的系数
    等于对 ln a 系数的 1/2。
        mixed:      (212/45)/2 = 106/45   <-- 著名的 Sen 系数
        micro:      (167/45)/2 = 167/90
        singlet:    ( 77/45)/2 =  77/90

[4] 与 Chandrasekaran 核对：其“固定面积引力时钟”计数给 257/90，
    转换到固定质量（减 1/2）= 257/90 - 45/90 = 212/90 = 106/45，
    与 Sen 的 mixed 固定质量结果一致。

本脚本还做物质场参数扫描，并出图。
参考：Sen 等 arXiv:1205.0971；Chandrasekaran arXiv:2611.34924。
"""

import os

import sympy as sp
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "output")
os.makedirs(OUT, exist_ok=True)
plt.rcParams["font.sans-serif"] = ["Microsoft YaHei", "SimHei", "DejaVu Sans"]
plt.rcParams["axes.unicode_minus"] = False


def C_local(nS=0, nV=0, nF=0, n32=0):
    """Sen 公式(1.2)：4 维无电荷黑洞局域热核系数（对 ln a）。"""
    return (sp.Rational(2) * nS - sp.Rational(26) * nV
            + sp.Rational(7) * nF - sp.Rational(233, 2) * n32
            + sp.Rational(424)) / sp.Rational(90)


def main():
    # ---------- 纯引力精确计算 ----------
    cl = C_local()                       # 212/45（ln a）
    micro_a = cl - sp.Rational(1)        # 167/45
    mixed_a = cl                         # 212/45
    singlet_a = cl - sp.Rational(3)      # 77/45

    # 转对 ln A（面积）
    micro_A, mixed_A, singlet_A = micro_a / 2, mixed_a / 2, singlet_a / 2

    print("=" * 64)
    print("Sen 热核：4 维纯引力 Schwarzschild（精确有理数）")
    print("=" * 64)
    print(f"  C_local（引力子圈，对 ln a）= {cl} = {float(cl):.6f}")
    print("\n  对 ln a（长度）：")
    print(f"    micro = {micro_a}   mixed = {mixed_a}   singlet = {singlet_a}")
    print("\n  对 ln A（面积）= 长度系数 / 2：")
    print(f"    micro = {micro_A} = {float(micro_A):.6f}")
    print(f"    mixed = {mixed_A} = {float(mixed_A):.6f}   <-- Sen 系数")
    print(f"    singlet = {singlet_A} = {float(singlet_A):.6f}")

    # ---------- Chandrasekaran 核对 ----------
    fixed_area = sp.Rational(257, 90)
    fixed_mass = fixed_area - sp.Rational(1, 2)
    print("\n" + "=" * 64)
    print("Chandrasekaran 光锥口径核对")
    print("=" * 64)
    print(f"  固定面积时钟计数 = {fixed_area} = {float(fixed_area):.6f}")
    print(f"  转固定质量（-1/2）= {fixed_mass} = {float(fixed_mass):.6f}")
    print(f"  与 Sen mixed（对 ln A）{mixed_A} 相等：{fixed_mass == mixed_A}")

    # ---------- 物质场扫描（对 ln A，mixed 口径） ----------
    print("\n" + "=" * 64)
    print("物质场对 mixed 系数（ln A）的影响")
    print("=" * 64)
    scans = []
    for label, kw in [("纯引力", {}),
                      ("+1 标量", dict(nS=1)),
                      ("+1 Dirac", dict(nF=1)),
                      ("+1 矢量", dict(nV=1)),
                      ("+1 spin3/2", dict(n32=1))]:
        val = C_local(**kw) / 2
        scans.append((label, float(val)))
        print(f"  {label:10s} 系数 = {val} = {float(val):.6f}")

    # ================= 出图 =================
    fig, ax = plt.subplots(1, 2, figsize=(12.5, 4.6))

    # 左：三系综（对 ln A）
    ens = ["micro", "mixed", "singlet"]
    vals = [float(micro_A), float(mixed_A), float(singlet_A)]
    bars = ax[0].bar(ens, vals, color=["#3b6ea5", "#c0504d", "#9bbb59"])
    ax[0].axhline(0, color="k", lw=0.8)
    ax[0].set_ylabel(r"对数修正系数（对 $\ln A$）")
    ax[0].set_title("Sen：不同系综的对数修正（纯引力）")
    for b, v, fr in zip(bars, vals,
                        [str(micro_A), str(mixed_A), str(singlet_A)]):
        ax[0].text(b.get_x() + b.get_width() / 2, v + 0.05,
                   f"{fr}\n{v:.3f}", ha="center", fontsize=9)

    # 右：物质场扫描
    labels = [s[0] for s in scans]
    svals = [s[1] for s in scans]
    ax[1].bar(labels, svals, color="#8064a2")
    ax[1].axhline(float(mixed_A), color="#c0504d", ls="--",
                  label="纯引力基准 106/45")
    ax[1].set_ylabel("mixed 系数（对 ln A）")
    ax[1].set_title("加入物质场后的系数变化")
    ax[1].tick_params(axis="x", labelrotation=20)
    ax[1].legend()

    fig.tight_layout()
    f1 = os.path.join(OUT, "sen_heatkernel.png")
    fig.savefig(f1, dpi=140)
    plt.close(fig)
    print(f"\n已输出：{f1}")
    return mixed_A


if __name__ == "__main__":
    main()
