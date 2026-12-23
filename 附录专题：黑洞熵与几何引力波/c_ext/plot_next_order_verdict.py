# -*- coding: utf-8 -*-
"""H1/H2 裁决可视化：实测 r(j) vs leading=1 vs λ^-7 次阶预测。"""
import os

import numpy as np
import matplotlib
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

matplotlib.rcParams["font.sans-serif"] = ["Microsoft YaHei"]
matplotlib.rcParams["axes.unicode_minus"] = False

K = 9.35211e-4
om = 10 * np.arccos(-.25)
ph = .324306
r7_real = -0.076

d = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
js = np.array(d["js"], float)
an = K * np.cos(om * js + ph)
r_meas = d["re"] * js ** 6 / an

fig, ax = plt.subplots(figsize=(9, 5.5))
jj = np.linspace(1, 20, 200)
ax.axhline(1.0, color="tab:blue", lw=2, label="leading 主阶预测 r = 1")
ax.plot(jj, 1 + r7_real / jj, color="tab:green", lw=2,
        label=r"$\lambda^{-7}$ 次阶预测 $1+r_7/j\ ,\ r_7=-0.076$")
ax.plot(js, r_meas, "o-", color="tab:red", ms=7, label="精确相干顶点实测 r(j)")
ax.annotate("j=20: r=0.605，持续下滑", xy=(20, 0.605), xytext=(12.5, 0.45),
            arrowprops=dict(arrowstyle="->", color="k"), fontsize=11)
ax.set_xlabel("面自旋 j（=λ）")
ax.set_ylabel(r"振幅比 r = Re·$j^6$ / 解析主阶")
ax.set_title("H1/H2 裁决：次阶修正 O(0.1) 无法解释大 j 系统性下滑 → H2")
ax.set_ylim(0.3, 1.12)
ax.grid(alpha=.3)
ax.legend(loc="lower left", fontsize=10)
fig.tight_layout()
out = os.path.join(ROOT, "output", "next_order_verdict.png")
fig.savefig(fname=out, dpi=140)
print("saved", out)
