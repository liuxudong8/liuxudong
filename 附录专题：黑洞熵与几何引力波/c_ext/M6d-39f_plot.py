# -*- coding: utf-8 -*-
"""M6d-39f 两顶点标度图（三联）
  (左) |A1|, |A2|, nn 对 j（双对数）
  (中) k2nh 对 j（双对数）+ 1/sqrt(4j+2) 参考线
  (右) k2nh*sqrt(4j+2) 对 j，1.0 参考线（纯数判据）
"""
import json, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
rows = {}
for line in open(os.path.join(OUT, "M6d-39_two_vertex.jsonl"), encoding="utf-8"):
    line = line.strip()
    if line:
        r = json.loads(line)
        rows[float(r["j"])] = r
rs = [rows[k] for k in sorted(rows)]
j = np.array([r["j"] for r in rs])

fig, ax = plt.subplots(1, 3, figsize=(15, 4.4))

for k, lab in (("A1", r"$|A_1|$"), ("A2", r"$|A_2|$")):
    y = np.array([abs(complex(*r[k])) for r in rs])
    ax[0].plot(j, y, "o-", ms=4, label=lab)
ax[0].plot(j, [float(r["nn"]) for r in rs], "o-", ms=4, label=r"$nn$")
ax[0].set_xscale("log"); ax[0].set_yscale("log")
ax[0].set_xlabel("j"); ax[0].legend(); ax[0].grid(alpha=.3)
ax[0].set_title("two-vertex amplitudes")

k2nh = np.array([abs(r["k2nh"]) for r in rs])
jj = np.linspace(0.9, j.max() * 1.05, 400)
ax[1].plot(j, k2nh, "o-", ms=4, label=r"$\kappa_{2nh}$")
ax[1].plot(jj, 1 / np.sqrt(4 * jj + 2), "--", lw=1, label=r"$1/\sqrt{4j+2}$")
ax[1].set_xscale("log"); ax[1].set_yscale("log")
ax[1].set_xlabel("j"); ax[1].legend(); ax[1].grid(alpha=.3)
ax[1].set_title(r"$\kappa_{2nh}=nn/|A_{1h}|^2$")

z = k2nh * np.sqrt(4 * j + 2)
ax[2].axhline(1.0, ls="--", lw=1, color="k")
ax[2].plot(j, z, "o-", ms=5)
ax[2].set_xlabel("j"); ax[2].set_ylim(0.9, 1.08); ax[2].grid(alpha=.3)
ax[2].set_title(r"$\kappa_{2nh}\sqrt{4j+2}$  (pure-number test)")
m = z[j >= 5].mean()
ax[2].axhline(m, ls=":", lw=1, color="C3")
ax[2].text(j.min() + .2, m + .006, "mean(j>=5)=%.4f" % m, color="C3", fontsize=9)

fig.tight_layout()
p = os.path.join(OUT, "M6d-39_scaling.png")
fig.savefig(p, dpi=130)
print("figure ->", p)
print("kappa2nh*sqrt(4j+2):", "  ".join("j=%g:%.4f" % (a, b) for a, b in zip(j, z)))
print("mean(j>=5) = %.5f   sd = %.5f" % (z[j >= 5].mean(), z[j >= 5].std(ddof=1)))
