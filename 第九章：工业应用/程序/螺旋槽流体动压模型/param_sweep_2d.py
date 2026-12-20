# -*- coding: utf-8 -*-
"""Parameter sweeps of the mass-conserving JFO spiral-groove model."""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from reynolds_2d import spiral_gap
from jfo_2d import solve_jfo, jfo_performance

mu = 1.0e-3
base = dict(nx=80, ny=80, Lx=1.0e-3, Ly=1.0e-3,
            h0=10.0e-6, hd=6.0e-6, alpha_deg=18.0, groove_ratio=0.5)


def run(U=1.0, **over):
    p = dict(base)
    p.update(over)
    X, Y, h, dx, dy = spiral_gap(**p)
    pr, th, cav, _ = solve_jfo(h, dx, dy, mu, U)
    return jfo_performance(h, pr, th, cav, dx, dy, mu, U)


def sweep(name, values, make_over):
    load, f, cav = [], [], []
    for v in values:
        lm, tm, ff, cf = run(**make_over(v))
        load.append(lm); f.append(ff); cav.append(cf)
        print("%s=%s  load=%.1f f=%.4f cav=%.4f" % (name, v, lm, ff, cf))
    return np.array(values), np.array(load), np.array(f), np.array(cav)


print("== spiral angle ==")
al = sweep("alpha", [0, 5, 10, 15, 20, 25, 30, 45, 60, 90],
           lambda v: dict(alpha_deg=v))
print("== groove depth ratio hd/h0 ==")
hd_ratios = [0.2, 0.4, 0.6, 0.8, 1.0, 1.5, 2.0]
hd = sweep("hd/h0", hd_ratios, lambda r: dict(hd=r * base["h0"]))
print("== groove width ratio ==")
gr = sweep("ratio", [0.3, 0.4, 0.5, 0.6, 0.7],
           lambda v: dict(groove_ratio=v))
print("== speed U ==")
sp_vals = [0.2, 0.5, 1.0, 2.0, 3.0, 5.0]
sp = sweep("U", sp_vals, lambda v: dict(U=v))

fig, axes = plt.subplots(2, 2, figsize=(12, 9))


def plot3(ax, x, data, title, xlabel):
    ax2 = ax.twinx()
    l1, = ax.plot(x, data[1], "o-", color="tab:blue", label="load/area (Pa)")
    l2, = ax2.plot(x, data[2], "s--", color="tab:red", label="friction f")
    l3, = ax2.plot(x, data[3], "^:", color="tab:green", label="cav fraction")
    ax.set_title(title)
    ax.set_xlabel(xlabel)
    ax.set_ylabel("load/area (Pa)", color="tab:blue")
    ax2.set_ylabel("f / cav fraction", color="tab:red")
    ax.legend(handles=[l1, l2, l3], loc="best", fontsize=8)
    ax.grid(alpha=0.3)


plot3(axes[0, 0], al[0], al, "spiral angle", "alpha (deg)")
plot3(axes[0, 1], hd[0], hd, "groove depth ratio hd/h0", "hd/h0")
plot3(axes[1, 0], gr[0], gr, "groove width ratio", "groove ratio")
plot3(axes[1, 1], sp[0], sp, "sliding speed", "U (m/s)")
fig.tight_layout()
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "param_sweep_2d.png")
fig.savefig(out, dpi=130)
print("saved:", out)
