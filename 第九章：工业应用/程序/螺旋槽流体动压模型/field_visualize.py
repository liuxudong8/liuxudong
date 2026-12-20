# -*- coding: utf-8 -*-
"""Visualise the spiral-groove geometry and the three pressure solutions."""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from reynolds_2d import spiral_gap, solve_pressure
from reynolds_cav_2d import solve_reynolds_cav
from jfo_2d import solve_jfo

mu, U = 1.0e-3, 1.0
X, Y, h, dx, dy = spiral_gap(
    nx=120, ny=120, Lx=1.0e-3, Ly=1.0e-3,
    h0=10.0e-6, hd=6.0e-6, alpha_deg=18.0, groove_ratio=0.5)
p_full = solve_pressure(h, dx, dy, mu, U)
p_rey, cav_rey = solve_reynolds_cav(h, dx, dy, mu, U)
p_jfo, theta_jfo, cav_jfo, _ = solve_jfo(h, dx, dy, mu, U)

fig, axes = plt.subplots(2, 2, figsize=(11, 9))
ext = [0, 1.0, 0, 1.0]
im0 = axes[0, 0].imshow(h * 1e6, origin="lower", extent=ext, cmap="gray")
axes[0, 0].set_title("gap h (um): tilted groove/land")
fig.colorbar(im0, ax=axes[0, 0])
im1 = axes[0, 1].imshow(p_jfo / 1e3, origin="lower", extent=ext, cmap="viridis")
axes[0, 1].set_title("JFO pressure (kPa)")
fig.colorbar(im1, ax=axes[0, 1])
im2 = axes[1, 0].imshow(theta_jfo, origin="lower", extent=ext, cmap="plasma",
                        vmin=0.5, vmax=1.0)
axes[1, 0].set_title("film fraction theta (JFO)")
fig.colorbar(im2, ax=axes[1, 0])
axes[1, 1].imshow(cav_jfo, origin="lower", extent=ext, cmap="Reds")
axes[1, 1].set_title("cavitated cells (JFO), fraction %.4f" % np.mean(cav_jfo))
for ax in axes.ravel():
    ax.set_xlabel("x (mm)")
    ax.set_ylabel("y (mm)")
fig.tight_layout()
out1 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "field_2d.png")
fig.savefig(out1, dpi=130)
print("saved:", out1)

# x-profile comparison along a representative row
row = 60
xx = np.linspace(0, 1.0, 120)
fig2, ax = plt.subplots(figsize=(9, 5))
ax.plot(xx, p_full[row] / 1e3, label="full-film (negative allowed)")
ax.plot(xx, p_rey[row] / 1e3, "--", label="Reynolds Swift-Stieber")
ax.plot(xx, p_jfo[row] / 1e3, ":", lw=2, label="JFO mass-conserving")
ax.axhline(0, color="k", lw=0.8)
ax.set_xlabel("x (mm)")
ax.set_ylabel("pressure (kPa)")
ax.set_title("pressure along x at y row %d" % row)
ax.legend()
ax.grid(alpha=0.3)
fig2.tight_layout()
out2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pressure_x_compare.png")
fig2.savefig(out2, dpi=130)
print("saved:", out2)
