# -*- coding: utf-8 -*-
"""
2D spiral-groove hydrodynamic Reynolds solver (full-film, no cavitation yet).

Governing equation (steady, incompressible, isoviscous, moving wall speed U
along +x):

    d/dx(h^3 dp/dx) + d/dy(h^3 dp/dy) = 6 mu U dh/dx

A single periodic cell of the unfolded seal is discretised by a cell-centred
finite-volume scheme with periodic wrapping in both x and y. The groove/land
boundary is a straight stripe tilted by the spiral angle alpha (angle between
the groove centreline and the motion direction x):

    s = -X sin(alpha) + Y cos(alpha),  phase = s mod P
    groove (h = h0 + hd) where phase < groove_ratio * P, else land (h = h0)

Angle convention:
  alpha = 0  -> groove parallel to motion, dh/dx = 0, no hydrodynamic load
  alpha = 90 -> groove normal to motion, y-invariant, degenerates to 1D
  practical optimum sits in between (typically 15-20 deg).

This module solves the FULL-FILM problem only. The mass-conserving
JFO/Elrod-Adams cavitation model is added in jfo_2d.py.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve


def spiral_gap(nx, ny, Lx, Ly, h0, hd, alpha_deg, groove_ratio, P=None):
    """Return cell-centred coordinates and gap field h (shape (ny, nx))."""
    dx, dy = Lx / nx, Ly / ny
    x = np.arange(nx) * dx + 0.5 * dx
    y = np.arange(ny) * dy + 0.5 * dy
    X, Y = np.meshgrid(x, y)
    if P is None:
        P = Lx
    a = np.deg2rad(alpha_deg)
    s = -X * np.sin(a) + Y * np.cos(a)
    phase = np.mod(s, P)
    h = np.where(phase < groove_ratio * P, h0 + hd, h0)
    return X, Y, h, dx, dy


def build_operator(h, dx, dy, mu, U):
    """Build periodic finite-volume operator A and right-hand side b."""
    ny, nx = h.shape
    h3 = h ** 3
    # interface conductances (arithmetic mean of neighbour h^3)
    h3e = 0.5 * (h3 + np.roll(h3, -1, axis=1))
    h3w = 0.5 * (h3 + np.roll(h3, 1, axis=1))
    h3n = 0.5 * (h3 + np.roll(h3, -1, axis=0))
    h3s = 0.5 * (h3 + np.roll(h3, 1, axis=0))

    jj, ii = np.meshgrid(np.arange(ny), np.arange(nx), indexing="ij")
    k = jj * nx + ii
    ke = jj * nx + (ii + 1) % nx
    kw = jj * nx + (ii - 1) % nx
    kn = ((jj + 1) % ny) * nx + ii
    ks = ((jj - 1) % ny) * nx + ii

    cx = 1.0 / dx ** 2
    cy = 1.0 / dy ** 2
    diag = -(h3e + h3w) * cx - (h3n + h3s) * cy

    # RHS = 6 mu U (h_e - h_w)/dx, cell-face gap difference
    b = 6.0 * mu * U * (np.roll(h, -1, axis=1) - np.roll(h, 1, axis=1)) / (2.0 * dx)

    rows = np.concatenate([k.ravel(), k.ravel(), k.ravel(), k.ravel(), k.ravel()])
    cols = np.concatenate([k.ravel(), ke.ravel(), kw.ravel(), kn.ravel(), ks.ravel()])
    vals = np.concatenate([diag.ravel(), (h3e * cx).ravel(), (h3w * cx).ravel(),
                           (h3n * cy).ravel(), (h3s * cy).ravel()])
    A = coo_matrix((vals, (rows, cols)), shape=(nx * ny, nx * ny)).tocsr()
    return A, b.ravel()


def solve_pressure(h, dx, dy, mu, U):
    """Solve for gauge pressure p (cell-centred, shape (ny, nx))."""
    ny, nx = h.shape
    A, b = build_operator(h, dx, dy, mu, U)
    # Periodic operator has a constant-pressure null mode. Pin p[0,0] = 0.
    A = A.tolil()
    A[0, :] = 0.0
    A[0, 0] = 1.0
    A = A.tocsr()
    b[0] = 0.0
    p = spsolve(A, b).reshape(ny, nx)
    return p


def performance(h, p, dx, dy, mu, U):
    """Return mean pressure (load/area), mean wall shear, friction coefficient."""
    p_mean = np.mean(p)
    dpdx, _ = np.gradient(p, dx, dy)
    tau = mu * U / h + 0.5 * h * dpdx          # moving-wall shear
    tau_mean = np.mean(tau)
    f = tau_mean / p_mean if p_mean > 0 else np.nan
    return p_mean, tau_mean, f


if __name__ == "__main__":
    # Default representative cell, water (mu=1e-3), U=1 m/s
    mu, U = 1.0e-3, 1.0
    X, Y, h, dx, dy = spiral_gap(
        nx=120, ny=120, Lx=1.0e-3, Ly=1.0e-3,
        h0=10.0e-6, hd=6.0e-6, alpha_deg=18.0, groove_ratio=0.5)
    p = solve_pressure(h, dx, dy, mu, U)
    p_mean, tau_mean, f = performance(h, p, dx, dy, mu, U)
    print("alpha=18 deg full-film:")
    print("  mean pressure (load/area) = %.4e Pa" % p_mean)
    print("  mean wall shear           = %.4e Pa" % tau_mean)
    print("  friction coefficient f    = %.6f" % f)
    print("  p range [%.3e, %.3e] kPa" % (p.min() / 1e3, p.max() / 1e3))
