# -*- coding: utf-8 -*-
"""
Mass-conserving JFO cavitation by an explicit fixed-point (Gauss-Seidel)
algorithm on the same periodic cell as reynolds_2d.

The film fraction theta in a cavitated region is marched explicitly upstream
from the rupture boundary, where theta = 1:

    theta_i = min(1, theta_W h_W / h_i)      (U > 0, W = upstream cell)

so the conserved quantity theta h is carried along the flow. The rupture
cell supplies the theta = 1 anchor, which is what the implicit closed-loop
solver lacked. The switch g = (theta >= 1) then weights the Poiseuille
operator, the pressure is re-solved (cavitated cells pinned to p_cav), and the
two are iterated to a fixed point. In full-film cells theta = 1.
"""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from reynolds_2d import spiral_gap


def _solve_pressure(h, dx, dy, mu, U, cav, p_cav):
    """Pressure with cavitated cells pinned to p_cav; full-film normal stencil."""
    ny, nx = h.shape
    cf = cav.astype(float)
    act = 1.0 - cf
    h3 = h ** 3
    h3e = 0.5 * (h3 + np.roll(h3, -1, axis=1))
    h3w = 0.5 * (h3 + np.roll(h3, 1, axis=1))
    h3n = 0.5 * (h3 + np.roll(h3, -1, axis=0))
    h3s = 0.5 * (h3 + np.roll(h3, 1, axis=0))
    cx, cy = 1.0 / dx ** 2, 1.0 / dy ** 2
    Pe, Pw, Pn, Ps = h3e * cx, h3w * cx, h3n * cy, h3s * cy
    diag = -(Pe + Pw + Pn + Ps) * act + cf
    b = (6.0 * mu * U * (np.roll(h, -1, axis=1) - np.roll(h, 1, axis=1))
         / (2.0 * dx)) * act + cf * p_cav
    Pe, Pw, Pn, Ps = Pe * act, Pw * act, Pn * act, Ps * act

    jj, ii = np.meshgrid(np.arange(ny), np.arange(nx), indexing="ij")
    k = jj * nx + ii
    ke = jj * nx + (ii + 1) % nx
    kw = jj * nx + (ii - 1) % nx
    kn = ((jj + 1) % ny) * nx + ii
    ks = ((jj - 1) % ny) * nx + ii
    diag[0, 0], b[0, 0] = 1.0, 0.0
    rows = np.concatenate([k.ravel()] * 5)
    cols = np.concatenate([k.ravel(), ke.ravel(), kw.ravel(), kn.ravel(), ks.ravel()])
    vals = np.concatenate([diag.ravel(), Pe.ravel(), Pw.ravel(),
                           Pn.ravel(), Ps.ravel()])
    A = coo_matrix((vals, (rows, cols)), shape=(nx * ny, nx * ny)).tocsr()
    return spsolve(A, b.ravel()).reshape(ny, nx)


def _march_theta(h, cav, theta):
    """Explicit upwind sweep of theta inside cavitated cells, anchored at 1."""
    ny, nx = h.shape
    for j in range(ny):
        for i in range(nx):
            im = (i - 1) % nx
            if cav[j, i]:
                theta[j, i] = min(1.0, theta[j, im] * h[j, im] / h[j, i])
            else:
                theta[j, i] = 1.0
    np.clip(theta, 0.02, 1.0, out=theta)
    return theta


def solve_jfo(h, dx, dy, mu, U, p_cav=0.0, max_outer=40, tol=1.0e-7):
    """Fixed-point mass-conserving JFO. Returns p, theta, cav, iterations."""
    ny, nx = h.shape
    # bootstrap: monotone active set (same idea as the Reynolds solver)
    cav = np.zeros((ny, nx), dtype=bool)
    p = np.zeros((ny, nx))
    for _ in range(60):
        p = _solve_pressure(h, dx, dy, mu, U, cav, p_cav)
        add = (p < p_cav - 1.0e-10) & (~cav)
        if not np.any(add):
            break
        cav = cav | add
    theta = np.ones((ny, nx))
    for it in range(max_outer):
        theta = _march_theta(h, cav, theta)
        g = (theta >= 1.0 - 1.0e-9)
        cav_new = ~g
        p_new = _solve_pressure(h, dx, dy, mu, U, cav_new, p_cav)
        move = np.linalg.norm(p_new - p) / max(np.linalg.norm(p), 1e-30)
        p, cav = p_new, cav_new
        if move < tol:
            break
    return p, theta, cav, it + 1


def jfo_performance(h, p, theta, cav, dx, dy, mu, U):
    p_mean = np.mean(p)
    dpdx, _ = np.gradient(p, dx, dy)
    tau = np.where(cav, mu * U / (theta * h),
                   mu * U / h + 0.5 * h * dpdx)
    tau_mean = np.mean(tau)
    f = tau_mean / p_mean if p_mean > 0 else np.nan
    return p_mean, tau_mean, f, float(np.mean(cav))


if __name__ == "__main__":
    mu, U = 1.0e-3, 1.0
    X, Y, h, dx, dy = spiral_gap(
        nx=120, ny=120, Lx=1.0e-3, Ly=1.0e-3,
        h0=10.0e-6, hd=6.0e-6, alpha_deg=18.0, groove_ratio=0.5)
    p, theta, cav, iters = solve_jfo(h, dx, dy, mu, U)
    p_mean, tau_mean, f, cf = jfo_performance(h, p, theta, cav, dx, dy, mu, U)
    print("JFO alpha=18 deg (fixed point in %d outer rounds):" % iters)
    print("  load/area = %.4e Pa" % p_mean)
    print("  f         = %.6f" % f)
    print("  cavitated area fraction = %.4f" % cf)
    print("  theta min in cav = %.4f" % theta[cav].min())
    print("  min p = %.3e Pa" % p.min())
