# -*- coding: utf-8 -*-
"""M6d-9e：滑窗拟合（粗扫+细化，向量化），看 omega_eff 是否随 j 漂向 ImW。"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
m0 = np.asarray(np.load(os.path.join(OUT, "geom_vstar.npz"))["m"], complex).reshape(12)
imw = cx.W(m0).imag
imw = imw - 2*np.pi*np.round(imw/(2*np.pi))

f = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
js_all = np.asarray(f["js"], float)
A_all = np.asarray(f["re"], float) + 1j*np.asarray(f["im"], float)

def fit(js, y, deg=1):
    V = np.vander(js, deg + 1)
    Minv = np.linalg.inv(V.T @ V)
    def scan(wlo, whi, nw, wstep_ph):
        ws = np.linspace(wlo, whi, nw)
        phs = np.arange(0.0, np.pi, wstep_ph)
        PH, WJ = np.meshgrid(phs, ws)          # (nw, nph)
        ph = PH.ravel(); w = WJ.ravel()
        T = np.log(np.abs(np.cos(np.outer(js, w) + ph[None, :])) + 1e-14)  # (n, G)
        Y = y[:, None] - T
        Vy = V.T @ Y                            # (deg+1, G)
        proj = V @ (Minv @ Vy)                  # (n, G)
        R = Y - proj
        rss = np.einsum('ng,ng->g', R, R)
        k = int(np.argmin(rss))
        return w[k], ph[k], float(rss[k])
    w0, p0, r0 = scan(0.50, 0.75, 251, 0.02)
    w1, p1, r1 = scan(max(0.50, w0-0.004), min(0.75, w0+0.004), 81, 0.002)
    w2, p2, r2 = scan(max(0.50, w1-0.0004), min(0.75, w1+0.0004), 41, 0.0002)
    # 1 sigma：在最优 phi 附近、w 方向 ±
    n = len(js); s2 = r2/max(n-deg-2, 1)
    ws = np.arange(w2-0.02, w2+0.02, 0.0002)
    phs = np.arange(max(0.0, p2-0.06), min(np.pi, p2+0.06), 0.001)
    PH, WJ = np.meshgrid(phs, ws); ph = PH.ravel(); w = WJ.ravel()
    T = np.log(np.abs(np.cos(np.outer(js, w) + ph[None, :])) + 1e-14)
    Y = y[:, None] - T
    proj = V @ (Minv @ (V.T @ Y))
    R = Y - proj
    rss = np.einsum('ng,ng->g', R, R)
    ok = ws[np.unique(np.where(rss.reshape(len(ws), len(phs)) <= r2 + s2)[0])]
    lo, hi = (ok.min(), ok.max()) if ok.size else (np.nan, np.nan)
    return w2, (hi-lo)/2, r2, s2

print("ImW mod 2pi = %.6f    2pi/10 = %.6f\n" % (imw, 2*np.pi/10))
print(" 窗口         点数  omega_best   sigma_w   omega/ImW   2pi/10 偏多少 sigma")
wins = [(1,6),(2,8),(4,10),(6,12),(8,14),(10,16),(12,18),(15,20),(10,20),(1,20)]
recs = []
for lo, hi in wins:
    m = (js_all >= lo) & (js_all <= hi)
    js = js_all[m]; y = np.log(np.abs(A_all[m]))
    if len(js) < 6: continue
    w, sw, r2, s2 = fit(js, y)
    nsig = (2*np.pi/10 - w)/max(sw, 1e-9)
    print(" j=%2.0f-%-2.0f      %2d    %.6f    %.5f     %.4f      %+.2f"
          % (lo, hi, len(js), w, sw, w/imw, nsig))
    recs.append((lo, hi, w, sw))

print("\n1/j 漂移检验（加权线性回归 omega vs 1/j_center）：")
jc = np.array([2.0/(lo+hi) for lo, hi, w, sw in recs])   # 1/j_center
om = np.array([w for lo, hi, w, sw in recs])
sg = np.array([max(sw, 1e-4) for lo, hi, w, sw in recs])
Wt = 1.0/sg**2
Vm = np.vander(jc, 2)
A2 = Vm.T @ (Vm * Wt[:, None])
b2 = Vm.T @ (om * Wt)
c = np.linalg.solve(A2, b2)
cov = np.linalg.inv(A2)
print("   omega = (%.6f +- %.6f) + (%.4f +- %.4f) / j_center"
      % (c[0], np.sqrt(cov[0,0]), c[1], np.sqrt(cov[1,1])))
print("   1/j -> 0 极限 = %.6f" % c[0])
print("   ImW   = %.6f   -> 差 %.5f  (%.2f sigma)" % (imw, c[0]-imw, abs(c[0]-imw)/np.sqrt(cov[0,0])))
print("   2pi/10= %.6f   -> 差 %.5f  (%.2f sigma)" % (2*np.pi/10, c[0]-2*np.pi/10,
      abs(c[0]-2*np.pi/10)/np.sqrt(cov[0,0])))
