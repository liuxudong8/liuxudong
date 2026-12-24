# -*- coding: utf-8 -*-
"""M6d-9d：用 20 个精确整数点拟合 |A(j)| 的振荡频率，判别 ImW 与 2pi/10。"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
m0 = np.asarray(np.load(os.path.join(OUT, "geom_vstar.npz"))["m"], complex).reshape(12)
imw = cx.W(m0).imag
imw = imw - 2*np.pi*np.round(imw/(2*np.pi))

f = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
js = np.asarray(f["js"], float)
A = np.asarray(f["re"], float) + 1j*np.asarray(f["im"], float)
y = np.log(np.abs(A))

print("ImW mod 2pi = %.9f" % imw)
print("候选: ImW = %.6f   2pi/10 = %.6f   2ImW = %.6f"
      % (imw, 2*np.pi/10, 2*imw))

def rss_map(w, ph, deg=2):
    t = np.log(np.abs(np.cos(w*js + ph)) + 1e-14)
    r = y - t
    V = np.vander(js, deg + 1)
    coef, *_ = np.linalg.lstsq(V, r, rcond=None)
    res = r - V @ coef
    return float(res @ res)

ws = np.arange(0.55, 0.705, 0.0002)
phs = np.arange(0.0, np.pi, 0.002)
prof = []
best = (1e99, None, None)
for w in ws:
    m = 1e99; bp = None
    for ph in phs:
        v = rss_map(w, ph)
        if v < m:
            m, bp = v, ph
    prof.append((w, m, bp))
    if m < best[0]:
        best = (m, w, bp)

M, W0, P0 = best
n = len(js); k = 5
s2 = M / (n - k)
print("\n最优: omega = %.6f   phi = %.4f   RSS = %.6g" % (W0, P0, M))
print("s^2 = %.4g   s = %.4g   dof = %d" % (s2, np.sqrt(s2), n-k))

thr = M + s2
ok = [w for w, v, p in prof if v <= thr]
print("1 sigma 区间: [%.4f, %.4f]   (宽 %.4f)" % (min(ok), max(ok), max(ok)-min(ok)))

print("\n候选点判决：")
for lbl, w in [("ImW    ", imw), ("2pi/10 ", 2*np.pi/10), ("2ImW   ", 2*imw)]:
    v = min(rss_map(w, p) for p in phs)
    print("   %s w=%.6f   phi重优化后 RSS=%.6g   dRSS/s^2 = %+.2f" % (lbl, w, v, (v-M)/s2))

print("\n剖面：")
for w, v, p in prof[::25]:
    print("   omega=%.4f   RSS=%.6g   (%+.2f s^2)" % (w, v, (v-M)/s2))
