# -*- coding: utf-8 -*-
"""从真实振幅数据测量零点间距与周期，与 cos(2j*ImW) 的预言对比。"""
import os
import numpy as np
from mpmath import mp, mpf, acos, pi

import cx_action as cx

mp.dps = 30
OUT = os.path.join(cx.sa.ROOT, "output")
g = np.load(os.path.join(OUT, "geom_vstar.npz"))
m0 = np.asarray(g["m"], complex).reshape(12)
imw = cx.W(m0).imag - 2*np.pi*np.round(cx.W(m0).imag/(2*np.pi))
print("ImW mod 2pi = %.15f" % imw)
print("预言(指数 j*S=2jW): 周期 = %.6f   零点间距 = %.6f"
      % (2*np.pi/(2*imw), np.pi/(2*imw)))
print("预言(指数 j*W)    : 周期 = %.6f   零点间距 = %.6f"
      % (2*np.pi/imw, np.pi/imw))

f = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
print("\nnpz 键:", list(f.keys()))
js = np.asarray(f["js"], float)
re = np.asarray(f["re"], float)
im = np.asarray(f["im"], float)
ts = np.asarray(f["ts"], float) if "ts" in f else None
A = np.abs(re + 1j*im)
print("js 范围 [%.4f, %.4f]  点数 %d" % (js.min(), js.max(), js.size))
print("|A| 前 6 个: " + " ".join("%.4e" % v for v in A[:6]))
print("|A| 后 3 个: " + " ".join("%.4e" % v for v in A[-3:]))
print("|A| 最大/最小 = %.4e / %.4e" % (A.max(), A.min()))

# 用 log|A| 的局部极小定位
lg = np.log(np.maximum(A, 1e-300))
idx = [i for i in range(1, len(js)-1) if lg[i] < lg[i-1] and lg[i] < lg[i+1]]
print("\n局部极小（j, |A|）:")
for i in idx:
    print("   j = %.4f   |A| = %.4e" % (js[i], A[i]))
if len(idx) >= 2:
    d = np.diff(js[idx])
    print("相邻极小间距: " + " ".join("%.4f" % v for v in d))
    print("平均间距 = %.6f" % d.mean())

# 用 FFT 求主导周期
x = lg - lg.mean()
n = len(x)
sp = np.abs(np.fft.rfft(x))
fr = np.fft.rfftfreq(n, d=(js[1]-js[0]))
order = np.argsort(sp)[::-1]
print("\nFFT 前 5 个频率/周期:")
for k in order[1:6]:
    if fr[k] > 0:
        print("   f = %.5f   T = %.5f   振幅 = %.3e" % (fr[k], 1/fr[k], sp[k]))
