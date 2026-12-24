# -*- coding: utf-8 -*-
"""用精确相干 15j 振幅判定：相位步长是 ImW 还是 2*ImW？"""
import os
import numpy as np
import cx_action as cx

OUT = os.path.join(cx.sa.ROOT, "output")
m0 = np.asarray(np.load(os.path.join(OUT, "geom_vstar.npz"))["m"], complex).reshape(12)
W = cx.W(m0)
imw = W.imag - 2*np.pi*np.round(W.imag/(2*np.pi))
print("ImW = %.15f   (mod 2pi) = %.15f" % (W.imag, imw))

f = np.load(os.path.join(OUT, "dense_lambda_run.npz"))
js = np.asarray(f["js"], float); re = np.asarray(f["re"], float); im = np.asarray(f["im"], float)
A = re + 1j*im
n = np.abs(A)
print("\n j     |A|          arg(A)      |A|/|A|max")
for j, v, a in zip(js, n, np.angle(A)):
    print("%3.0f  %.6e  %+.6f   %.4e" % (j, v, a, v/n.max()))

ln = np.log(np.maximum(n, 1e-300))
print("\n=== 拟合 |A| ~ C * |cos(w*j)| 形状（只比形状，用相关） ===")
def corr(w):
    t = np.log(np.abs(np.cos(w*js)) + 1e-12)
    t = t - t.mean()
    y = ln - ln.mean()
    return float((t*y).sum()/np.sqrt((t*t).sum()*(y*y).sum()))
for lbl, w in [("ImW          (j*W )", imw),
               ("2*ImW        (j*2W)", 2*imw),
               ("pi/5 = 0.6283      ", np.pi/5),
               ("pi/imw*imw/2       ", imw/2)]:
    print("  w = %.7f  相关 = %+.5f   %s" % (w, corr(w), lbl))

ws = np.linspace(0.3, 1.6, 1301)
cs = np.array([corr(w) for w in ws])
k = int(np.argmax(cs))
print("\n  最优 w = %.6f   相关 = %+.5f" % (ws[k], cs[k]))
print("  ImW   = %.6f" % imw)
print("  2*ImW = %.6f" % (2*imw))
print("  最优 w 与 ImW 之比   = %.4f" % (ws[k]/imw))
print("  最优 w 与 2ImW 之比  = %.4f" % (ws[k]/(2*imw)))

print("\n=== 相位 arg(A) 与 j*ImW / j*2ImW 的一致性（模 2pi） ===")
pa = np.angle(A)
for lbl, w in [("j*ImW", imw), ("j*2ImW", 2*imw)]:
    pred = np.angle(np.exp(1j*w*js))
    d = np.abs(np.angle(np.exp(1j*(pa-pred))))
    print("  %-7s  |dphi| 中位 = %.4f rad   最大 = %.4f" % (lbl, np.median(d), d.max()))
