# -*- coding: utf-8 -*-
"""M6d-31 结构检查：A(j) 是否 = 实函数 x e^{i theta j}；零点用 2/3 次插值对比"""
import json, sys, numpy as np
F = sys.argv[1] if len(sys.argv) > 1 else r"output\pentagon_Y_1_40.jsonl"
rec = sorted([json.loads(l) for l in open(F, encoding="utf-8")], key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec])
d = np.angle(A[1:]/A[:-1])
ord_ = d[d > 0]
theta = float(np.median(ord_))
print("点数 %d，j=1..%d，theta(中位)=%.9f  步长散布 %.2e"
      % (len(js), js[-1], theta, ord_.max()-ord_.min()))
B = A*np.exp(-1j*theta*js)
rel = np.abs(B.imag)/np.abs(B)
print("B = A e^{-i theta j} 的虚/实比：max %.3e  median %.3e  (j>=3: max %.3e)"
      % (rel.max(), np.median(rel), rel[2:].max()))

fl = [int(js[i]) for i in range(len(d)) if d[i] < -1.0]
def root(i0, deg, half):
    lo, hi = max(0, i0-half), min(len(js), i0+half+1)
    p = np.polyfit(js[lo:hi], B.real[lo:hi], deg)
    r = np.roots(p)
    c = [x.real for x in r if abs(x.imag) < 1e-9 and js[lo]-1 <= x.real <= js[hi]+1]
    return min(c, key=lambda x: abs(x-js[i0])) if c else np.nan
print("\n零点：2 次(4 点) / 3 次(5 点) / 3 次(7 点)")
z2, z3, z4 = [], [], []
for f0 in fl:
    i = int(np.where(js == f0)[0][0])
    a, b, c = root(i, 2, 2), root(i, 3, 2), root(i, 3, 3)
    z2.append(a); z3.append(b); z4.append(c)
    print("  (%2d,%2d): %.4f  %.4f  %.4f" % (f0, f0+1, a, b, c))
for nm, z in (("2次/4点", z2), ("3次/5点", z3), ("3次/7点", z4)):
    z = np.array(z); g = np.diff(z)
    print("  %s: 间隔 %s" % (nm, " ".join("%.4f" % x for x in g)))
    tail = g[-4:]
    print("        末四均值 %.5f   末二 %.5f   2pi/P=%.5f"
          % (tail.mean(), g[-2:].mean(), 2*np.pi/tail.mean()))