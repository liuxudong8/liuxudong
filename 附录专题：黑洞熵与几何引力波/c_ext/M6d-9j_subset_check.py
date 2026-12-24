# -*- coding: utf-8 -*-
"""M6d-9j：半整数并入后的分段检验（Δ 是否在低 j / 高 j 一致）。"""
import numpy as np
PSI = 0.04345418075273
def load(p):
    d = np.load(p); return d["js"].astype(float), d["re"]+1j*d["im"]
j1, A1 = load(r"H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz")
j2, A2 = load(r"H:\lean\work\bh_entropy_benchmark\output\halfint_run.npz")
h = {}
for j, a in zip(np.concatenate([j1,j2]), np.concatenate([A1,A2])): h[round(float(j),6)] = a
js = np.array(sorted(h)); A = np.array([h[k] for k in js])
res = (np.angle(A)-PSI*js+np.pi) % (2*np.pi) - np.pi
f = np.where(np.abs(res) < np.pi/2, 1.0, -1.0)*np.abs(A)
print("去重后 %d 点：%s" % (len(js), ", ".join("%.1f" % x for x in js)))

def fit(js, f, deg, sub=None):
    m = np.ones(len(js), bool) if sub is None else sub
    j, y = js[m], np.abs(f[m]); lj = np.log(j)
    best = None
    for D in np.arange(4.80, 5.40, 0.001):
        for z1 in np.arange(2.80, 3.40, 0.002):
            s = np.abs(np.sin(np.pi*(j-z1)/D))
            if s.min() < 1e-8: continue
            Y = np.log(y) - np.log(s)
            M = np.vstack([lj**k for k in range(deg+1)]).T
            c, *_ = np.linalg.lstsq(M, Y, rcond=None)
            r = M@c-Y; v = float(r@r)
            if best is None or v < best[0]: best = (v, D, z1)
    return best

print("\n分段（E 阶数 3）：")
for name, sub in [("全部 j", None), ("j<=12", js<=12), ("j>=9", js>=9),
                  ("j<=8 ", js<=8), ("j>=10", js>=10)]:
    v, D, z = fit(js, f, 3, sub)
    n = len(js) if sub is None else int(sub.sum())
    print("  %-7s n=%2d  Delta=%.4f  z1=%.4f  sigma=%.2f%%" % (name, n, D, z, 100*np.sqrt(v/max(1,n-6))))

print("\n包络自检：取 Delta=5.102, z1=3.098，E=|f|/|sin|，与 j^-6 比")
D0, z0 = 5.102, 3.098
s = np.abs(np.sin(np.pi*(js-z0)/D0))
E = np.abs(f)/s
for j, e in zip(js, E):
    print("   j=%4.1f  E=%.3e   E*j^6=%.3e" % (j, e, e*j**6))
