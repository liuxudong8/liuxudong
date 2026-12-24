# -*- coding: utf-8 -*-
"""M6d-9i：把半整数点并入全局零点拟合（§4.6 的执行）。"""
import numpy as np
PSI = 0.04345418075273
def load(p):
    d = np.load(p); return d["js"].astype(float), d["re"]+1j*d["im"]
j1, A1 = load(r"H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz")
j2, A2 = load(r"H:\lean\work\bh_entropy_benchmark\output\halfint_run.npz")
js = np.concatenate([j1, j2]); A = np.concatenate([A1, A2])
o = np.argsort(js); js, A = js[o], A[o]
res = (np.angle(A)-PSI*js+np.pi) % (2*np.pi) - np.pi
sgn = np.where(np.abs(res) < np.pi/2, 1.0, -1.0)
f = sgn*np.abs(A)
print("并入 %d 点（整数 %d + 半整数 %d）；相位残差与 0/pi 的最大偏差 %.1e"
      % (len(js), len(j1), len(j2), np.abs(np.abs(res)-np.where(np.abs(res)<np.pi/2,0,np.pi)).max()))
pr = sorted(zip(js, f))
print("  f(j) 序列:", " ".join("%.1f:%+.2e" % (a,b) for a,b in pr))
lj = np.log(js)

def rss_at(D, deg, zg):
    best = None
    for z1 in zg:
        s = np.abs(np.sin(np.pi*(js-z1)/D))
        if s.min() < 1e-8: continue
        y = np.log(np.abs(f)) - np.log(s)
        M = np.vstack([lj**k for k in range(deg+1)]).T
        c, *_ = np.linalg.lstsq(M, y, rcond=None)
        r = M@c-y; v = float(r@r)
        if best is None or v < best[0]: best = (v, z1)
    return best

print("\n全局拟合（含半整数）：")
for deg in (2,3,4):
    fv=fD=fz=None
    for D in np.arange(4.90,5.30,0.001):
        v,z = rss_at(D,deg,np.arange(2.90,3.30,0.002))
        if fv is None or v<fv: fv,fD,fz=v,D,z
    line = "  E阶数 %d  自由最优 Delta=%.4f (z1=%.4f, RSS=%.6f, omega=%.5f, sigma=%.2f%%)" % (
        deg,fD,fz,fv,np.pi/fD,100*np.sqrt(fv/(len(js)-deg-3)))
    print(line)
    for name,D in [("pi/ImW",5.110025),("2pi/10",5.000000),("pi/(2ImW)",2.555012)]:
        v,z = rss_at(D,deg,np.arange(2.60,3.60,0.002))
        print("      %-9s D=%.6f  z1=%.4f  RSS=%.6f  倍数=%6.1f" % (name,D,z,v,v/fv))
print("\n对照：仅整数点时自由最优 Delta=5.098/5.100/5.102（阶数 2/3/4），2pi/10 倍数 50/207/350")
