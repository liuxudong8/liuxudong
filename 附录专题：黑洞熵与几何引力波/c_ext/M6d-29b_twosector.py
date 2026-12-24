# -*- coding: utf-8 -*-
"""M6d-29b  two-sector test on the cheap (magic-label) single-sector amplitude"""
import os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import wigxjpf_engine as eng
OUT = os.path.join(ROOT, "output")
EDGES = eng.EDGES
OM = 0.614787253

def n15_magic(lam):
    e = {ed: lam for ed in EDGES}
    k = {n: round(2.0*lam/np.sqrt(3.0)) for n in range(1, 6)}
    return eng.n15(e, k)

lams = np.arange(0.5, 30.01, 0.5)
t0 = time.perf_counter()
av = np.array([abs(n15_magic(l)) for l in lams])
print(f"[grid] {len(lams)} pts in {time.perf_counter()-t0:.2f}s")
y = av*lams**3

def spec(x, yy, lo=0.02, hi=1.6, n=2000):
    yy = yy - yy.mean()
    Om = np.linspace(lo, hi, n)
    s = np.array([abs(np.dot(yy, np.exp(-1j*o*x)))/len(x) for o in Om])
    idx = np.argsort(s)[::-1]
    pk = []
    for i in idx:
        if all(abs(Om[i]-p[0]) > 0.02 for p in pk):
            pk.append((Om[i], s[i]))
        if len(pk) == 4: break
    return Om, s, pk

print("\n=== A. single sector (magic label): should be ONE line at omega=0.6148 ===")
Om, s, pk = spec(lams, y)
for f, a in pk: print(f"   peak {f:.4f}  power {a:.4e}")
print(f"   peak0/OM-1 = {pk[0][0]/OM-1:+.4f}   (x = {pk[0][0]/OM:.5f})")

print("\n=== B. two-sector product, gamma=1/2 -> lines at OM and OM/2 ===")
for g in (0.5, 1.0/3.0):
    step = 4.0 if g == 0.5 else 3.0
    ks = np.arange(step, 40.0+1e-9, step)
    P, jp, jm = [], [], []
    for k in ks:
        lp, lm = 0.5*(1+g)*k, 0.5*(1-g)*k
        if lp > lams[-1]+1e-9 or lm < lams[0]-1e-9: continue
        P.append(av[int(round((lp-lams[0])/0.5))]*av[int(round((lm-lams[0])/0.5))])
        jp.append(lp); jm.append(lm)
    ks = ks[:len(P)]; P = np.array(P)
    if len(ks) < 6:
        print(f"  gamma={g:.3f}: only {len(ks)} pts, skip"); continue
    y2 = P*ks**3
    Om2, s2, pk2 = spec(ks, y2, 0.05, 1.6)
    print(f"  gamma={g:.4f}  k={ks[0]:.0f}..{ks[-1]:.0f} ({len(ks)} pts)  "
          f"j+ up to {jp[-1]:.1f}, j- up to {jm[-1]:.1f}")
    print(f"    predicted: {OM:.4f} and {g*OM:.4f}")
    for f, a in pk2: print(f"    peak {f:.4f}  power {a:.4e}   x/OM={f/OM:.3f}")
    # power AT the two predicted lines, vs neighbours
    for f in (OM, g*OM, OM*1.5, 0.05):
        yy = y2-y2.mean()
        print(f"    power@{f:.4f} = {abs(np.dot(yy,np.exp(-1j*f*ks)))/len(ks):.4e}")

print("\n=== C. zero ladder of the product (gamma=1/2) vs 5.110 ===")
g = 0.5; step = 2.0
ks = np.arange(step, 40.0+1e-9, step)
P, vals = [], []
for k in ks:
    lp, lm = 0.5*(1+g)*k, 0.5*(1-g)*k
    P.append(av[int(round((lp-lams[0])/0.5))]*av[int(round((lm-lams[0])/0.5))])
for i in range(len(P)-1):
    if P[i]*P[i+1] < 0:
        t = P[i]/(P[i]-P[i+1])
        vals.append(ks[i]+t*(ks[i+1]-ks[i]))
print("   sign-change k:", " ".join(f"{v:.3f}" for v in vals))
if len(vals) > 1:
    print("   spacings   :", " ".join(f"{vars_[1]-vars_[0]:.3f}" for vars_ in zip(vals[:-1], vals[1:])))