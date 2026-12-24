# -*- coding: utf-8 -*-
"""M6d-29a  cheap smoothed single-sector amplitude probe"""
import os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import wigxjpf_engine as eng

EDGES = eng.EDGES

def raw_n15(lam, nodelab=None):
    e = {ed: lam for ed in EDGES}
    if nodelab is None:
        kc = 2.0 * lam / np.sqrt(3.0)
        nodelab = round(kc)
    k = {n: nodelab for n in range(1, 6)}
    return eng.n15(e, k)

t0 = time.perf_counter()
for lam in (1.0, 4.0, 8.0, 12.0, 16.0, 20.0, 24.0, 30.0):
    v = raw_n15(lam)
    print(f"lam={lam:5.1f} k*={round(2*lam/np.sqrt(3)):3d}  n15={v:+.6e}  cum {time.perf_counter()-t0:.2f}s", flush=True)

print()
print("--- smoothed amplitude, lam grid 0.5..24 ---")
lams = np.arange(0.5, 24.01, 0.5)
def smoothed(lam, span=3):
    kc = 2.0*lam/np.sqrt(3.0)
    k0 = int(round(kc))
    sig2 = max(lam/3.0, 0.25)
    ws, vs = [], []
    for d in range(-span, span+1):
        kk = k0 + d
        if kk < 0: continue
        w = np.exp(-(kk-kc)**2/(2*sig2))
        if w < 1e-3: continue
        ws.append(w); vs.append(eng.n15({ed: lam for ed in EDGES}, {n: kk for n in range(1,6)}))
    return sum(w*v for w, v in zip(ws, vs))/sum(ws), k0

av, kk0 = [], []
t0 = time.perf_counter()
for lam in lams:
    v, k0 = smoothed(lam)
    av.append(abs(v)); kk0.append(k0)
print(f"cost {time.perf_counter()-t0:.1f}s for {len(lams)} pts")
av = np.array(av)
y = av*lams**3
for i in range(0, len(lams), 4):
    print(f"  lam={lams[i]:5.1f} k0={kk0[i]:3d} |A|={av[i]:.5e} y={y[i]:+.4f}")
np.save(os.path.join(HERE,'output','gamma_beat_probe.npy'), np.vstack([lams, av, y]))