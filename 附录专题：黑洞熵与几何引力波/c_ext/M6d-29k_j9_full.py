# -*- coding: utf-8 -*-
"""
M6d-29k  j=9：全标签 vs 截断，给 ncut 定价（系数层已用 float 闭式）
=================================================================
系数层 2.18 s（sympy 需 572 s/节点）。全标签 19^5=2.48M 组合，
raw 引擎 ~480 us/组合 => 约 20 min。截断档几乎免费（系数已缓存）。
输出：各档的 |A|、相对差、相位差、耗时。
"""
import os
import sys
import time
import itertools
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import coherent_intertwiner as ci
import dense_lambda_run as dlr
import small_d_fast as sdf
from fast_vertex import node_amps, coeffs_fast

fj, geom, eng = dlr.fj, dlr.geom, dlr.eng
cv = dlr.__dict__["cv"]
spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "wigner_15j_fast.py"))
wf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wf)

D = np.load(os.path.join(HERE, "output", "dense_lambda_run.npz"))
REF = {int(j): complex(r, i) for j, r, i in zip(D["js"], D["re"], D["im"])}

J = 9
t_all = time.perf_counter()
amps, jl, nl = node_amps(float(J))
co = coeffs_fast(float(J), amps, jl, nl)
print(f"五节点系数 {time.perf_counter()-t_all:.2f}s，"
      f"每节点标签 {[len(c) for c in co]}", flush=True)

FULL = [[k for k in c if abs(c[k]) > 1e-12] for c in co]
kc = [max(c, key=lambda k: abs(c[k])) for c in co]
sig = np.sqrt(J / 3.0)
es = {e: float(J) for e in fj.EDGES}


def run(per_node_labels, tag):
    tot = 0.0 + 0.0j
    n = 0
    t0 = time.perf_counter()
    for combo in itertools.product(*per_node_labels):
        nk = {a + 1: combo[a] for a in range(5)}
        cp = 1.0
        for a in range(5):
            cp *= co[a][combo[a]]
        sp = np.sqrt(np.prod([2 * k + 1 for k in combo]))
        tot += cp * sp * wf.fast_15j_raw(es, nk)
        n += 1
    dt = time.perf_counter() - t0
    print(f"  {tag:>10s} 组合 {n:9d}  耗时 {dt:8.1f}s  |A|={abs(tot):.6e}", flush=True)
    return tot, n, dt


ref = REF[J]
print(f"  存档 |A|={abs(ref):.6e}  arg={np.angle(ref):+.6f}", flush=True)
A_full, n_full, t_full = run(FULL, "full")
print(f"  full vs 存档: rel={abs(A_full)/abs(ref)-1:+.3e}  darg={np.angle(A_full/ref):+.3e}",
      flush=True)
for nc in (4.0, 3.0, 2.0, 1.5):
    labs = [[k for k in c if abs(k - kc[a]) <= nc * sig] for a, c in enumerate(co)]
    A, n, dt = run(labs, f"ncut={nc}")
    print(f"      相对 full: rel={abs(A)/abs(A_full)-1:+.3e}  "
          f"darg={np.angle(A/A_full):+.3e}   标签 {[len(x) for x in labs]}", flush=True)