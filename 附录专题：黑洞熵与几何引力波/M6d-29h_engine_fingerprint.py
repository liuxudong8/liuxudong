# -*- coding: utf-8 -*-
"""M6d-29h  引擎指纹：fast_15j_raw vs eng.n15 的速度与归一化关系
若 n15 == sqrt(prod(2k+1)) * raw 且 raw 快 ~60x，则 j=9..20 那个"失落的快路径"
就还在盘上（wigner_15j_fast + 显式 sqrt 因子），只是 dense_lambda_run 没用它。
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dense_lambda_run as dlr

fj, eng = dlr.fj, dlr.eng
import importlib.util
spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "wigner_15j_fast.py"))
wf = importlib.util.module_from_spec(spec); spec.loader.exec_module(wf)

print("归档第二段每组合：j=9 -> 13.73 us, j=20 -> 73.76 us")
print(f"{'j':>3} {'labels':>28} {'raw(us)':>9} {'n15(us)':>9} {'n15/raw':>9} {'sqrtP':>9}")
rng = np.random.default_rng(0)
for j in (9, 12, 16, 20):
    es = {e: float(j) for e in fj.EDGES}
    tot_r = tot_n = 0.0
    n_rep = 3
    cases = []
    for _ in range(n_rep):
        nk = {n: int(rng.integers(max(0, j-2), j+3)) for n in range(1, 6)}
        cases.append(nk)
    t0 = time.perf_counter()
    for _ in range(3):
        for nk in cases:
            r = wf.fast_15j_raw(es, nk)
    tr = (time.perf_counter()-t0)/9
    t0 = time.perf_counter()
    for _ in range(3):
        for nk in cases:
            n = eng.n15(es, nk)
    tn = (time.perf_counter()-t0)/9
    nk = cases[0]
    r = wf.fast_15j_raw(es, nk); n = eng.n15(es, nk)
    sp = float(np.sqrt(np.prod([2*k+1 for k in nk.values()])))
    print(f"{j:3d} {str(list(nk.values())):>28} {tr*1e6:9.1f} {tn*1e6:9.1f} "
          f"{tn/tr:9.1f} {sp:9.4f}   n15/raw={n/r if r else 0:9.4f}")