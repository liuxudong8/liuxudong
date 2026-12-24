# -*- coding: utf-8 -*-
"""M6d-29i  s6j 缓存预热后的 raw 15j 单价，以及 n15 = sqrt(prod(2k+1))*raw 的复现"""
import os, sys, time, random, importlib.util
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import dense_lambda_run as dlr
fj = dlr.fj
spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "wigner_15j_fast.py"))
wf = importlib.util.module_from_spec(spec); spec.loader.exec_module(wf)

for j in (9, 20):
    es = {e: float(j) for e in fj.EDGES}
    rnd = random.Random(0)
    combos = [{n: rnd.randint(0, 2*j) for n in range(1, 6)} for _ in range(400)]
    # 预热
    t0 = time.perf_counter()
    for nk in combos:
        wf.fast_15j_raw(es, nk)
    warm = time.perf_counter() - t0
    # 正式计时
    t0 = time.perf_counter()
    for nk in combos:
        wf.fast_15j_raw(es, nk)
    dt = (time.perf_counter() - t0)/len(combos)
    print(f"j={j:2d}: 400 组合预热 {warm:7.2f}s，预热后单价 {dt*1e6:8.1f} us "
          f"(s6j 缓存 {fj.s6j.cache_info().currsize} 条)")