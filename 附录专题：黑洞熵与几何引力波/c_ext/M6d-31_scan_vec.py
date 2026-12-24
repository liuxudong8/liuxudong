# -*- coding: utf-8 -*-
"""M6d-31：向量化系数层 + 五边形收缩，扫 j=1..N（逐点 append，可断点续跑）"""
import json, os, sys, time
import numpy as np
import coeffs_vec as cvv

OUT = os.path.join("output", "pentagon_Y_1_40.jsonl")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
done = set()
if os.path.exists(OUT):
    for ln in open(OUT, encoding="utf-8"):
        try: done.add(json.loads(ln)["j"])
        except Exception: pass
print("已有点:", sorted(done), flush=True)
for j in range(1, N+1):
    if j in done: continue
    t0 = time.perf_counter()
    A, co, sizes, tc, tp = cvv.amplitude_vec(j)
    dt = time.perf_counter() - t0
    rec = dict(j=j, re=A.real, im=A.imag, absA=abs(A), arg=float(np.angle(A)),
               n=int(np.prod(sizes)), sizes=sizes, t_coeff=tc, t_pent=tp, t_tot=dt,
               src="vec")
    with open(OUT, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n"); f.flush()
    print("j=%2d |A|=%.9e Y=%.6e arg=%+.4f 标签=%-3d 系数 %.1fs 合计 %.1fs"
          % (j, abs(A), abs(A)*j**6, np.angle(A), sizes[0], tc, dt), flush=True)
print("done", flush=True)