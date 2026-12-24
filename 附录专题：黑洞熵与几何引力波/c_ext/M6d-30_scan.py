# -*- coding: utf-8 -*-
"""M6d-30：用五边形收缩扫 j=1..26，落盘 Y=|A| j^6 曲线（逐点 append，可中断续跑）"""
import json, os, time, sys
import numpy as np
import pentagon_15j as pg

OUT = os.path.join("output", "pentagon_Y_1_26.jsonl")
JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 26
done = set()
if os.path.exists(OUT):
    for ln in open(OUT, encoding="utf-8"):
        try:
            done.add(json.loads(ln)["j"])
        except Exception:
            pass
print("已有点:", sorted(done), flush=True)
for j in range(1, JMAX+1):
    if j in done:
        continue
    t0 = time.perf_counter()
    A, n, sizes, tc, tp = pg.amplitude_pentagon(j)
    dt = time.perf_counter() - t0
    rec = dict(j=j, re=A.real, im=A.imag, absA=abs(A), arg=float(np.angle(A)),
               n=n, sizes=sizes, t_coeff=tc, t_pent=tp, t_tot=dt)
    with open(OUT, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec) + "\n")
        f.flush()
    print("j=%2d |A|=%.9e Y=%.6e arg=%+.4f n=%-9d coeff=%.1fs pent=%.2fs" % (
        j, abs(A), abs(A)*j**6, np.angle(A), n, tc, tp), flush=True)
print("done", flush=True)