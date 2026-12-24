# -*- coding: utf-8 -*-
"""M6d-30 五边形收缩的验收：①对存档 j=1..9  ②对逐组合串行快路径 j=1..5"""
import numpy as np, time
import pentagon_15j as pg
import fast_vertex as fv

arc = np.load(r"output\dense_lambda_run.npz")
aj = arc["js"].astype(int); are = arc["re"]; aim = arc["im"]
A_arc = are + 1j*aim
ats = arc["ts"]

print("=== A) 对存档（dense_lambda_run.npz）===")
print(f"{'j':>3} {'pentagon |A|':>17} {'rel':>10} {'darg':>10} {'耗时':>8} {'存档 ts':>8} {'倍':>8}")
for j in range(1, 10):
    t0 = time.perf_counter()
    A, n, sizes, tc, tp = pg.amplitude_pentagon(j)
    dt = time.perf_counter() - t0
    ref = A_arc[j-1]
    rel = abs(A - ref)/abs(ref)
    darg = np.angle(A/ref)
    print(f"{j:>3} {abs(A):>17.9e} {rel:>+10.2e} {darg:>+10.2e} "
          f"{dt:>7.2f}s {ats[j-1]:>7.1f}s {ats[j-1]/dt:>7.0f}x")

print()
print("=== B) 对逐组合串行（fast_vertex.vertex_from, raw 引擎）===")
print(f"{'j':>3} {'串行 |A|':>17} {'rel':>10} {'darg':>10}")
for j in range(1, 6):
    As, n, sizes, tc, ts = fv.amplitude(j, engine="raw", ncut=None)
    Ap, _, _, _, _ = pg.amplitude_pentagon(j)
    print(f"{j:>3} {abs(As):>17.9e} {abs(Ap-As)/abs(As):>+10.2e} "
          f"{np.angle(Ap/As):>+10.2e}")