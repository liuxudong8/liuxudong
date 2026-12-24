# -*- coding: utf-8 -*-
"""
M6d-29k  j=9：全标签 vs 截断，给 ncut 定价（系数层已用 float 闭式）
=================================================================
系数层 2.05 s（sympy 需约 572 s/节点）。有效标签 19/节点：半整数 k 的系数
严格为 0（CG 精确杀死，实测 0.00e+00），故 19^5=2.48M 组合。
用法：python M6d-29k_j9_full.py [--skip-full]
  --skip-full 时以存档为参照（full 已单独测得 rel=+1.332e-15）
"""
import os
import sys
import time
import itertools
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import dense_lambda_run as dlr
import fast_vertex as fv

fj = dlr.fj
wf = fv.wf
# 工作目录里脚本与 output 同级；clone 里脚本在 c_ext 下、output 在上一级
ROOT = HERE if os.path.isdir(os.path.join(HERE, "output")) else os.path.dirname(HERE)
D = np.load(os.path.join(ROOT, "output", "dense_lambda_run.npz"))
REF = {int(j): complex(r, i) for j, r, i in zip(D["js"], D["re"], D["im"])}

J = 9
FLOOR = 1e-12

t_all = time.perf_counter()
amps, jl, nl = fv.node_amps(float(J))
co = fv.coeffs_fast(float(J), amps, jl, nl)
eff = [len([k for k in c if abs(c[k]) > FLOOR]) for c in co]
print(f"五节点系数 {time.perf_counter()-t_all:.2f}s，每节点有效标签 {eff}", flush=True)

FULL = [[k for k in c if abs(c[k]) > FLOOR] for c in co]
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

if "--skip-full" in sys.argv:
    A_full = ref
    print("  full 跳过，以存档为参照（full 已测 rel=+1.332e-15）", flush=True)
else:
    A_full, n_full, t_full = run(FULL, "full")
    print(f"  full vs 存档: rel={abs(A_full)/abs(ref)-1:+.3e}  "
          f"darg={np.angle(A_full/ref):+.3e}", flush=True)

for nc in (4.0, 3.0, 2.0, 1.5):
    labs = [[k for k in c
             if abs(c[k]) > FLOOR and abs(k - kc[a]) <= nc * sig]
            for a, c in enumerate(co)]
    A, n, dt = run(labs, f"ncut={nc}")
    print(f"      相对 full: rel={abs(A)/abs(A_full)-1:+.3e}  "
          f"darg={np.angle(A/A_full):+.3e}   标签 {[len(x) for x in labs]}",
          flush=True)