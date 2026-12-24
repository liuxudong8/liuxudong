# -*- coding: utf-8 -*-
"""半整数/任意 j 的相干 15j 顶点振幅，存 npz。用法: M6d-9g_halfint.py j1 j2 ..."""
import os, sys, time, itertools, importlib.util
import numpy as np

HERE = r"H:\lean\work\bh_entropy_benchmark"
OUT = os.path.join(HERE, "output", "halfint_run.npz")
NOTE = 'M6d-9g_halfint.py 产出。相干 15j 顶点振幅 A(j) 于规则 4-单形几何点（geom.regular_4simplex(1.0)），10 棱同自旋 j，5 个内标签按 coherent_intertwiner.analytic_coefficients 的解析系数求和，15j 由 wigxjpf_engine.n15（精确整数/半整数，非近似）。不读 geom_vstar.npz，与鞍点数据独立。键: js 升序 j / re,im 为 A 的实虚部。combos=(2j+1)^5。增量落盘，重跑同命令行会命中缓存。前置: coherent_intertwiner.py 的三处半整数改动（small_d 用 Rational(round(2j),2)、(-1)**(k-q) 实数化、import Rational）；整数回归标尺 |A(1)|=2.809970e-4, 范数 0.314270。实测: j=1 0.043454 / 1.5 0.065181 / 2.5 0.108635 / 3.5 -2.989503(过零跳 pi)。用途: 判定零点间距是 pi/ImW=5.110 还是 2pi/10=5.000（M6d-9 §4）。'
def load(name, fname):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fname))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

cv = load("cv", "coherent_vertex.py")
eng = load("eng", "wigxjpf_engine.py")
ci = cv.ci; geom = cv.geom; fj = cv.fj

def node_data(face_j):
    pts = geom.regular_4simplex(1.0)
    node_ks, node_coeffs = {}, {}
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        coeffs = ci.analytic_coefficients([face_j]*4, n_list)
        node_ks[a] = [k for k in coeffs if abs(coeffs[k]) > 1e-12]
        node_coeffs[a] = coeffs
    return node_ks, node_coeffs

def amp(face_j):
    node_ks, node_coeffs = node_data(face_j)
    tot = 0.0+0.0j; n = 0
    for combo in itertools.product(*[node_ks[a] for a in range(5)]):
        nk = {a+1: combo[a] for a in range(5)}
        edge = {e: face_j for e in fj.EDGES}
        cp = np.prod([node_coeffs[a][combo[a]] for a in range(5)])
        tot += cp*eng.n15(edge, nk); n += 1
    return tot, n

js = [float(a) for a in sys.argv[1:]] or [1.0, 1.5, 2.5, 3.5]
hist = {}
if os.path.exists(OUT):
    d = np.load(OUT)
    for x, r, i in zip(d["js"], d["re"], d["im"]):
        hist[round(float(x), 6)] = (float(r), float(i))
for j in js:
    if round(j, 6) in hist:
        r, i = hist[round(j, 6)]
        print("j=%.2f  (缓存)  |A|=%.6e  arg=%+.6f" % (j, abs(r+1j*i), np.angle(r+1j*i)))
        continue
    t0 = time.perf_counter()
    A, n = amp(j)
    dt = time.perf_counter()-t0
    hist[round(j, 6)] = (A.real, A.imag)
    ks = sorted(hist)
    np.savez(OUT, js=np.array(ks), re=np.array([hist[k][0] for k in ks]),
             im=np.array([hist[k][1] for k in ks]), note=NOTE)
    print("j=%.2f  combos=%5d  |A|=%.6e  arg=%+.6f  用时 %.1fs"
          % (j, n, abs(A), np.angle(A), dt), flush=True)
