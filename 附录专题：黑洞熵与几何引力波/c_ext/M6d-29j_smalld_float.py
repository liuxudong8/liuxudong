# -*- coding: utf-8 -*-
"""
M6d-29j  用 float 闭式替换 small_d，并在 j=1..8 上与存档逐位比对
================================================================
四步：
 A) small_d 闭式 vs sympy：j=0..6，多个 beta，逐元 max|diff|
 B) 引擎等价：n15 vs sqrt(prod(2k+1))*raw，随机组合上的相对差
 C) analytic_coefficients 快慢两版逐系数比对 + 计时
 D) 完整顶点 j=1..8 vs output/dense_lambda_run.npz（|A| 与 arg）
     j<=5 用 eng.n15（与存档同引擎，单测系数层）
     j>=6 用 sqrt(prod)*raw（4.6 倍加速，另报引擎交换的代价）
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

fj, geom, eng = dlr.fj, dlr.geom, dlr.eng
cv = dlr.__dict__["cv"]
spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "wigner_15j_fast.py"))
wf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wf)

D = np.load(os.path.join(HERE, "output", "dense_lambda_run.npz"))
REF = {int(j): complex(r, i) for j, r, i in zip(D["js"], D["re"], D["im"])}
REF_T = {int(j): float(t) for j, t in zip(D["js"], D["ts"])}


def node_amps(face_j):
    """五节点的振幅向量（快版），及对应的 (j_list,n_list) 供 CG 使用。"""
    pts = geom.regular_4simplex(1.0)
    amps, jl, nl = [], [], []
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        j_list = [face_j] * 4
        amps.append([sdf.coherent_amp(j, n) for j, n in zip(j_list, n_list)])
        jl.append(j_list)
        nl.append(n_list)
    return amps, jl, nl


def coeffs_fast(face_j, amps, jl, nl):
    """与 ci.analytic_coefficients 完全相同的循环与求和次序，只换振幅来源。"""
    out = []
    for node in range(5):
        j_list, n_list, A = jl[node], nl[node], amps[node]
        off = [int(j) for j in j_list]
        coeffs = {}
        for k in fj.spin_values(2 * j_list[0]):
            s = 0.0
            for q in fj.mvals(k):
                left = 0.0
                for m1 in fj.mvals(j_list[0]):
                    for m2 in fj.mvals(j_list[1]):
                        c12 = fj.cg(j_list[0], m1, j_list[1], m2, k, q)
                        if c12:
                            left += c12 * A[0][int(m1 + off[0])] * A[1][int(m2 + off[1])]
                right = 0.0
                for m3 in fj.mvals(j_list[2]):
                    for m4 in fj.mvals(j_list[3]):
                        c34 = fj.cg(j_list[2], m3, j_list[3], m4, k, -q)
                        if c34:
                            right += c34 * A[2][int(m3 + off[2])] * A[3][int(m4 + off[3])]
                sg = 1.0 if int(round(2 * (k - q))) % 4 == 0 else -1.0
                s += sg * left * right
            coeffs[k] = s / np.sqrt(2 * k + 1)
        out.append(coeffs)
    return out


def vertex_from(coeffs, face_j, engine):
    ks = [[k for k in c if abs(c[k]) > 1e-12] for c in coeffs]
    es = {e: face_j for e in fj.EDGES}
    tot = 0.0 + 0.0j
    n = 0
    for combo in itertools.product(*ks):
        nk = {a + 1: combo[a] for a in range(5)}
        cp = 1.0
        for a in range(5):
            cp *= coeffs[a][combo[a]]
        if engine == "n15":
            tot += cp * eng.n15(es, nk)
        else:
            sp = np.sqrt(np.prod([2 * k + 1 for k in combo]))
            tot += cp * sp * wf.fast_15j_raw(es, nk)
        n += 1
    return tot, n, [len(x) for x in ks]


def main():
    print("=" * 76)
    print("A) small_d 闭式 vs sympy")
    worst = 0.0
    for j in range(0, 7):
        for beta in (0.1, 0.7423, 1.3181, 1.9106, 2.4, 3.0):
            ref = ci.small_d(j, beta)
            mine = sdf.small_d(j, beta)
            if ref.shape != mine.shape:
                print(f"   j={j} 形状不符 {ref.shape} vs {mine.shape}")
                continue
            worst = max(worst, np.abs(ref - mine).max())
    print(f"   j=0..6 x 6 个 beta：max|diff| = {worst:.3e}")
    t0 = time.perf_counter()
    for _ in range(200):
        sdf.small_d(12, 1.0)
    print(f"   闭式 j=12 一次 {1000*(time.perf_counter()-t0)/200:.3f} ms（含缓存命中）")

    print("=" * 76)
    print("B) 引擎等价：n15 vs sqrt(prod(2k+1))*raw")
    rng = np.random.default_rng(1)
    for j in (6, 8):
        es = {e: float(j) for e in fj.EDGES}
        w = 0.0
        for _ in range(100):
            nk = {n: int(rng.integers(0, 2 * j + 1)) for n in range(1, 6)}
            a = eng.n15(es, nk)
            sp = np.sqrt(np.prod([2 * k + 1 for k in nk.values()]))
            b = sp * wf.fast_15j_raw(es, nk)
            if abs(a) > 1e-10:
                w = max(w, abs(a - b) / abs(a))
        print(f"   j={j}: 100 组合，max 相对差 = {w:.3e}")

    print("=" * 76)
    print("C) analytic_coefficients 快慢两版（节点 0）")
    for j in (1, 2, 3, 4):
        amps, jl, nl = node_amps(float(j))
        t0 = time.perf_counter()
        slow = ci.analytic_coefficients(jl[0], nl[0])
        t_slow = time.perf_counter() - t0
        t0 = time.perf_counter()
        fast = coeffs_fast(float(j), amps, jl, nl)[0]
        t_fast = time.perf_counter() - t0
        w = max(abs(fast[k] - slow[k]) / max(abs(slow[k]), 1e-30)
                for k in slow if abs(slow[k]) > 1e-14)
        print(f"   j={j}: sympy {t_slow:8.3f}s  float {t_fast:8.3f}s  "
              f"加速 {t_slow/max(t_fast,1e-9):7.1f}x  系数 max 相对差 {w:.2e}")

    print("=" * 76)
    print("D) 完整顶点 vs 存档")
    print(f"{'j':>3} {'labels':>22} {'combo':>9} {'engine':>7} {'耗时s':>8} "
          f"{'|A|rel':>10} {'darg':>10} {'存档s':>8}")
    for j in range(1, 9):
        eng_name = "n15" if j <= 5 else "raw"
        t0 = time.perf_counter()
        amps, jl, nl = node_amps(float(j))
        co = coeffs_fast(float(j), amps, jl, nl)
        A, n, lab = vertex_from(co, float(j), eng_name)
        dt = time.perf_counter() - t0
        ref = REF[j]
        print(f"{j:3d} {str(lab):>22} {n:9d} {eng_name:>7} {dt:8.1f} "
              f"{abs(A)/abs(ref)-1:+10.2e} {np.angle(A/ref):+10.2e} {REF_T[j]:8.1f}",
              flush=True)

    print("=" * 76)
    print("E) 系数层耗时（五节点，j=9,12,16,20 外推验证）")
    for j in (9, 12):
        t0 = time.perf_counter()
        amps, jl, nl = node_amps(float(j))
        co = coeffs_fast(float(j), amps, jl, nl)
        nk = [len([k for k in c if abs(c[k]) > 1e-12]) for c in co]
        print(f"   j={j}: 五节点系数 {time.perf_counter()-t0:8.2f}s  "
              f"标签数 {nk}  (sympy 预计 {202*( (2*j+1)/15 )**4.4:8.0f}s)")


if __name__ == "__main__":
    main()