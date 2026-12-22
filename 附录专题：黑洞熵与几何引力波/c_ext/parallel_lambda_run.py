# -*- coding: utf-8 -*-
"""24 核并行相干顶点 λ 驱动（全数值系数 + coherent_vertex_c，0 误差口径）。

每个 worker 进程独立算一个整数面自旋 j，结果写 npz，断点续跑。
用法：
    python parallel_lambda_run.py            # 跑 j=1..25
    python parallel_lambda_run.py 9 25       # 指定范围
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, ROOT):
    if _p not in sys.path:
        sys.path.insert(0, _p)

OUT = os.path.join(ROOT, "output", "dense_lambda_run.npz")


def worker_compute(j):
    """子进程：算单个 j 的相干顶点（实/虚）。"""
    import importlib.util
    import j15core_ext as ext
    import coherent_intertwiner_num as cn

    def load(name, fname):
        s = importlib.util.spec_from_file_location(
            name, os.path.join(ROOT, fname))
        m = importlib.util.module_from_spec(s)
        s.loader.exec_module(m)
        return m

    cv = load("cv", "coherent_vertex.py")
    ci = cv.ci
    geom = cv.geom
    lib, ffi = ext.lib, ext.ffi
    lib.wig_table_init(400, 9)
    lib.wig_temp_init(400)

    jf = float(j)
    pts = geom.regular_4simplex(1.0)
    nlab = 2 * j + 1
    cre = np.zeros((5, nlab))
    cim = np.zeros((5, nlab))
    for a in range(5):
        normals = cv.node_face_normals(pts, a)
        others = [b for b in range(5) if b != a]
        n_list = [ci.vec_to_angles(normals[b]) for b in others]
        cc = cn.analytic_coefficients_num([jf] * 4, n_list)
        for k in range(nlab):
            v = complex(cc.get(float(k), 0))
            cre[a, k] = v.real
            cim[a, k] = v.imag
    c_re = ffi.new("double[]", list(cre.flat))
    c_im = ffi.new("double[]", list(cim.flat))
    o_re = ffi.new("double*")
    o_im = ffi.new("double*")
    t0 = time.perf_counter()
    lib.coherent_vertex_c(2 * j, nlab, c_re, c_im, o_re, o_im)
    dt = time.perf_counter() - t0
    return int(j), o_re[0], o_im[0], dt


def load_done():
    if os.path.exists(OUT):
        d = np.load(OUT)
        return (list(d["js"]), list(d["re"]), list(d["im"]),
                list(d["ts"]))
    return [], [], [], []


def main():
    jlo = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    jhi = int(sys.argv[2]) if len(sys.argv) > 2 else 25
    js, re, im, ts = load_done()
    done = set(int(x) for x in js)
    todo = [j for j in range(jlo, jhi + 1) if j not in done]
    if not todo:
        print("全部已完成，无需计算")
        return

    max_workers = min(20, len(todo))
    print(f"待算 j={todo}，并行进程数={max_workers}", flush=True)
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=max_workers) as ex:
        for j, r, i, dt in ex.map(worker_compute, todo):
            js.append(j)
            re.append(r)
            im.append(i)
            ts.append(dt)
            np.savez(OUT, js=js, re=re, im=im, ts=ts)
            print(f"j={j:2d}: Re={r:+.4e} Im={i:+.4e} "
                  f"耗时{dt:.1f}s", flush=True)
    print("全部完成")


if __name__ == "__main__":
    main()
