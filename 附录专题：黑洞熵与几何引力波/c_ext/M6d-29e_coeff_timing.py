# -*- coding: utf-8 -*-
"""
M6d-29e  计时：analytic_coefficients（相干系数生成）是真正的瓶颈
================================================================
M6d-29 §5 曾把瓶颈判给"每节点标签 5 重相乘"，并据此估计截断可提速 1e2。
本脚本否证该判断：单个节点的系数生成耗时随 j 近似 x3 增长（指数），
而 5 重和的成本只随标签数多项式增长，截断动不了前者。

用法：python M6d-29e_coeff_timing.py [j1,j2,...]   默认 3,5,7
（j=9 单点约需半小时以上，勿默认加入）
"""
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import dense_lambda_run as dlr

ci, geom = dlr.ci, dlr.geom
cv = dlr.__dict__["cv"]


def main():
    js = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [3, 5, 7]
    pts = geom.regular_4simplex(1.0)
    normals = cv.node_face_normals(pts, 0)
    n_list = [ci.vec_to_angles(normals[b]) for b in (1, 2, 3, 4)]
    print(" j   labels  >1e-12   sec/node   x5 nodes")
    prev = None
    for j in js:
        t0 = time.perf_counter()
        c = ci.analytic_coefficients([j] * 4, n_list)
        dt = time.perf_counter() - t0
        nz = [k for k in c if abs(c[k]) > 1e-12]
        ratio = "" if prev is None else f"  x{dt/prev:.2f}"
        print(f"{j:3d}  {len(c):6d}  {len(nz):6d}  {dt:9.2f}  {5*dt:9.1f}{ratio}",
              flush=True)
        prev = dt


if __name__ == "__main__":
    main()