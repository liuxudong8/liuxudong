# -*- coding: utf-8 -*-
"""M6d-41  单扇区相干顶点 j 序列的延伸（为两扇区峰高序列补第 4 个峰）
===============================================================================
目的：测 N = nu_slow/nu_fast = (1+gamma)/(1-gamma)。
     两扇区 A_EPRL(k) = A(j+)A(j-)，gamma=1/2 -> k=2m, j+=3m, j-=m。
     |A_EPRL| = 2E(k)|cos(omega k + 2psi) + cos(gamma*omega k)|，快周期 6.81(k)、
     调制周期 20.44(k)。要看一个完整调制（4 个快峰）需 k 到 20.44 -> j+ 到 30.7。
     故需单扇区 A(j) 延到 j=31。

纪律：不改 output/dense_lambda_run.npz；新点写入 output/M6d-41_extension.npz，
     每点落盘（断点续跑安全）。与既有 npz 合并读取。
运行：python c_ext/M6d-41_extend.py 21 31
"""
import os
import sys
import time
import numpy as np
import importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

BASE = os.path.join(ROOT, "output", "dense_lambda_run.npz")
EXT = os.path.join(ROOT, "output", "M6d-41_extension.npz")


def load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


dl = load_mod("dense_lambda_run", os.path.join(ROOT, "dense_lambda_run.py"))


def main():
    jmin = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    jmax = int(sys.argv[2]) if len(sys.argv) > 2 else 31

    tabs = {}
    for p in (BASE, EXT):
        if os.path.exists(p):
            d = np.load(p)
            for j, r, i, t in zip(d["js"], d["re"], d["im"], d["ts"]):
                tabs[int(j)] = (float(r), float(i), float(t))
    done0 = sorted(tabs)
    print("已有 j: %s" % done0, flush=True)

    for j in range(jmin, jmax + 1):
        if j in tabs:
            print("j=%2d 已有，跳过" % j, flush=True)
            continue
        t0 = time.perf_counter()
        A = dl.coherent_vertex(j)
        dt = time.perf_counter() - t0
        tabs[j] = (A.real, A.imag, dt)
        js = sorted(tabs)
        np.savez(EXT,
                 js=np.array(js),
                 re=np.array([tabs[k][0] for k in js]),
                 im=np.array([tabs[k][1] for k in js]),
                 ts=np.array([tabs[k][2] for k in js]))
        print("j=%2d: Re=%+.4e Im=%+.4e |A|=%.4e 耗时 %.1f s (%s)"
              % (j, A.real, A.imag, abs(A), dt, time.strftime("%H:%M:%S")), flush=True)

    print("完成：%s" % sorted(tabs), flush=True)


if __name__ == "__main__":
    main()
