# -*- coding: utf-8 -*-
"""验证 C 扩展：不可约/可约对拍 Python，并测速。"""
import os
import sys
import time
import itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import j15core_ext as ext
lib = ext.lib
ffi = ext.ffi

ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
import importlib.util


def load(name, fname):
    s = importlib.util.spec_from_file_location(
        name, os.path.join(ROOT, fname))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


v2 = load("v2", "independent_4jm_v2.py")
t3 = load("t3", "three_way_red.py")
eng = load("eng", "wigxjpf_engine.py")

# 初始化扩展内的 wigxjpf
lib.wig_table_init(200, 9)
lib.wig_temp_init(200)

SLOT2EDGE = {
    1: (2, 3), 2: (1, 2), 3: (1, 3), 4: (1, 5),
    5: (1, 4), 6: (4, 5), 7: (2, 5), 8: (3, 5),
    9: (3, 4), 10: (2, 4),
}


def build_arrays(face, ik):
    edges = ffi.new("int[10]", [int(2 * face)] * 10)
    ks = ffi.new("int[5]", [int(2 * ik[n]) for n in range(1, 6)])
    return edges, ks


face = 1.0
edge = {e: face for e in eng.EDGES}
d_irr = d_red = 0.0
for combo in itertools.product(range(3), repeat=5):
    ik = {a + 1: float(combo[a]) for a in range(5)}
    edges, ks = build_arrays(face, ik)
    ci = lib.j15_irreducible(edges, ks)
    cr = lib.j15_reducible(edges, ks)
    gt, _ = v2.independent_15j_v2(edge, ik)
    pr = t3.redsl(edge, ik)
    d_irr = max(d_irr, abs(ci - gt))
    d_red = max(d_red, abs(cr - pr))
print(f"C 不可约 vs Python ground truth 最大偏差 = {d_irr:.3e}")
print(f"C 可约   vs Python redsl      最大偏差 = {d_red:.3e}")

# 测速：大自旋 face=10，随机合法 intertwiner
face = 10.0
ik = {n: 5.0 for n in range(1, 6)}
edges, ks = build_arrays(face, ik)
N = 2000
t0 = time.perf_counter()
for _ in range(N):
    lib.j15_reducible(edges, ks)
dt = (time.perf_counter() - t0) / N * 1e6
print(f"face=10 可约单次平均 = {dt:.2f} μs")
t0 = time.perf_counter()
for _ in range(N):
    lib.j15_irreducible(edges, ks)
dt2 = (time.perf_counter() - t0) / N * 1e6
print(f"face=10 不可约单次平均 = {dt2:.2f} μs")
