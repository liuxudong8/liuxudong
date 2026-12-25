# -*- coding: utf-8 -*-
"""链展开核对: cc(T·chain(r)) vs cc(chain(pr) + Σ chain((r+m)/p)).
若不等 ⟹ 放大公式的链展开 (多项链) 与符号层不一致 (expand_path 多项展开错).
另: 手工核对 {0,5/6} = (1:1) − (5:1), {∞,5/6} = (1:1) − (5:1) − (0:1)."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        hecke_matrix, expand_path, expand0)

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
n = len(reps)
d3 = len(free3)

def w3v(v):
    return class_coords(v, ech3, free3)

def chain_v(r):
    return expand_path(None, r, reps, Nv)

# 1) 手工核对 {0,5/6}
v56 = expand0(F(5, 6), reps, Nv)
print("{0,5/6} 的 12 维向量:", [i for i in range(n) if v56[i] != 0],
      [v56[i] for i in range(n) if v56[i] != 0])
print("  期望: (1:1)=idx%d +1, (5:1)=idx%d −1" % (idx[(1, 1)], idx[(5, 1)]))

# 2) 放大组合 vs T·chain
pts = [F(1, 2), F(1, 3), F(0), F(1, 4), F(1, 9), F(2, 3), F(5, 6)]
for p in [2, 3]:
    T = hecke_matrix(p, reps, Nv)
    print("===== p=%d =====" % p)
    for r in pts:
        c = chain_v(r)
        Tc = [sum(T[i][k] * c[k] for k in range(n)) for i in range(n)]
        amp = chain_v(p * r)
        for m in range(p):
            amp = [amp[i] + chain_v((r + F(m)) / p)[i] for i in range(n)]
        same_vec = Tc == amp
        same_cc = w3v(Tc) == w3v(amp)
        print("  r=%-5s: 向量全等 %s, 类坐标全等 %s" % (r, same_vec, same_cc))
        if not same_cc:
            print("    cc(T·chain)=", w3v(Tc))
            print("    cc(amp)     =", w3v(amp))
