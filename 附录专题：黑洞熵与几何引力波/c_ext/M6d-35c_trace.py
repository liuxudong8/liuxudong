# -*- coding: utf-8 -*-
"""M6d-35c tr H = -8 是否为几何无关恒等式 + Hg 与 conj(H0) 的相似性"""
import sys, os
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark")
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark\c_ext")
import numpy as np
import cx_action as cx
N = 12
OUT = r"H:\lean\work\bh_entropy_benchmark\output"
d = np.load(os.path.join(OUT, "M6d-35_hess.npz"))
H0, Hg = d["H0"], d["Hg"]

print("=== [1] tr H 是否恒为 -8（几何无关）===")
def grad_at(delta, h=1e-4):
    o = np.zeros(N, complex)
    for i in range(N):
        e = np.zeros(N, complex); e[i] = 1j*h
        o[i] = (cx.W_at(M, delta+e) - cx.W_at(M, delta-e))/(2j*h)
    return o
def hess2(h=1e-4):
    H = np.zeros((N, N), complex)
    for j in range(N):
        e = np.zeros(N, complex); e[j] = 1j*h
        H[:, j] = (grad_at(e) - grad_at(-e))/(2j*h)
    return 0.5*(H+H.T)
mg = d["mg"]
tests = [("m=0", np.zeros(12)), ("m=g", mg)]
rng = np.random.default_rng(11)
for k in range(3):
    tests.append(("随机实 m #%d" % (k+1), rng.normal(size=12)*0.9))
for k in range(2):
    tests.append(("随机复 m #%d" % (k+1), rng.normal(size=12)*0.7 + 1j*rng.normal(size=12)*0.5))
for tag, Mv in tests:
    M = Mv
    H = hess2()
    print("  %-14s  tr H = %+.10f %+.2ei   |tr+8| = %.2e" % (tag, np.trace(H).real, np.trace(H).imag, abs(np.trace(H)+8)))

print("\n=== [2] Hg 与 conj(H0)：特征多项式比较（相似判据）===")
p0 = np.poly(H0); pg = np.poly(Hg)
print("  charpoly(Hg) vs conj(charpoly(H0)): max|diff| = %.3e" % np.abs(pg - np.conj(p0)).max())
print("  charpoly(Hg) vs charpoly(conj H0)  : max|diff| = %.3e" % np.abs(np.poly(np.conj(H0)) - pg).max())
print("  |p0| 的最大项 = %.3e" % np.abs(p0).max())
e0 = np.linalg.eigvals(H0); eg = np.linalg.eigvals(Hg)
print("\n  特征值（排序后）:")
o0 = np.sort_complex(np.round(e0, 8)); og = np.sort_complex(np.round(eg, 8))
for k in range(N):
    print("   %2d  %+.8f %+.8fi   |  %+.8f %+.8fi" % (k, e0[k].real, e0[k].imag, eg[k].real, eg[k].imag))

print("\n=== [3] 特征值的闭式识别（原点）===")
import math
cands = {"sqrt(2/3)": math.sqrt(2/3), "1/4+... 2/3": 2/3, "sqrt(10)/3": math.sqrt(10)/3,
         "1/2+1/sqrt(2)/2": 0.5+1/math.sqrt(8), "2/sqrt(3)-... " : 2/math.sqrt(3)-0.3386,
         "sqrt(6/5)*...": math.sqrt(6/5)}
mods = np.sort(np.abs(e0))[::-1]
for m in sorted(set([round(x, 8) for x in np.abs(e0)]))[::-1]:
    print("   |eig| = %.10f   最近闭式:" % m, end="")
    best = min(cands.items(), key=lambda kv: abs(kv[1]-m))
    print(" %s=%.10f (差 %.1e)" % (best[0], best[1], abs(best[1]-m)))
print("   多重度（按 |eig| 聚类，容差 1e-6）:")
mm = np.abs(e0); used = np.zeros(N, bool)
for k in range(N):
    if used[k]: continue
    grp = np.abs(mm - mm[k]) < 1e-6
    used |= grp
    print("     |eig|=%.10f  ×%d" % (mm[k], grp.sum()))