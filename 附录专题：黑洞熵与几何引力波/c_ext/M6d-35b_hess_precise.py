# -*- coding: utf-8 -*-
"""M6d-35b 高精度 Hessian：中心复步长（O(h^2)，无相消放大），判 |det| 是否严格相等"""
import sys, os
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark")
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark\c_ext")
import numpy as np
import cx_action as cx

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
z = np.load(os.path.join(OUT, "saddles_complex.npz"))
ms, Ss = z["m"], z["S"]
ig = [i for i in range(len(ms)) if abs(Ss[i].real) < 1e-6 and abs(Ss[i].imag) > 1e-3][0]
mg = ms[ig].copy(); m0 = np.zeros(12)
N = 12

def grad_at(m, delta, h):
    """中心复步长：W 对 delta 的解析梯度（机器精度级）"""
    out = np.zeros(N, complex)
    for i in range(N):
        e = np.zeros(N, complex); e[i] = 1j * h
        out[i] = (cx.W_at(m, delta + e) - cx.W_at(m, delta - e)) / (2j * h)
    return out

def hess_at2(m, h=1e-4, hin=1e-4):
    zero = np.zeros(N, complex)
    H = np.zeros((N, N), complex)
    for j in range(N):
        e = np.zeros(N, complex); e[j] = 1j * h
        H[:, j] = (grad_at(m, e, hin) - grad_at(m, -e, hin)) / (2j * h)
    return 0.5 * (H + H.T)

print("=== 收敛性（中心复步长）===")
for tag, m in (("0", m0), ("g", mg)):
    print("  %s:" % tag)
    for h in (1e-3, 3e-4, 1e-4, 3e-5):
        D = np.linalg.det(-2.0 * hess_at2(m, h=h))
        print("     h=%.0e  |det|=%16.10f  arg=%+.10f" % (h, abs(D), np.angle(D)))
h = 1e-4
D0 = np.linalg.det(-2.0 * hess_at2(m0, h=h))
Dg = np.linalg.det(-2.0 * hess_at2(mg, h=h))
print("\n=== 结论量（h=1e-4）===")
print("  D0 = %+.10f %+.10f i   |D0| = %.10f" % (D0.real, D0.imag, abs(D0)))
print("  Dg = %+.10f %+.10f i   |Dg| = %.10f" % (Dg.real, Dg.imag, abs(Dg)))
print("  |Dg|/|D0| - 1        = %+.3e" % (abs(Dg)/abs(D0)-1))
print("  |Dg - conj(D0)|/|D0| = %.3e" % (abs(Dg-np.conj(D0))/abs(D0)))
print("  arg D0 + arg Dg      = %+.3e   (若严格共轭应为 0)" % (np.angle(D0)+np.angle(Dg)))
print("  rho_H = sqrt(|D0|/|Dg|) = %.10f" % np.sqrt(abs(D0)/abs(Dg)))

H0 = hess_at2(m0, h=h); Hg = hess_at2(mg, h=h)
e0 = np.sort(np.abs(np.linalg.eigvals(H0)))[::-1]
eg = np.sort(np.abs(np.linalg.eigvals(Hg)))[::-1]
print("\n  |eig| 谱（降序）与相对差：")
for k in range(12):
    print("   %2d  %.10f  %.10f  %+.2e" % (k, e0[k], eg[k], (eg[k]-e0[k])/e0[k]))
print("  最大相对差 %.3e" % np.max(np.abs((eg-e0)/e0)))

print("\n=== Hg 与 conj(H0) 的关系（不排序，逐元）===")
print("  max|Hg - conj H0| / max|H0| = %.3e" % (np.abs(Hg-np.conj(H0)).max()/np.abs(H0).max()))
print("  max|Hg + conj H0| / max|H0| = %.3e" % (np.abs(Hg+np.conj(H0)).max()/np.abs(H0).max()))
print("\n=== 迹/行列式级别的恒等式 ===")
print("  tr H0 = %+.10f %+.10fi ; tr Hg = %+.10f %+.10fi" % (np.trace(H0).real, np.trace(H0).imag, np.trace(Hg).real, np.trace(Hg).imag))
np.savez(os.path.join(OUT, "M6d-35_hess.npz"), H0=H0, Hg=Hg, D0=D0, Dg=Dg, mg=mg)
print("\n已存 output/M6d-35_hess.npz")