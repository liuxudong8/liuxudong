# -*- coding: utf-8 -*-
"""M6d-35 (0,g) 的 Hessian 复核 + 反线性映射（含正确的 R-翻转）"""
import sys, os, itertools
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark")
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark\c_ext")
import numpy as np
import cx_action as cx

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
z = np.load(os.path.join(OUT, "saddles_complex.npz"))
ms, Ss = z["m"], z["S"]
ig = [i for i in range(len(ms)) if abs(Ss[i].real) < 1e-6 and abs(Ss[i].imag) > 1e-3][0]
mg = ms[ig].copy(); m0 = np.zeros(12)
print("g = #%d, S = %+.12f%+.12fi, |grad| = %.2e, max|Im m| = %.1e"
      % (ig, Ss[ig].real, Ss[ig].imag, np.abs(cx.grad_W(mg)).max(), np.abs(mg.imag).max()))

print("\n=== [A] det(-2H) 的步长收敛（hess_at，法坐标；与存档对比）===")
arch = {"0": 9.169892902327442-6.930817734637443j, "g": 9.130967351389014+6.8337625572113j}
for tag, m in (("0", m0), ("g", mg)):
    print("  %s  存档 |det|=%.9f arg=%+.9f" % (tag, abs(arch[tag]), np.angle(arch[tag])))
    for h in (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6):
        D = np.linalg.det(-2.0 * cx.hess_at(m, h=h))
        print("     h=%.0e  |det|=%14.9f  arg=%+.9f   与存档模差 %+.3e"
              % (h, abs(D), np.angle(D), abs(D)/abs(arch[tag])-1))
    D = np.linalg.det(-2.0 * cx.hess_W(m, h=1e-6))
    print("     hess_W(h=1e-6)  |det|=%14.9f  arg=%+.9f  （m 坐标口径）" % (abs(D), np.angle(D)))

print("\n=== [B] 临界点上 |H_ab| = 1 ？(Re S = 0 的结构原因) ===")
for tag, m in (("0", m0), ("g", mg)):
    H, _ = cx.link_amplitudes(m)
    v = np.array([abs(H[p]) for p in cx.PAIRS])
    print("  %s: |H_ab| in [%.12f, %.12f]   (若恒 1，则 Re S = 0 是精确的)" % (tag, v.min(), v.max()))
    print("     S = %+.12f%+.12fi" % (cx.S(m).real, cx.S(m).imag))

print("\n=== [C] 正确的反线性映射：conj G(m) = G(-R conj m), R=diag(1,-1,1) ===")
R = np.array([1.0, -1.0, 1.0])
def Rf(m):
    m = np.asarray(m, complex).reshape(-1, 3) * R
    return m.reshape(-1)
rng = np.random.default_rng(3)
d1 = d2 = 0.0
for _ in range(5):
    m = rng.normal(size=12)*1.1 + 1j*rng.normal(size=12)*0.8
    G, Ga, Gb = cx.groups(m), cx.groups(-Rf(np.conj(m))), cx.groups(Rf(np.conj(m)))
    for a in cx.NODES:
        d1 = max(d1, np.abs(np.conj(G[a]) - Ga[a]).max())
        d2 = max(d2, np.abs(np.conj(G[a]) - Gb[a]).max())
print("  max||conj G(m) - G(-R conj m)|| = %.3e   <- 应当为 0（代数恒等）" % d1)
print("  max||conj G(m) - G( R conj m)|| = %.3e   <- 对照" % d2)

print("\n=== [D] 作用量是否在这条反线性变换下不变（mod 4pi i）===")
def red(x): return x - 4j*np.pi*np.round((x/(4j*np.pi)).real)
for name, T, Rl in (("m -> -R conj m", lambda m: -Rf(np.conj(m)), lambda s: np.conj(s)),
                    ("m ->  R conj m", lambda m: Rf(np.conj(m)), lambda s: np.conj(s)),
                    ("m -> -m", lambda m: -m, lambda s: -s)):
    worst = 0.0
    for _ in range(5):
        m = rng.normal(size=12)*1.1 + 1j*rng.normal(size=12)*0.8
        try: d = abs(red(cx.S(T(m)) - Rl(cx.S(m))))
        except Exception: d = np.inf
        worst = max(worst, d)
    print("  %-16s max|resid| = %9.2e" % (name, worst))

print("\n=== [E] T(g) 是不是临界点？===")
Tg = -Rf(np.conj(mg))
print("  T g 与 g 的差: max|Tg - g| = %.6f,  max|Tg + g| = %.6f,  max|Tg|=%.6f"
      % (np.abs(Tg-mg).max(), np.abs(Tg+mg).max(), np.abs(Tg).max()))
print("  |grad W(Tg)| = %.3e ；S(Tg) = %+.9f%+.9fi ；S(g) 的共轭 = %+.9f%+.9fi"
      % (np.abs(cx.grad_W(Tg)).max(), cx.S(Tg).real, cx.S(Tg).imag, cx.S(mg).conjugate().real, cx.S(mg).conjugate().imag))

print("\n=== [F] 用收敛后的 Hessian 重算 rho_H ===")
D0 = np.linalg.det(-2.0*cx.hess_at(m0, h=1e-5)); Dg = np.linalg.det(-2.0*cx.hess_at(mg, h=1e-5))
print("  |D0|=%.9f  |Dg|=%.9f  rho_H=sqrt(|D0|/|Dg|)=%.9f  (存档口径 1.003913725)"
      % (abs(D0), abs(Dg), np.sqrt(abs(D0)/abs(Dg))))
print("  D0=%+.9f%+.9fi   Dg=%+.9f%+.9fi   共轭性: max|Dg-conj D0|/|D0| = %.2e"
      % (D0.real, D0.imag, Dg.real, Dg.imag, abs(Dg-np.conj(D0))/abs(D0)))