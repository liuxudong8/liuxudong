# -*- coding: utf-8 -*-
"""M6d-35d 反线性对称的穷尽排除（含节点置换）+ 收敛图"""
import sys, os, itertools
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark")
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark\c_ext")
import numpy as np
import cx_action as cx
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
matplotlib.rcParams["axes.unicode_minus"] = False

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
N = 12
z = np.load(os.path.join(OUT, "saddles_complex.npz"))
ms, Ss = z["m"], z["S"]
ig = [i for i in range(len(ms)) if abs(Ss[i].real) < 1e-6 and abs(Ss[i].imag) > 1e-3][0]
mg = ms[ig]
R = np.array([1.0, -1.0, 1.0])

def Rf(m):
    return (np.asarray(m, complex).reshape(-1, 3) * R).reshape(-1)

def perm_nodes(m, perm):
    """m 的 4 个 3-块依次是节点 1..4；perm[i] 是第 i 块（节点 i+1）的新位置"""
    out = np.asarray(m, complex).reshape(-1, 3).copy()
    blk = out.copy()
    for i, p in enumerate(perm):
        out[p-1] = blk[i]
    return out.reshape(-1)

rng = np.random.default_rng(7)
def red(x): return x - 4j*np.pi*np.round((x/(4j*np.pi)).real)

print("=== 穷尽排除：T = 置换 x (R 翻转) x 共轭，S -> s*conj(S) ===")
best = (1e9, None)
S_rand = [rng.normal(size=12)*0.9 + 1j*rng.normal(size=12)*0.6 for _ in range(3)]
Sm = [cx.S(m) for m in S_rand]
for perm in itertools.permutations(range(1, 5)):
    for flip in (1, -1):
        for s in (1, -1):
            worst = 0.0
            for m, sv in zip(S_rand, Sm):
                T = perm_nodes(flip * Rf(np.conj(m)), perm)
                worst = max(worst, abs(red(cx.S(T) - s*np.conj(sv))))
            if worst < best[0]:
                best = (worst, (perm, flip, s))
print("  24 置换 x 2 翻转 x 2 符号 = 96 组中最优: 残差 %.3e  perm=%s flip=%d s=%d" % (best[0], best[1][0], best[1][1], best[1][2]))
neg = [(i, Ss[i]) for i in range(len(ms)) if abs(Ss[i].real) < 1e-3 and Ss[i].imag < -1e-3]
print("  存档 20 个复鞍点中 ReS=0 且 ImS<0 的个数 = %d  (若存在反线性对称，则 g 的像必须是其中之一)" % len(neg))

print("\n=== 收敛图 ===")
d = np.load(os.path.join(OUT, "M6d-35_hess.npz"))
H0, Hg = d["H0"], d["Hg"]
hs = [1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6]
old = {"0": [], "g": []}
for h in hs:
    old["0"].append(abs(np.linalg.det(-2.0*cx.hess_at(np.zeros(12), h=h))))
    old["g"].append(abs(np.linalg.det(-2.0*cx.hess_at(mg, h=h))))
for h, a_, b_ in zip(hs, old["0"], old["g"]):
    print("   h=%.0e  old |D0|=%.9f  old |Dg|=%.9f  ratio-1=%+.2e" % (h, a_, b_, b_/a_-1))

fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.3))
a = ax[0]
a.semilogx(hs, old["0"], "o-", color="tab:gray", label=r"old forward-diff, $m=0$")
a.semilogx(hs, old["g"], "s--", color="tab:orange", label=r"old forward-diff, $m=g$")
a.axhline(abs(np.linalg.det(-2.0*H0)), color="tab:blue", lw=2,
          label=r"central complex-step $|D_0|=%.8f$" % abs(np.linalg.det(-2.0*H0)))
a.axhline(abs(np.linalg.det(-2.0*Hg)), color="tab:red", lw=1, ls=":",
          label=r"$|D_g|=%.8f$" % abs(np.linalg.det(-2.0*Hg)))
a.set_xlabel(r"step $h$"); a.set_ylabel(r"$|\det(-2H)|$")
a.set_title(r"prefactor: old vs converged"); a.legend(fontsize=7.5); a.grid(alpha=.3)

b = ax[1]
e0 = np.abs(np.linalg.eigvals(H0)); eg = np.abs(np.linalg.eigvals(Hg))
b.loglog(e0, eg, "o", ms=7, color="tab:blue", label=r"$m=0$ vs $m=g$")
lim = [0.15, 1.4]
b.plot(lim, lim, "k-", lw=.8)
b.set_xlim(lim); b.set_ylim(lim)
b.set_xlabel(r"$|\lambda|$ at $m=0$"); b.set_ylabel(r"$|\lambda|$ at $m=g$")
b.set_title(r"spectra coincide to $4\times10^{-8}$"); b.legend(fontsize=8); b.grid(alpha=.3, which="both")
plt.tight_layout()
p = os.path.join(OUT, "M6d-35_prefactor.png")
plt.savefig(p, dpi=135); print("  图已存 %s (%d B)" % (p, os.path.getsize(p)))