# -*- coding: utf-8 -*-
"""M6d-36 清账：所有由 |det| 派生的数，一律用中心复步重算"""
import sys, os, shutil, time
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark")
sys.path.insert(0, r"H:\lean\work\bh_entropy_benchmark\c_ext")
import numpy as np
import cx_action as cx

OUT = r"H:\lean\work\bh_entropy_benchmark\output"
N = 12
t0 = time.time()

print("=== [0] 回归：改库后原点/几何点 ===")
m0 = np.zeros(N, complex)
D0 = np.linalg.det(-2.0*cx.hess_at(m0))
H0 = cx.hess_at(m0)
print("  |D0| = %.10f   arg = %+.10f   tr H = %+.8f" % (abs(D0), np.angle(D0), np.trace(H0).real))

d = np.load(os.path.join(OUT, "saddles_complex.npz"))
ms, Ss = d["m"], d["S"]
ig = [i for i in range(len(ms)) if abs(Ss[i].real) < 1e-6 and abs(Ss[i].imag) > 1e-3][0]
mg = ms[ig].astype(complex)
Dg = np.linalg.det(-2.0*cx.hess_at(mg))
print("  |Dg| = %.10f   arg = %+.10f   rho_H = %.10f" % (abs(Dg), np.angle(Dg), np.sqrt(abs(D0)/abs(Dg))))

print("\n=== [1] 重写 c1_nextorder.npz（det/Phi 更正，c1 不动）===")
p = os.path.join(OUT, "c1_nextorder.npz")
old = dict(np.load(p))
bak = os.path.join(OUT, "c1_nextorder_oldfwd.npz")
if not os.path.exists(bak):
    shutil.copy(p, bak); print("  已备份 -> c1_nextorder_oldfwd.npz")
print("  旧: det0=%+.6f  detg=%+.6f  Phi0=%+.9f  Phig=%+.9f" %
      (old["det0"].real, old["detg"].real, float(np.real(old["Phi0"])), float(np.real(old["Phig"]))))
Phi0 = 0.5*np.angle(D0); Phig = 0.5*np.angle(Dg)
new = dict(old)
new["det0"] = D0; new["detg"] = Dg; new["Phi0"] = Phi0; new["Phig"] = Phig
new["method"] = np.array("central-complex-step h=1e-4 (M6d-36)")
np.savez(p, **new)
print("  新: det0=%+.6f%+.6fi (|%.9f|)  detg=%+.6f%+.6fi (|%.9f|)" %
      (D0.real, D0.imag, abs(D0), Dg.real, Dg.imag, abs(Dg)))
print("      Phi0=%+.9f  Phig=%+.9f  dPhi=%+.9f  (旧 0.644852080)" % (Phi0, Phig, Phig-Phi0))
print("      c10/c1g 不变: %+.9f%+.9fi / %+.9f%+.9fi" %
      (old["c10"].real, old["c10"].imag, old["c1g"].real, old["c1g"].imag))

print("\n=== [2] a_pref 重算 ===")
c10 = complex(old["c10"]); c1g = complex(old["c1g"])
aa, bb = 1/np.sqrt(abs(D0)), 1/np.sqrt(abs(Dg))
a_pref_new = (aa*c10.real + bb*c1g.real)/(aa+bb)
aa_o, bb_o = 1/np.sqrt(11.494484343), 1/np.sqrt(11.405037284)
a_pref_old = (aa_o*c10.real + bb_o*c1g.real)/(aa_o+bb_o)
print("  |a|=%0.9f  |b|=%0.9f  (旧 %.9f / %.9f)" % (aa, bb, aa_o, bb_o))
print("  a_pref 新 = %+.6f   旧 = %+.6f   差 %+.2e" % (a_pref_new, a_pref_old, a_pref_new-a_pref_old))
print("  与拟合 a_fit=1.1543 的比值: 新 %.2f  旧 %.2f  -> 结论(前因子只解释 %.2f%%)不变"
      % (1.1543/a_pref_new, 1.1543/a_pref_old, 100*a_pref_new/1.1543))

print("\n=== [3] 鞍点预算表（35 个临界点）===")
pts = []
for f, key in (("saddles_real.npz", "m"), ("saddles_complex.npz", "m")):
    q = os.path.join(OUT, f)
    if os.path.exists(q):
        pts += [mm.astype(complex) for mm in np.load(q)[key]]
rows = []
for mm in pts:
    if np.abs(cx.grad_W(mm)).max() > 1e-7:
        continue
    S = cx.S(mm); H = 2.0*cx.hess_at(mm)
    rows.append((mm, S, np.linalg.det(-H), np.abs(np.linalg.eigvals(H)).min()))
print("  通过 grad<1e-7 的点: %d / %d" % (len(rows), len(pts)))
i0 = min(range(len(rows)), key=lambda i: abs(rows[i][1]))
S0, det0 = rows[i0][1], rows[i0][2]
uniq = []
for r in rows:
    same = False
    for u in uniq:
        dlev = abs(r[1].real - u[1].real)
        dph = (r[1].imag - u[1].imag)/(2*np.pi); dph = abs(dph - round(dph))
        if dlev < 1e-4 and dph < 1e-4 and abs(abs(r[2])/abs(u[2]) - 1) < 2e-2:
            same = True; break
    if not same:
        uniq.append(r)
uniq.sort(key=lambda r: -r[1].real)
print("  去重后 %d 类" % len(uniq))
oldb = np.load(os.path.join(OUT, "saddle_budget.npz"))["rows"]
oldmap = {(round(r[0], 4), round(r[1], 4)): r for r in oldb}
hdr = "  %8s %9s %11s %9s %9s %9s %9s" % ("ReS", "ImS", "|det|", "pref新", "pref旧", "d10新", "d20新")
print(hdr)
out = []
for (mm, S, det, mn) in uniq:
    pref = np.sqrt(abs(det0/det)); lvl = S.real - S0.real
    d10 = pref*np.exp(10*lvl); d20 = pref*np.exp(20*lvl)
    key_ = (round(S.real, 4), round(S.imag, 4))
    po = oldmap.get(key_, None)
    po_s = ("%9.4f" % po[3]) if po is not None else "     ---"
    print("  %+8.4f %+9.4f %11.3e %9.4f %s %9.2e %9.2e"
          % (S.real, S.imag, abs(det), pref, po_s, d10, d20))
    out.append((S.real, S.imag, abs(det), pref, d10, d20))
np.savez(os.path.join(OUT, "saddle_budget_cs.npz"), rows=np.array(out),
         note=np.array("central-complex-step Hessian, M6d-36"))
print("  已存 output/saddle_budget_cs.npz（旧 saddle_budget.npz 保留，含 0.3-0.5% 系统误差）")

print("\n=== [4] 相关派生量 ===")
wS = float(np.real(old["ImS"])); dPhi = Phig - Phi0
print("  delta_th = dPhi/2 = %+.9f   (旧 -0.3227745 口径: 0.5*(Phig-Phi0) 旧值 %+.9f)" % (dPhi/2, 0.5*0.644852080))
print("  z1_th = (pi/2 + dPhi/2)/w = %.6f   (旧 3.080028；实测 3.10)" % ((np.pi/2 + dPhi/2)/wS))
print("  Q3 预言 arg(c1/c0) = 0.5*(arg d0 - arg dg) = %+.6f   (旧 %+.6f, 差 %+.4f rad = %.2f deg)"
      % (0.5*(np.angle(D0)-np.angle(Dg)), 0.5*(-0.647217547-0.642486613),
         0.5*(np.angle(D0)-np.angle(Dg)) - 0.5*(-0.647217547-0.642486613),
         (0.5*(np.angle(D0)-np.angle(Dg)) - 0.5*(-0.647217547-0.642486613))*180/np.pi))
print("  M6d-4_close 硬编码 det_0 = 2.798160e-3 ；正确值 |det H0| = %.9f （差 %+.3f%%）"
      % (abs(D0)/4096, (2.798160e-3/(abs(D0)/4096)-1)*100))
print("\n  用时 %.1f s" % (time.time()-t0))