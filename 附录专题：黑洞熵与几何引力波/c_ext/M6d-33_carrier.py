# -*- coding: utf-8 -*-
"""M6d-33 载体定形：|A| 上的双鞍点干涉
   |A| j^p = E(j) |1 + rho e^{i Phi}|,  Phi = S j + phi + c1/j + c2/j^2 + c3/j^3,
   E(j) = exp(u0 + u1/j + u2/j^2 + u3/j^3)
   S=ImS=2w, w=(10 arccos(1/4) - 6 pi) mod 2pi 固定时只有 9 个自由参数。
   分节：jminscan | power | excl | fig | all
"""
import sys, json
import numpy as np
from scipy.optimize import least_squares

d = [json.loads(s) for s in open(r"output\pentagon_Y_1_40.jsonl")]
d.sort(key=lambda r: r["j"])
J = np.array([r["j"] for r in d], float)
A = np.array([r["absA"] for r in d])
LA = np.log(A)
a = np.arccos(0.25)
OM = (10*a - 6*np.pi) % (2*np.pi)
IMS = 2*OM

def shape(Phi, rho):
    return 0.5*np.log(np.maximum((1+rho)**2 - 4*rho*np.sin(Phi/2)**2, 1e-300))

def mfix(p, jj, S, pw):
    """p = [ph, rho, c1,c2,c3, u0..u3]  (9)"""
    Phi = S*jj + p[0] + p[2]/jj + p[3]/jj**2 + p[4]/jj**3
    E = p[5] + p[6]/jj + p[7]/jj**2 + p[8]/jj**3
    return -pw*np.log(jj) + E + shape(Phi, p[1])

def mfree(p, jj):
    """p = [S, ph, rho, c1,c2,c3, u0..u3, pw]  (11)"""
    return mfix(np.r_[p[1], p[2], p[3:11]], jj, p[0], p[10])

def mfixpw(p, jj, S):
    """p = [ph, rho, c1,c2,c3, u0..u3, pw]  (10)"""
    return mfix(np.r_[p[0], p[1], p[2:10]], jj, S, p[9])

def ls(f, p0, jj, tg):
    return least_squares(lambda p: f(p, jj) - tg, p0, method="lm",
                         xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)

def seed9(S, jj, tg, ph0, rho0, pw):
    off = shape(S*jj + ph0, rho0)
    X = np.vstack([1/jj**k for k in range(4)]).T
    u, *_ = np.linalg.lstsq(X, tg + pw*np.log(jj) - off, rcond=None)
    return np.array([ph0, rho0, 0.0, 0.0, 0.0] + list(u))

def fit_fix(S, msk, pw=6.0, extra_rms=True):
    jj, tg = J[msk], LA[msk]
    best = None
    for ph0 in np.arange(0, 2*np.pi, np.pi/6):
        for rho0 in (1.0, 0.97):
            try:
                r = ls(lambda p, jj=jj: mfix(p, jj, S, pw), seed9(S, jj, tg, ph0, rho0, pw), jj, tg)
            except Exception:
                continue
            if best is None or r.cost < best.cost:
                best = r
    rms = float(np.sqrt(np.mean((mfix(best.x, jj, S, pw) - tg)**2)))
    return best, rms

def fit_free(msk, pw_free=False):
    jj, tg = J[msk], LA[msk]
    best = None
    for S0 in (IMS, 2*np.pi/5):
        for ph0 in np.arange(0, 2*np.pi, np.pi/4):
            for pw0 in ((5.5, 6.0, 6.5) if pw_free else (6.0,)):
                s9 = seed9(S0, jj, tg, ph0, 1.0, pw0)
                p0 = np.r_[S0, s9, pw0] if pw_free else np.r_[S0, s9]
                f = (lambda p, jj=jj: mfree(p, jj)) if pw_free else (lambda p, jj=jj: mfix(p[1:], jj, p[0], 6.0))
                try:
                    r = ls(f, p0, jj, tg)
                except Exception:
                    continue
                if best is None or r.cost < best.cost:
                    best = r
    x = best.x
    if pw_free:
        rms = float(np.sqrt(np.mean((mfree(x, jj) - tg)**2)))
        return dict(S=x[0], ph=x[1], rho=x[2], c=x[3:6], u=x[6:10], pw=x[10], rms=rms)
    rms = float(np.sqrt(np.mean((mfix(x[1:], jj, x[0], 6.0) - tg)**2)))
    return dict(S=x[0], ph=x[1], rho=x[2], c=x[3:6], u=x[6:10], pw=6.0, rms=rms)

def do_minscan():
    print("== A) jmin 扫描（S、ph、rho、c、u 全自由，p 固定 6）==")
    print("  jmin   n      S              (S-ImS)/ImS    rms(log)     2pi/S")
    rows = []
    for jm in (1, 2, 3, 5, 8, 10, 12, 16, 20, 24):
        r = fit_free(J >= jm)
        rows.append((jm, r))
        print("  %4d %3d  %.12f  %+.3e  %.3e  %.7f"
              % (jm, int((J >= jm).sum()), r["S"], (r["S"]-IMS)/IMS, r["rms"], 2*np.pi/r["S"]))
    return rows

def do_power():
    print("\n== B) 幂次 p 自由（S 亦自由）==")
    out = {}
    for jm, tag in ((8, "j>=8"), (3, "j>=3")):
        r = fit_free(J >= jm, pw_free=True)
        out[tag] = r
        print("  %s: p=%.9f  S=%.12f  rho=%.8f  rms=%.3e  E(inf)=%.6e"
              % (tag, r["pw"], r["S"], abs(r["rho"]), r["rms"], np.exp(r["u"][0])))
    return out

def do_excl():
    print("\n== C) 候选 S 的排除（j>=8, n=33, p=6, 9 自由参数）==")
    CAND = [("ImS=2w", IMS), ("2pi/5.0920", 2*np.pi/5.0920), ("2pi/D1", 2*np.pi/5.091043),
            ("2pi/5.05", 2*np.pi/5.05), ("2pi/5.2", 2*np.pi/5.2), ("2pi/5", 2*np.pi/5.0),
            ("2a", 2*a)]
    msk = J >= 8
    tab = []
    for nm, S in CAND:
        b, rms = fit_fix(S, msk)
        tab.append((nm, float(S), rms))
        print("  %-11s S=%.9f  rms=%.3e  幅度残差 %8.4f%%  = %.1e x best"
              % (nm, S, rms, 100*(np.exp(rms)-1), rms))
    rmin = min(t[2] for t in tab)
    print("  -> rms 与最优之比：%s" % ("  ".join("%s:%.0e" % (t[0], t[2]/rmin) for t in tab)))
    return tab

def do_fig(tab):
    b, rms = fit_fix(IMS, J >= 8)
    p = b.x
    print("\n== D) 最佳模型（S=ImS, p=6, j>=8）==")
    print("  rho=%.8f  phi=%+.8f  c1=%+.6e c2=%+.6e c3=%+.6e" % (abs(p[1]), p[0], *p[2:5]))
    print("  u0=%.9f u1=%.9f u2=%.9f u3=%.9f" % tuple(p[5:9]))
    print("  E(inf)=%.6e  2E(inf)=%.6e  rms=%.3e" % (np.exp(p[5]), 2*np.exp(p[5]), rms))
    print("  2pi/S=%.9f   2pi/ImS=%.9f   pi/w=%.9f" % (2*np.pi/IMS, 2*np.pi/IMS, np.pi/OM))
    msk3 = J >= 3
    b3, rms3 = fit_fix(IMS, msk3)
    p3 = b3.x
    print("  [j>=3] rms=%.3e  rho=%.8f  E(inf)=%.6e" % (rms3, abs(p3[1]), np.exp(p3[5])))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    matplotlib.rcParams["axes.unicode_minus"] = False
    jj = np.linspace(1, 40, 4000)
    fig = plt.figure(figsize=(9.8, 10.0))
    gs = fig.add_gridspec(3, 1, height_ratios=[1.25, 1.0, 1.0], hspace=0.46)
    ax0, ax1, ax2 = fig.add_subplot(gs[0]), fig.add_subplot(gs[1]), fig.add_subplot(gs[2])
    ax0.semilogy(J, np.exp(LA + 6*np.log(J)), "o", ms=5.5, color="#1a4f8a",
                 label=r"$|A|\,j^6$   (40 pts, gauge invariant, max rel. dev. $7\times10^{-16}$)")
    ax0.semilogy(jj, np.exp(mfix(p, jj, IMS, 6.0) + 6*np.log(jj)), "-", lw=1.6, color="#c0392b",
                 label=r"$2E(j)\,|\cos(\omega j+\psi)|$,  $\omega=0.614790$  (0 free geom. param.)")
    ax0.semilogy(jj, 2*np.exp(p[5] + p[6]/jj + p[7]/jj**2 + p[8]/jj**3), "--", lw=1.0,
                 color="#7f8c8d", label=r"envelope $2E(j)\to 9.352\times10^{-4}$")
    ax0.axvline(5.110025, color="#e67e22", lw=0.9, ls="-.")
    ax0.text(5.2, 6e-5, r"$\pi/\omega=5.110025$", color="#e67e22", fontsize=8.4, rotation=90)
    ax0.set_ylabel(r"$|A|\,j^6$")
    ax0.legend(fontsize=8.4, loc="lower right")
    ax0.set_title(r"M6d-33   magnitude carrier:  two equal-weight saddles,  $|1+\rho e^{i\Phi}|$ with $\rho=1.000000$",
                  fontsize=10.2)
    for nm, S, col, ls_ in (("ImS", IMS, "#c0392b", "-"), (r"$2\pi/5.0920$", 2*np.pi/5.0920, "#27ae60", "-"),
                            (r"$2\pi/5$", 2*np.pi/5.0, "#7f8c8d", "-")):
        bb, rr = fit_fix(S, J >= 8)
        ax1.semilogy(J, np.abs(np.exp(mfix(bb.x, J, S, 6.0) - LA)), "o"+ls_, ms=3.4, lw=0.9, color=col,
                     label="%s :  rms$=%.1e$" % (nm, rr))
    ax1.set_ylim(1e-9, 3e-1)
    ax1.set_ylabel(r"$|\,\mathrm{model}/A-1\,|$")
    ax1.set_xlabel("j")
    ax1.legend(fontsize=8.4, ncol=3)
    ax1.set_title(r"residuals with $S$ pinned: only $\mathrm{Im}S$ stays flat  ($j\geq8$)", fontsize=9.6)
    names = [t[0] for t in tab]; vals = [t[2] for t in tab]
    od = np.argsort(vals)
    ax2.barh([names[i] for i in od], [vals[i] for i in od],
             color=["#c0392b" if names[i].startswith("ImS") else "#95a5a6" for i in od])
    ax2.set_xscale("log")
    ax2.set_xlabel(r"rms$(\log|A|)$ with $S$ pinned  ($j\geq8$, 33 pts)")
    ax2.set_title("exclusion:  next candidate is $2\\times10^{4}$ worse", fontsize=9.6)
    for i, idx in enumerate(od):
        ax2.text(vals[idx]*1.5, i, "%.1e" % vals[idx], va="center", fontsize=8.2)
    ax2.set_xlim(5e-8, 3.0)
    plt.savefig(r"output\M6d-33_carrier.png", dpi=150, bbox_inches="tight")
    json.dump(dict(S=float(IMS), ImS=float(IMS), omega=float(OM), a=float(a),
                   ph=float(p[0]), rho=float(abs(p[1])), c=list(map(float, p[2:5])),
                   u=list(map(float, p[5:9])), pw=6.0, rms=float(rms),
                   rms_j3=float(rms3), excl=[(n, S, r) for n, S, r in tab]),
              open(r"output\M6d-33_carrier.json", "w"), indent=1)
    print("\n  图 -> output/M6d-33_carrier.png ；数 -> output/M6d-33_carrier.json")

sec = sys.argv[1] if len(sys.argv) > 1 else "all"
print("a=%.15f  w=%.15f  ImS=%.15f  2pi/ImS=%.9f" % (a, OM, IMS, 2*np.pi/IMS))
tab = None
if sec in ("jminscan", "all"):
    do_minscan()
if sec in ("power", "all"):
    do_power()
if sec in ("excl", "all"):
    tab = do_excl()
if sec in ("fig", "all"):
    if tab is None:
        tab = do_excl()
    do_fig(tab)