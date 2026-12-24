# -*- coding: utf-8 -*-
"""M6d-34 判 rho：Hessian 预言的振幅比与数据是否相容"""
import json
import numpy as np
from scipy.optimize import least_squares

d = [json.loads(s) for s in open(r"output\pentagon_Y_1_40.jsonl")]
d.sort(key=lambda r: r["j"])
J = np.array([r["j"] for r in d], float)
LA = np.log(np.array([r["absA"] for r in d]))
a = np.arccos(0.25); OM = (10*a - 6*np.pi) % (2*np.pi); IMS = 2*OM
det0 = 9.169892902327442-6.930817734637443j
detg = 9.130967351389014+6.83376255721129j
RHO_H = np.sqrt(abs(det0)/abs(detg))     # ag/a0 = 1.003913725

def shape(Phi, rho):
    return 0.5*np.log(np.maximum((1+rho)**2 - 4*rho*np.sin(Phi/2)**2, 1e-300))

def m(p, jj, rho):
    """p = [ph, c1,c2,c3, u0..u3]  (8)"""
    Phi = IMS*jj + p[0] + p[1]/jj + p[2]/jj**2 + p[3]/jj**3
    E = p[4] + p[5]/jj + p[6]/jj**2 + p[7]/jj**3
    return -6*np.log(jj) + E + shape(Phi, rho)

def fit(rho, msk):
    jj, tg = J[msk], LA[msk]
    best = None
    for ph0 in np.arange(0, 2*np.pi, np.pi/8):
        off = shape(IMS*jj + ph0, rho)
        X = np.vstack([1/jj**k for k in range(4)]).T
        u, *_ = np.linalg.lstsq(X, tg + 6*np.log(jj) - off, rcond=None)
        p0 = np.array([ph0, 0., 0., 0.] + list(u))
        try:
            r = least_squares(lambda p: m(p, jj, rho) - tg, p0, method="lm",
                              xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        except Exception:
            continue
        if best is None or r.cost < best.cost:
            best = r
    rms = float(np.sqrt(np.mean((m(best.x, jj, rho) - tg)**2)))
    return rms, best.x

msk = J >= 8
print("=== rho 钉死的代价（j>=8，n=33，8 个自由参数，S=ImS 与 p=6 固定）===")
print("  %-28s %14s %14s" % ("rho", "rms(log)", "幅度残差"))
rows = [("自由拟合结果 1.00000001", 1.00000001),
        ("恰好 1（等权）", 1.0),
        ("Hessian 预言 1.003913725", RHO_H),
        ("Hessian 反向 0.996101532", 1/RHO_H),
        ("弱化 1.001", 1.001),
        ("弱化 1.0002", 1.0002),
        ("弱化 1.00005", 1.00005)]
base = None
for tag, rho in rows:
    rms, x = fit(rho, msk)
    if base is None: base = rms
    print("  %-28s %14.3e %13.5f%%   x%8.1f" % (tag, rms, 100*(np.exp(rms)-1), rms/base))
print("\n  基线 = 自由 rho 的 rms = %.3e" % base)
print("  -> Hessian 预言 1.003914 让 rms 放大 %.0f 倍，即被排除" % (fit(RHO_H, msk)[0]/base))
r1, _ = fit(1.0, msk); r2, _ = fit(1.00005, msk)
print("  -> 1.00005 就让 rms 放大 %.0f 倍，故 rho 的实测精度约 1e-5 量级" % (r2/base))