# -*- coding: utf-8 -*-
"""M6d-9h：用精确符号结构定零点间距。输入 output/dense_lambda_run.npz（整数 j）。

要点：相位 arg A - psi*j 在整个数据集上恰为 0 或 pi，故 A = e^{i psi j} f(j)，f 为实。
f 的符号即零点两侧，f 的大小给出 |A|。三段：
 [1] 导出 f 与符号表
 [2] 窗内 f(j)=(j-z)*P_deg 拟合零点（网格搜 z，相对权重）
 [3] 全局 log|f|=logE(j)+log|sin(pi(j-z1)/Delta)|，固定 Delta 比 RSS
"""
import numpy as np

NPZ = r"H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz"
PSI = 0.04345418075273
d = np.load(NPZ)
js, A = d["js"], d["re"] + 1j*d["im"]

res = (np.angle(A) - PSI*js + np.pi) % (2*np.pi) - np.pi
sgn = np.where(np.abs(res) < np.pi/2, 1.0, -1.0)
f = sgn*np.abs(A)

print("[1] 符号表：残差 max|res|=%.2e（应 ~0 或 pi）" % np.abs(np.abs(res)-np.where(np.abs(res)<np.pi/2,0,np.pi)).max())
for j, y, s in zip(js, f, sgn):
    print("    j=%2.0f  f=%+.4e  sign=%+1.0f" % (j, y, s))
flip = [int(js[i]) for i in range(len(js)-1) if sgn[i]*sgn[i+1] < 0]
print("    符号翻转的整数间隔：", ["(%d,%d)" % (k, k+1) for k in flip])

def fit_z(jw, fw, lo, hi, deg, wmode="rel"):
    jc = 0.5*(jw[0]+jw[-1]); u = (jw-jc)/max(1.0, (jw[-1]-jw[0])/2)
    W = {"rel": 1/np.abs(fw), "flat": np.ones_like(fw), "sqrt": 1/np.sqrt(np.abs(fw))}[wmode]
    best = None
    for z in np.arange(lo, hi, 2e-4):
        M = np.vstack([(jw-z)] + [(jw-z)*u**p for p in range(1, deg+1)]).T * W[:, None]
        t = fw*W
        c, *_ = np.linalg.lstsq(M, t, rcond=None)
        r = M@c - t
        v = float(r@r)
        if best is None or v < best[0]: best = (v, z)
    return best[1], best[0]

print("\n[2] 窗内拟合（中心值 / 18 组参数的散布）")
for name, ctr, lo, hi in [("z1", 3, 3.0001, 3.9999), ("z2", 8, 8.0001, 8.9999),
                          ("z3", 13, 13.0001, 13.9999), ("z4", 18, 18.0001, 18.9999)]:
    out = []
    for half in (2, 3):
        for deg in (1, 2, 3):
            for wm in ("rel", "flat", "sqrt"):
                idx = [k-1 for k in range(ctr-half, ctr+half+1) if 1 <= k <= 20]
                z, rss = fit_z(js[idx], f[idx], lo, hi, deg, wm)
                out.append((z, rss))
    zs = np.array([o[0] for o in out]); rr = np.array([o[1] for o in out])
    good = zs[rr < 5*np.median(rr)]
    print("    %s  z=%.4f+-%.4f (好拟合 %d/%d: %.4f+-%.4f)"
          % (name, zs.mean(), zs.std(), len(good), len(zs), good.mean(), good.std()))

print("\n[3] 全局拟合：自由 Delta 与固定候选的 RSS")
lj = np.log(js)
def rss_at(Delta, deg, zg):
    best = None
    for z1 in zg:
        s = np.abs(np.sin(np.pi*(js-z1)/Delta))
        if s.min() < 1e-7: continue
        y = np.log(np.abs(f)) - np.log(s)
        M = np.vstack([lj**k for k in range(deg+1)]).T
        c, *_ = np.linalg.lstsq(M, y, rcond=None)
        r = M@c - y
        v = float(r@r)
        if best is None or v < best[0]: best = (v, z1)
    return best

CAND = [("pi/ImW", 5.110025), ("2pi/10", 5.000000), ("pi/(2ImW)", 2.555012)]
for deg in (2, 3, 4):
    fv, fD, fz = None, None, None
    for D in np.arange(4.90, 5.30, 0.002):
        v, z1 = rss_at(D, deg, np.arange(2.90, 3.30, 0.004))
        if fv is None or v < fv: fv, fD, fz = v, D, z1
    print("    E阶数 %d  自由最优 Delta=%.3f (z1=%.3f, RSS=%.5f, omega=%.5f)" % (deg, fD, fz, fv, np.pi/fD))
    for k, D in CAND:
        v, z1 = rss_at(D, deg, np.arange(2.60, 3.60, 0.002))
        print("        %-10s D=%.6f  z1=%.3f  RSS=%.5f  倍数=%.1f" % (k, D, z1, v, v/fv))
