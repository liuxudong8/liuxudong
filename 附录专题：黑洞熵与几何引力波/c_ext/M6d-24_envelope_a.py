# -*- coding: utf-8 -*-
"""M6d-24  把包络系数 a 定到 1e-4：嵌套模型 × 窗口 的系统扫描
================================================================================
数据：output\dense_lambda_run.npz，20 点 j=1..20，|A| 精确（无噪声）。
规范化：Y(j) = A(j) j^6 有界，Y_inf = (2pi)^6(|a|+|b|)，包络  P_j = P_inf (1 - a/j + ...)

模型（全部以相对残差 (model-data)/|data| 拟合）：
  M0  C(1-a/j)                                     2 参
  M1  C(1-a/j)|1+rho e^{i(2w j+phi)}|              5 参（w 自由）
  M2  C(1-a/j-b/j^2)|1+rho e^{i(2w j+phi)}|        6 参
  M3  C(1-a/j)|1+rho(1-r/j)e^{i(2w j+phi)}|        6 参
判据：a 对「模型阶数」和「窗口 j>=jmin」的散布就是真实误差（数据无噪声，误差全来自模型）。
"""
import numpy as np, os
from scipy.optimize import least_squares
ROOT = r"H:\lean\work\bh_entropy_benchmark"
d  = np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js = np.asarray(d["js"],float)
A  = np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
Y  = np.abs(A)*js**6                       # = |A| j^6
d16= np.load(os.path.join(ROOT,"output","c1_nextorder.npz"))
w0 = float(np.real(d16["ImS"]))/2.0         # 0.6147901
print(f"[0] w0 = ImS/2 = {w0:.10f}   2pi/(2w0) = {np.pi/w0:.6f}")

def env(j, p, model):
    C, a, w, rho, phi = p[0], p[1], p[2], p[3], p[4]
    base = 1.0 + rho*np.cos(2*w*j+phi)       # |1+rho e^{i t}|^2
    amp  = np.sqrt(np.maximum(base, 0.0))    # |1+rho e^{i t}|
    fac  = 1.0 - a/j
    if model == 'M2': fac = 1.0 - a/j - p[5]/j**2
    if model == 'M3': amp = np.sqrt(np.maximum(1.0 + 2*rho*(1-p[5]/j)*np.cos(2*w*j+phi) + (rho*(1-p[5]/j))**2, 0.0))
    return C*fac*amp

def fit(model, jmin):
    sel = js >= jmin; jj = js[sel]; yy = Y[sel]
    def res(p):
        return (env(jj,p,model) - yy)/yy
    best = None
    nprm = 6 if model in ('M2','M3') else 5
    rng = np.random.default_rng(7)
    starts = []
    for _ in range(60):
        C  = 8.8e-4*(1+0.03*rng.standard_normal())
        a  = 1.15+0.2*rng.standard_normal()
        w  = w0*(1+2e-5*rng.standard_normal())
        rho= 0.9+0.1*rng.random()
        phi= rng.uniform(-np.pi,np.pi)
        p0 = [C,a,w,rho,phi]
        if nprm == 6: p0.append(0.3*rng.standard_normal())
        starts.append(p0)
    for p0 in starts:
        try:
            s = least_squares(res, p0, method='lm', max_nfev=20000)
        except Exception:
            continue
        if best is None or np.sum(s.fun**2) < np.sum(best.fun**2): best = s
    return best, np.sqrt(np.mean(best.fun**2)), jj, yy

print("\n[1] 嵌套模型 × 窗口：a 的取值")
rows=[]
hdr = f"{'model':6s} {'jmin':>4s} {'a':>12s} {'b/j^2':>10s} {'r/j':>9s} {'w':>12s} {'rho':>8s} {'phi':>9s} {'rel_rms':>10s}"
print("    "+hdr)
for model in ('M0','M1','M2','M3'):
    for jmin in (4,5,6,7,8,10,12):
        s, rms, jj, yy = fit(model, jmin)
        p = s.x
        b2 = p[5] if model=='M2' else (p[5] if model=='M3' else np.nan)
        rj = p[5] if model=='M3' else np.nan
        print(f"    {model:6s} {jmin:4d} {p[1]:12.6f} {b2:10.4f} {rj:9.4f} {p[2]:12.8f} {p[3]:8.4f} {p[4]:+9.4f} {rms:10.2e}")
        rows.append((model,jmin,p[1],rms,p[2],p[3]))
R = np.array([(r[2]) for r in rows])
print(f"\n[2] 全部 {len(R)} 个拟合：a 均值 {R.mean():.6f}  中位 {np.median(R):.6f}  散布(std) {R.std():.6f}  极差 {R.max()-R.min():.6f}")
for tag, sel in (("M1 only", [r[2] for r in rows if r[0]=='M1']),
                 ("M2 only", [r[2] for r in rows if r[0]=='M2']),
                 ("jmin>=6", [r[2] for r in rows if r[1]>=6])):
    s=np.array(sel); print(f"    {tag:8s} n={len(s):2d}  均值 {s.mean():.6f}  std {s.std():.6f}  极差 {s.max()-s.min():.6f}")
print(f"\n[3] 比对： 2/sqrt3 = {2/np.sqrt(3):.7f}   |   25/32 = {25/32:.7f}   |   25/32+0.37345 = {25/32+0.37345:.7f}")
np.savez(os.path.join(ROOT,"output","envelope_a.npz"), rows=np.array(rows))