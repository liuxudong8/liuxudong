# -*- coding: utf-8 -*-
"""M6d-24b  用「复两模 + 全局 1/j」定包络系数 a（a 在此模型中就是 Delta 本身）
=============================================================================
结构（M6d-16/17 已定）：A(j) j^6 = e^{i psi j}[ u + v e^{i 2 omega j} ](1 - Delta/j - ...)
  • u,v 常数（j 无关）—— 所以任何 1/j 漂移只能落到 Delta 上，不可被 u,v 吸收
  • 峰值包络 P_j = |u|+|v| 乘同一因子 => a_envelope = Delta
  • psi = arg A(1) = 0.043454180753（M6d-13 定稿）；也留一组 psi 自由作约定自检
数据：20 点 j=1..20，|A| 精确、无噪声 ⇒ "误差"全部来自模型选择。
"""
import numpy as np, os
from scipy.optimize import least_squares
ROOT = r"H:\lean\work\bh_entropy_benchmark"
d   = np.load(os.path.join(ROOT,"output","dense_lambda_run.npz"))
js  = np.asarray(d["js"],float)
A   = np.asarray(d["re"],float)+1j*np.asarray(d["im"],float)
Y   = A*js**6
d16 = np.load(os.path.join(ROOT,"output","c1_nextorder.npz"))
w   = float(np.real(d16["ImS"]))/2.0
psi0= float(np.angle(A[0]))
P0  = abs(complex(d16["det0"]))**-0.5; Q0 = abs(complex(d16["detg"]))**-0.5
print(f"[0] w={w:.10f}  psi=argA(1)={psi0:.12f}   |u|~{P0:.6f}  |v|~{Q0:.6f}  ratio={Q0/P0:.6f}")

def model(j, p, order, psifree):
    i = 0; psi = p[0] if psifree else psi0
    if psifree: i = 1
    ur,ui,vr,vi = p[i:i+4]; Delta = p[i+4]
    D2 = p[i+5] if order>=2 else 0.0
    u = ur+1j*ui; v = vr+1j*vi
    return np.exp(1j*psi*j)*(u + v*np.exp(1j*2*w*j))*(1.0 - Delta/j - D2/j**2)

def fit(order, jmin, psifree):
    sel = js>=jmin; jj=js[sel]; zz=Y[sel]*np.exp(-1j*psi0*jj)   # 先按 psi0 剥掉，模型内不再带 psi
    if psifree: zz = Y[sel]
    W = 1.0/np.abs(zz)
    def res(p):
        m = model(jj,p,order,psifree)
        if not psifree: m = m*np.exp(-1j*psi0*jj)
        r = (m-zz)*W
        return np.concatenate([r.real, r.imag])
    best=None; rng=np.random.default_rng(3)
    for _ in range(80):
        p0=[psi0*(1+0.02*rng.standard_normal())] if psifree else []
        p0 += [P0*(1+0.05*rng.standard_normal()), P0*0.3*rng.standard_normal(),
               Q0*(1+0.05*rng.standard_normal()), Q0*0.3*rng.standard_normal(),
               0.4+0.6*rng.random()]
        if order>=2: p0.append(0.5*rng.standard_normal())
        try: s=least_squares(res,p0,method='lm',max_nfev=40000)
        except Exception: continue
        if best is None or np.sum(s.fun**2)<np.sum(best.fun**2): best=s
    return best, np.sqrt(np.mean(best.fun**2))

print("\n[1] Delta 对『阶数 × 窗口』：")
print(f"    {'order':>5} {'psi':>7} {'jmin':>4} {'Delta':>11} {'D2':>9} {'|u|':>9} {'|v|':>9} {'|v|/|u|':>8} {'rms':>9}")
rows=[]
for order in (1,2):
    for psifree in (False,):
        for jmin in (4,5,6,7,8,10,12):
            s,rms = fit(order,jmin,psifree); p=s.x
            ur,ui,vr,vi = p[:4]; Dl=p[4]
            u=abs(ur+1j*ui); v=abs(vr+1j*vi)
            D2 = p[5] if order>=2 else np.nan
            print(f"    {order:5d} {psi0:7.4f} {jmin:4d} {Dl:11.5f} {D2:9.4f} {u:9.5f} {v:9.5f} {v/u:8.5f} {rms:9.2e}")
            rows.append((order,jmin,Dl,rms,D2,u,v))
D=np.array([r[2] for r in rows])
print(f"\n[2] Delta: 均值 {D.mean():.6f}  std {D.std():.6f}  极差 {D.max()-D.min():.6f}")
for o in (1,2):
    s=np.array([r[2] for r in rows if r[0]==o]); print(f"    order={o}: n={len(s)} 均值 {s.mean():.6f} std {s.std():.6f} 极差 {s.max()-s.min():.6f}")

print("\n[3] psi 自由自检：")
s,rms = fit(1,6,True); p=s.x
print(f"    psi 拟合 = {p[0]:.8f}   (M6d-13 值 {psi0:.8f}, 差 {p[0]-psi0:+.2e})   Delta={p[5]:.5f}  rms={rms:.2e}")
print(f"\n[4] 比对 2/sqrt3={2/np.sqrt(3):.7f} ; 25/32={25/32:.7f} ; 25/32+0.37345={25/32+0.37345:.7f}")
np.savez(os.path.join(ROOT,"output","envelope_a2.npz"), rows=np.array(rows))