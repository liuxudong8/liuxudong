# -*- coding: utf-8 -*-
"""M6d-30 终版分析（j=1..26 全点）"""
import json, numpy as np
rec = sorted([json.loads(l) for l in open(r"output\pentagon_Y_1_26.jsonl", encoding="utf-8")],
             key=lambda r: r["j"])
js = np.array([r["j"] for r in rec], float)
A = np.array([r["re"]+1j*r["im"] for r in rec]); Y = np.abs(A)*js**6

pk = [(js[i], Y[i]) for i in range(1, len(js)-1) if Y[i] > Y[i-1] and Y[i] > Y[i+1]]
vl = [(js[i], Y[i]) for i in range(1, len(js)-1) if Y[i] < Y[i-1] and Y[i] < Y[i+1]]
print("峰:", " ".join("j=%g:%.4f" % (a, b*1e4) for a, b in pk))
print("谷:", " ".join("j=%g:%.4f" % (a, b*1e4) for a, b in vl))

pk2 = [p for p in pk if p[0] >= 6]
pj = np.array([p[0] for p in pk2]); ph = np.array([p[1] for p in pk2])
for k in (1, 2):
    M = np.column_stack([np.ones_like(pj), pj**(-k)])
    c, *_ = np.linalg.lstsq(M, ph, rcond=None)
    print("峰高 h_inf(j^-%d 修正) = %.4e   a=%+.3e  残差 %.2e"
          % (k, c[0], c[1], np.sqrt(((ph-M@c)**2).sum())))

d = np.angle(A[1:]/A[:-1])
fl = [int(js[i]) for i in range(len(d)) if d[i] < -1.0]
print("\npi 翻转发生在 j ->", [f+1 for f in fl], "（步长 %.6f，其余步长 %+.6f）"
      % (d.max(), np.median(d[d > 0])))

# 局部线性零点估计: j0 = j + |A(j)|/(|A(j)|+|A(j+1)|)
print("\n零点估计（翻转对之间的局部线性插值）:")
z = []
for f in fl:
    i = int(np.where(js == f)[0][0])
    a, b = abs(A[i]), abs(A[i+1])
    j0 = js[i] + a/(a+b)
    z.append(j0)
    print("  (%g,%g): |A|=%.4e, %.4e -> j0=%.4f" % (js[i], js[i+1], a, b, j0))
z = np.array(z)
print("  逐段间隔:", " ".join("%.4f" % x for x in np.diff(z)))
c1 = np.polyfit(np.arange(len(z)-1)+1, z[1:], 1)
print("  末四段线性: P=%.4f  phi=%.4f  -> 2pi/P=%.6f  (ImS=1.229580, 差 %.2f%%)"
      % (c1[0], c1[1], 2*np.pi/c1[0], (2*np.pi/c1[0]/1.229580-1)*100))

def fit(P, phi, env):
    s2 = np.sin(np.pi*(js-phi)/P)**2
    cols = [s2] + ([s2/js] if env >= 1 else []) + ([s2/js**2] if env >= 2 else [])
    M = np.column_stack(cols); c, *_ = np.linalg.lstsq(M, Y, rcond=None)
    r = Y - M@c; return float(r@r), c
best = None
for env in (0,1,2):
    for P in np.arange(4.8, 5.4, 1e-3):
        for phi in np.arange(2.6, 3.9, 2e-3):
            ch, c = fit(P, phi, env)
            if best is None or ch < best[0]: best = (ch, P, phi, env, c)
ch, P, phi, env, c = best
print("  全曲线 sin^2 拟合: env=%d P=%.4f phi=%.4f rms=%.3e" % (env, P, phi, np.sqrt(ch)))
for Pt in (5.000, 5.091043, 5.110025):
    b = None
    for ph_ in np.arange(2.6, 3.9, 2e-3):
        x, _ = fit(Pt, ph_, env)
        if b is None or x < b[0]: b = (x, ph_)
    print("    固定 P=%.6f: best phi=%.4f rms=%.3e" % (Pt, b[1], np.sqrt(b[0])))
print("\nA(26)=%.9e  Y(26)=%.4e" % (abs(A[-1]), Y[-1]))