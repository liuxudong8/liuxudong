# -*- coding: utf-8 -*-
"""A5 flavor menu v2：把 A5(icosahedral) 的 3-dim rep 真搭出来，验书上三条说法。
 (1) 轴对角度谱 —— 验证构造
 (2) C5 投影 |<e_i|n5>|^2 与 5|U|^2 —— 直接验书上的 '5|U|^2 = 3/2'
 (3) C5-C3 本征基重叠 |U_ij|^2
 (4) 与 3/10、0.3065247、0.2763932 对账
 (5) '24' 在 A5/H3 里的出处
"""
import numpy as np, math
from collections import Counter, defaultdict

phi = (1 + 5 ** 0.5) / 2

def qmul(a, b):
    w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
    return np.array([w1*w2 - x1*x2 - y1*y2 - z1*z2,
                     w1*x2 + x1*w2 + y1*z2 - z1*y2,
                     w1*y2 - x1*z2 + y1*w2 + z1*x2,
                     w1*z2 + x1*y2 - y1*x2 + z1*w2])

def key(q, tol=8):
    return tuple(np.round(q, tol))

def rot(q):
    w, x, y, z = q
    R = np.array([[1-2*(y*y+z*z), 2*(x*y-w*z),   2*(x*z+w*y)],
                  [2*(x*y+w*z),   1-2*(x*x+z*z), 2*(y*z-w*x)],
                  [2*(x*z-w*y),   2*(y*z+w*x),   1-2*(x*x+y*y)]])
    # 投影回 SO(3)，去掉累积误差
    U, _, Vt = np.linalg.svd(R)
    return U @ Vt

g1 = np.array([1., 1., 1., 1.]) / 2
g2 = np.array([phi, 1., 1 / phi, 0.]) / 2
S = {key(g1), key(g2)}
stack = [g1, g2]
while stack:
    q = stack.pop()
    for g in (g1, g2):
        r = qmul(q, g); k = key(r)
        if k not in S:
            S.add(k); stack.append(r)
print("|2I| =", len(S))

def rkey(R): return tuple(np.round(R, 7).ravel().tolist())
Rs = {}
for k in S:
    R = rot(np.array(k)); Rs[rkey(R)] = R
print("|A5| =", len(Rs))

def order(R, atol=1e-6):
    M = np.eye(3)
    for k in range(1, 13):
        M = M @ R
        if np.abs(M - np.eye(3)).max() < atol:
            return k
    return 0

cnt = Counter(order(R) for R in Rs.values())
print("element orders:", dict(sorted(cnt.items())))
print("orth err max:", max(float(np.abs(R @ R.T - np.eye(3)).max()) for R in Rs.values()))

def axis(R):
    w, V = np.linalg.eig(R)
    i = int(np.argmin(abs(w - 1)))
    n = np.real(V[:, i]); n = n / np.linalg.norm(n)
    if n[int(np.argmax(abs(n)))] < 0:
        n = -n
    return n

def dedupe(L, tol=1e-5):
    out = []
    for n in L:
        if not any(abs(abs(float(np.dot(n, m))) - 1) < tol for m in out):
            out.append(n)
    return out

axes = {o: dedupe([axis(R) for R in Rs.values() if order(R) == o]) for o in (5, 3, 2)}
print("axes 5/3/2 = %d/%d/%d" % (len(axes[5]), len(axes[3]), len(axes[2])))

def ang(n, m):
    return math.degrees(math.acos(min(1.0, abs(float(np.dot(n, m))))))

print("\n--- (1) 轴对角度谱（书里的 31.72/37.38/58.28/20.91/54.74/69.09）---")
for a, b, nm in ((5, 3, "5-3"), (5, 2, "5-2"), (5, 5, "5-5"), (3, 3, "3-3"), (3, 2, "3-2"), (2, 2, "2-2")):
    vals = sorted({round(ang(n, m), 4) for n in axes[a] for m in axes[b]
                   if not (a == b and (np.allclose(n, m) or np.allclose(n, -m)))})
    print("  %s : %s" % (nm, vals))

print("\n--- (2) C5 投影：|<e_i|n5>|^2（标准基就是 R^3 的自然基）---")
comp = sorted({round(float(x*x), 6) for n in axes[5] for x in n})
print("  |n5_i|^2 取值:", comp)
print("  5*|n5_i|^2  :", [round(5*c, 6) for c in comp])
print("  1/(2+phi)   = %.6f   phi^2/(2+phi) = %.6f" % (1/(2+phi), phi**2/(2+phi)))
print("  书称 5|U|^2 = 3/2 = 1.500000  ->  |U|^2 = 0.300000")

def eigbasis(R):
    w, V = np.linalg.eig(R)
    idx = np.argsort(np.angle(w))
    V = V[:, idx]
    return V / np.linalg.norm(V, axis=0)

print("\n--- (3) C5-C3 重叠 |U_ij|^2（规范不变）---")
rows = {}
for R5x in [R for R in Rs.values() if order(R) == 5]:
    n5 = axis(R5x)
    for R3x in [R for R in Rs.values() if order(R) == 3]:
        a = round(ang(n5, axis(R3x)), 3)
        U = eigbasis(R5x).conj().T @ eigbasis(R3x)
        rows.setdefault(a, set()).add(tuple(np.round(np.sort((abs(U)**2).ravel()), 5).tolist()))
for a in sorted(rows):
    for v in sorted(rows[a]):
        print("  axis %7.3f deg : %s" % (a, list(v)))

print("\n--- (4) 对账 ---")
print("  3/10                     = 0.300000")
print("  sin^2_12 (第四章脚本)     = 0.306525   theta12 = 33.6176")
print("  sin^2_12 (书上 5.1 节)    = 0.300000   theta12 = 33.2110 (= asin sqrt(0.3))")
print("  1/(2+phi) = GR 混合       = %.6f   theta12 = %.4f = arctan(1/phi)" % (1/(2+phi), math.degrees(math.atan(1/phi))))
print("  alpha^-1: GR  %.4f | 3/10 版 %.4f | 脚本版 %.4f | CODATA 137.035999177"
      % (24*math.pi/math.sqrt(1/(2+phi)), 24*math.pi/math.sqrt(0.3), 24*math.pi/0.553646781))

print("\n--- (5) '24' 的出处 ---")
print("  |A5| order-5 元素数 = %d   (6 轴 x 4)" % cnt.get(5))
print("  |A5| order-3 元素数 = %d" % cnt.get(3))
print("  |A5| order-2 元素数 = %d" % cnt.get(2))
print("  |2T| = |S4| = 4! = 24 ; |A5|/5 = 12 ; 120/5 = 24 = |S4|")
print("  5|U|^2 实测: %s   vs 书本 1.5" % [round(5*c, 6) for c in comp])
