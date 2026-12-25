# -*- coding: utf-8 -*-
"""389a1/p series(p) 点生成器 → PARI gp 脚本 (参数化, print+shell 重定向).
用法: python gen_series_p.py <p> <a_p>
Sage series(n=3, prec=5): j=0..p^{n-1}-1, a=1..p-1, b = teich[a]*gamma^j, gamma=1+p.
求值点: {0, b/(p*w)} 分母 p^3 与 {0, b/w} 分母 p^2 (w=p^{n-1}).
padic_prec = max(e_bounds(2,5,p))+5 = 7.
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from l11_series import teichmuller

p = int(sys.argv[1]); ap = int(sys.argv[2])
n, prec, padic_prec = 3, 5, 7
gamma = 1 + p
p_power = p ** (n - 1)
w = p_power
pd, pw = p ** n, w

lines = []
lines.append('default(parisize, 256M);')
lines.append('E = ellinit([0,1,1,-2,0]);')
lines.append('MS = msfromell(E, 1);')
lines.append('M = MS[1];')
lines.append('v = MS[2];')
lines.append('print(Str("M(0)=", mseval(M, v, [1,0;0,1])));')

pts_d, pts_w = [], []
for j in range(p_power):
    gp_ = pow(gamma, j, p ** padic_prec)
    for a in range(1, p):
        b = teichmuller(a, p, padic_prec) * gp_
        pts_d.append((j, a, b % pd))
        pts_w.append((j, a, b % pw))

for (j, a, c) in pts_d:
    lines.append('print(Str("j=%d a=%d r%d=%d/%d: ", mseval(M, v, [0,1;%d,%d])));' % (j, a, pd, c, pd, c, pd))
for (j, a, c) in pts_w:
    lines.append('print(Str("j=%d a=%d r%d=%d/%d: ", mseval(M, v, [0,1;%d,%d])));' % (j, a, pw, c, pw, c, pw))
lines.append('print("DONE");')
lines.append('quit();')

out = r"C:\proj2\BSD\Probe389\ms389a1_series%d.gp" % p
with open(out, "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("gp script written: %s | %d lines (%d r%d + %d r%d points)" % (
    out, len(lines), len(pts_d), pd, len(pts_w), pw))
