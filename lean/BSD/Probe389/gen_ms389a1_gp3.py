# -*- coding: utf-8 -*-
"""389a1/p=3 series(3) 点生成器 → PARI gp 脚本 (v2: 单一字符串模板).
Sage series(n=3, prec=5): j=0..p^{n-1}-1=8, a=1..p-1=2, b = teich[a]*gamma^j, gamma=1+p=4.
求值点: {0, b/(p*w)} 分母 27 与 {0, b/w} 分母 9 (w=p^{n-1}=9).
padic_prec = max(e_bounds(2,5,3))+5 = 7 (3^7=2187).
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from l11_series import teichmuller

p, n, prec = 3, 3, 5
padic_prec = 7
gamma = 1 + p
p_power = p ** (n - 1)   # 9
w = p_power              # 9
p27, p9 = p ** n, w      # 27, 9

lines = []
lines.append('default(parisize, 256M);')
lines.append('f = "/tmp/ms389a1_series3_out.txt";')
lines.append('E = ellinit([0,1,1,-2,0]);')
lines.append('MS = msfromell(E, 1);')
lines.append('M = MS[1];')
lines.append('v = MS[2];')
lines.append('write(f, Str("M(0)=", mseval(M, v, [1,0;0,1])));')

pts27, pts9 = [], []
for j in range(p_power):
    gp = pow(gamma, j, p ** padic_prec)
    for a in range(1, p):
        b = teichmuller(a, p, padic_prec) * gp
        c27 = b % p27
        c9 = b % p9
        pts27.append((j, a, c27))
        pts9.append((j, a, c9))

for (j, a, c) in pts27:
    lines.append('write(f, Str("j=%d a=%d r27=%d/27: ", mseval(M, v, [0,1;%d,27])));' % (j, a, c, c))
for (j, a, c) in pts9:
    lines.append('write(f, Str("j=%d a=%d r9=%d/9: ", mseval(M, v, [0,1;%d,9])));' % (j, a, c, c))
lines.append('write(f, "DONE");')
lines.append('quit();')

with open(r"C:\proj2\BSD\Probe389\ms389a1_series3.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("gp script written: %d lines (%d r27 + %d r9 points)" % (len(lines), len(pts27), len(pts9)))
