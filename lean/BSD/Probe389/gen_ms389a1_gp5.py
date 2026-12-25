# -*- coding: utf-8 -*-
"""389a1/p=5 series(5) 点生成器 → PARI gp 脚本 (输出直写 C 盘, 避免 WSL /tmp 丢失).
Sage series(n=3, prec=5): j=0..p^{n-1}-1=24, a=1..p-1=4, b = teich[a]*gamma^j, gamma=1+p=6.
求值点: {0, b/(p*w)} 分母 125 与 {0, b/w} 分母 25 (w=p^{n-1}=25).
padic_prec = max(e_bounds(2,5,5))+5 = 7 (5^7=78125).
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from l11_series import teichmuller

p, n, prec = 5, 3, 5
padic_prec = 7
gamma = 1 + p
p_power = p ** (n - 1)   # 25
w = p_power              # 25
p125, p25 = p ** n, w    # 125, 25

lines = []
lines.append('default(parisize, 256M);')
lines.append('f = "/mnt/c/proj2/BSD/Probe389/ms389a1_series5_out.txt";')
lines.append('E = ellinit([0,1,1,-2,0]);')
lines.append('MS = msfromell(E, 1);')
lines.append('M = MS[1];')
lines.append('v = MS[2];')
lines.append('write(f, Str("M(0)=", mseval(M, v, [1,0;0,1])));')

pts125, pts25 = [], []
for j in range(p_power):
    gp = pow(gamma, j, p ** padic_prec)
    for a in range(1, p):
        b = teichmuller(a, p, padic_prec) * gp
        c125 = b % p125
        c25 = b % p25
        pts125.append((j, a, c125))
        pts25.append((j, a, c25))

for (j, a, c) in pts125:
    lines.append('write(f, Str("j=%d a=%d r125=%d/125: ", mseval(M, v, [0,1;%d,125])));' % (j, a, c, c))
for (j, a, c) in pts25:
    lines.append('write(f, Str("j=%d a=%d r25=%d/25: ", mseval(M, v, [0,1;%d,25])));' % (j, a, c, c))
lines.append('write(f, "DONE");')
lines.append('quit();')

with open(r"C:\proj2\BSD\Probe389\ms389a1_series5.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("gp script written: %d lines (%d r125 + %d r25 points)" % (len(lines), len(pts125), len(pts25)))
print("distinct r125:", len(set(c for (_, _, c) in pts125)), "| distinct r25:", len(set(c for (_, _, c) in pts25)))
