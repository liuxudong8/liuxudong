# -*- coding: utf-8 -*-
"""诊断: PARI mspadicL 全素数 ord_T 判定. p=3,5,7,13,17,19.
判定: L(0)=0, L'(0)=0, L''(0)!=0 => ord_T=2.
"""
lines = ['default(parisize, 4G);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for p in [3, 5, 7, 13, 17, 19]:
    lines.append('W = mspadicinit(M, %d, 7, 1);' % p)
    lines.append('mu = mspadicmoments(W, v);')
    lines.append('print("p=%d r0=", mspadicL(mu, 0, 0));' % p)
    lines.append('print("p=%d r1=", mspadicL(mu, 0, 1));' % p)
    lines.append('print("p=%d r2=", mspadicL(mu, 0, 2));' % p)
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_mspadicL_all.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
