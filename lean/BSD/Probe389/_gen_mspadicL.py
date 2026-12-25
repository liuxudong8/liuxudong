# -*- coding: utf-8 -*-
"""诊断: PARI mspadicL 直接算 L_p(0) (p=13, 17, 19), 仲裁 T^0 是否应消失.
mspadicinit(M, p, prec, flag): prec=7 (13^7 / 17^7 / 19^7 精度位).
"""
lines = ['default(parisize, 4G);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for p in [13, 17, 19]:
    lines.append('W = mspadicinit(M, %d, 7, 0);' % p)
    lines.append('L = mspadicL(W, v);')
    lines.append('print(Str("p=%d Lp0=", L(0)));' % p)
    lines.append('print(Str("p=%d Lp1=", L(1)));' % p)
    lines.append('print(Str("p=%d Lp2=", L(2)));' % p)
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_mspadicL.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
