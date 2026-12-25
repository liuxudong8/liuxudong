# -*- coding: utf-8 -*-
"""诊断: mspadicL(mu, s, r) 参数语义确认: r = 导数阶? s = 插值点? p=13. """
lines = ['default(parisize, 4G);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         'W = mspadicinit(M, 13, 7, 1);',
         'mu = mspadicmoments(W, v);',
         'print("r0=", mspadicL(mu, 0, 0));',
         'print("r1=", mspadicL(mu, 0, 1));',
         'print("r2=", mspadicL(mu, 0, 2));',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_mspadicL6.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
