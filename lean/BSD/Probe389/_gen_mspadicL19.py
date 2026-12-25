# -*- coding: utf-8 -*-
"""诊断: p=19 mspadicL, 加大 parisizemax. """
lines = ['default(parisizemax, 16G);',
         'default(parisize, 8G);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         'W = mspadicinit(M, 19, 7, 1);',
         'mu = mspadicmoments(W, v);',
         'print("p=19 r0=", mspadicL(mu, 0, 0));',
         'print("p=19 r1=", mspadicL(mu, 0, 1));',
         'print("p=19 r2=", mspadicL(mu, 0, 2));',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_mspadicL19.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
