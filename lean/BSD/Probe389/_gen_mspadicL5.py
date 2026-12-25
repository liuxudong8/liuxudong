# -*- coding: utf-8 -*-
"""诊断: mspadicL(mu, s, r) 直接传参求值. p=13. """
lines = ['default(parisize, 4G);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         'W = mspadicinit(M, 13, 7, 1);',
         'mu = mspadicmoments(W, v);',
         'print("mu type: ", type(mu));',
         'L = mspadicL(mu);',
         'print("L type: ", type(L));',
         'print("L(0): ", mspadicL(mu, 0));',
         'print("L(1): ", mspadicL(mu, 1));',
         'print("L(2): ", mspadicL(mu, 2));',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_mspadicL5.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
