# -*- coding: utf-8 -*-
"""诊断: PARI 内部总测度检查. 对分母 d = 13, 169, 2197: Σ_{b=1}^{d-1} mseval([0,1;b,d]).
调和测度性质要求三者相等且 = f(1/1) = 0. 另测路径加法 f({0,35/169}) 分解. """
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         's13 = 0; for(b = 1, 12, s13 += mseval(M, v, [0,1;b,13]));',
         'print("sum13=", s13);',
         's169 = 0; for(b = 1, 168, s169 += mseval(M, v, [0,1;b,169]));',
         'print("sum169=", s169);',
         's2197 = 0; for(b = 1, 2196, s2197 += mseval(M, v, [0,1;b,2197]));',
         'print("sum2197=", s2197);',
         'print("f11=", mseval(M, v, [0,1;1,1]));',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_totalmass.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
