# -*- coding: utf-8 -*-
"""诊断: PARI 内部验证 c=35, 102 的分布律. 另测全体 c=1..168. """
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         'a13 = ellap(E, 13);',
         'bad = 0;',
         'for(c = 1, 168, {',
         '  lhs = a13 * mseval(M, v, [0,1;c,169]);',
         '  s = 0;',
         '  for(m = 0, 12, s += mseval(M, v, [0,1;c+169*m,2197]));',
         '  rhs = s + mseval(M, v, [0,1;c,13]);',
         '  if(lhs != rhs, bad += 1; if(bad <= 6, print("c=", c, " lhs=", lhs, " rhs=", rhs, " d=", lhs-rhs)));',
         '});',
         'print("bad=", bad);',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_pari_dist3.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
