# -*- coding: utf-8 -*-
"""诊断: PARI 内部验证 Hecke 分布律 (单行循环)."""
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];',
         'a13 = ellap(E, 13);',
         'for(c = 1, 12, {',
         '  lhs = a13 * mseval(M, v, [0,1;c,169]);',
         '  s = 0;',
         '  for(m = 0, 12, s += mseval(M, v, [0,1;c+169*m,2197]));',
         '  rhs = s + mseval(M, v, [0,1;c,13]);',
         '  if(lhs != rhs, print("c=", c, " lhs=", lhs, " rhs=", rhs, " d=", lhs-rhs));',
         '});',
         'print("DONE");',
         'quit();']
with open(r"C:\proj2\BSD\Probe389\_diag_pari_dist2.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
