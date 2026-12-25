# -*- coding: utf-8 -*-
"""诊断: 分布恒等式第三项的正确形式 f(c/p) (未约化路径) vs f(c mod p / p).
PARI 直接求值 f({0,1}), f(35/13), f(102/13), f(9/13), f(11/13)."""
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for (c, d) in [(0, 1), (1, 1), (35, 13), (102, 13), (9, 13), (11, 13), (2, 1), (3, 1)]:
    lines.append('print(Str("f(%d/%d)= ", mseval(M, v, [0,1;%d,%d])));' % (c, d, c, d))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_dist_extra.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
