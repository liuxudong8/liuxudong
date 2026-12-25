# -*- coding: utf-8 -*-
"""诊断: 分布恒等式 r=0 验证: a_p·f(0) = Σ_{m=0}^{p-1} f(m/p) + f(0) ⟹ Σ_{m=1}^{p-1} f(m/p) = 0 (若 f(0)=0).
PARI 求值分母 p 的点 f(m/p) (m=1..p-1), 验证和 = 0.
"""
import sys

for p in [13, 19]:
    lines = ['default(parisize, 256M);',
             'E = ellinit([0,1,1,-2,0]);',
             'MS = msfromell(E, 1);',
             'M = MS[1];',
             'v = MS[2];']
    for c in range(1, p):
        lines.append('print(Str("c=%d/%d: ", mseval(M, v, [0,1;%d,%d])));' % (c, p, c, p))
    lines.append('print("DONE");')
    lines.append('quit();')
    out = r"C:\proj2\BSD\Probe389\_diag_dist%s.gp" % p
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("gp written:", out)
