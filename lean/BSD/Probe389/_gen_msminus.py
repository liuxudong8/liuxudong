# -*- coding: utf-8 -*-
"""诊断: msfromell(E, -1) (M⁻) 对 8 个不对称相关点, 对照 sign=+1.
若 M⁻ 在这些点上"反对称" (f⁻(r) = -f⁻(1-r)), 则 PARI 的 sign 语义或我们的选择有误.
"""
pts = [(641, 2197), (1556, 2197), (778, 2197), (1419, 2197)]
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, -1);',
         'M = MS[1];',
         'v = MS[2];']
for (c, d) in pts:
    lines.append('print(Str("c=%d/%d: ", mseval(M, v, [0,1;%d,%d])));' % (c, d, c, d))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_msminus.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
