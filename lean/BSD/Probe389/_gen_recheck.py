# -*- coding: utf-8 -*-
"""诊断: 重跑 4 个不对称点及其对称点, 确认 PARI 值 (非 parse 错误)."""
pts = [(641, 2197), (1556, 2197), (778, 2197), (1419, 2197)]
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for (c, d) in pts:
    lines.append('print(Str("c=%d/%d: ", mseval(M, v, [0,1;%d,%d])));' % (c, d, c, d))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_recheck.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
