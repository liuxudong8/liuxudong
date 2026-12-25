# -*- coding: utf-8 -*-
"""诊断: mseval 路径约定实验 (p=13 不对称点).
1) [0,1;c,d] vs [1,0;c,d]: 方向 (应差符号)
2) [0,1;c,d] vs [0,1;-c,-d]: f(r) vs f(-r) (M+: f(-r)=f(1-r))
"""
pts = [641, 1556, 778, 1419]
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for c in pts:
    lines.append('print(Str("f01(%d)= ", mseval(M, v, [0,1;%d,2197])));' % (c, c))
    lines.append('print(Str("f10(%d)= ", mseval(M, v, [1,0;%d,2197])));' % (c, c))
    lines.append('print(Str("fneg(%d)= ", mseval(M, v, [0,1;%d,-2197])));' % (c, -c))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_path.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
