# -*- coding: utf-8 -*-
"""诊断: 对 p=3,5,7 检查 mseval 分母 p^3 层的总测度 (单位点) 是否有 +1 偏差. """
lines = ['default(parisize, 256M);',
         'E = ellinit([0,1,1,-2,0]);',
         'MS = msfromell(E, 1);',
         'M = MS[1];',
         'v = MS[2];']
for p in [3, 5, 7]:
    p3 = p ** 3
    p2 = p ** 2
    lines.append('s3 = 0; s2 = 0;')
    lines.append('for(b = 1, %d, if(gcd(b, %d) == 1, s3 += mseval(M, v, [0,1;b,%d])));' % (p3 - 1, p, p3))
    lines.append('for(b = 1, %d, if(gcd(b, %d) == 1, s2 += mseval(M, v, [0,1;b,%d])));' % (p2 - 1, p, p2))
    lines.append('print("p=%d sum_unit_p3=", s3, " sum_unit_p2=", s2);' % p)
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\_diag_sump.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written")
