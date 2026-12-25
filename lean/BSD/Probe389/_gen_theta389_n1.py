# -*- coding: utf-8 -*-
"""生成 GP: Theta_{E/K,1} 复刻 (n=1, 安全层 P_1=分母11, P_2=分母121).
Theta_{E/K,1}(T) = (1/alpha^2) * Sum_{i=0}^{10} Sum_{a=1}^{10} (alpha*f({0,a/11}) - f({0,x2/121})) * (1+T)^i
x2 = a*12^i mod 121. 输出 mod (11, T^11), 对比 CH22 靶 mod 11.
"""
lines = [
    'default(parisize, 4G);',
    'E = ellinit([0,1,1,-2,0]);',
    'MS = msfromell(E, 1);',
    'M = MS[1];',
    'v = MS[2];',
]
p, n = 11, 1
p1, p2 = p ** 1, p ** 2
for i in range(p ** n):
    for a in range(1, p):
        x1 = (a * (12 ** i)) % p1   # = a mod 11
        x2 = (a * (12 ** i)) % p2
        lines.append('print(Str("i=%d a=%d f1=%d/%d=", mseval(M, v, [0,1;%d,%d])));' % (i, a, x1, p1, x1, p1))
        lines.append('print(Str("i=%d a=%d f2=%d/%d=", mseval(M, v, [0,1;%d,%d])));' % (i, a, x2, p2, x2, p2))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11_n1.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written: %d pairs" % (p ** n * (p - 1)))
