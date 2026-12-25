# -*- coding: utf-8 -*-
"""生成 GP: 389a1/p=11/K=Q(sqrt-2) 反cyclotomic theta 元素 Theta_{E/K,2} 复刻.
CH22 (Castella-Hsieh 1809.09066) 公式:
  Theta_{E/K,n}(T) = (1/alpha^{n+1}) * Sum_{i=0}^{p^n-1} Sum_{a in mu_{p-1}}
                     (alpha*f_E(P_n^{a*u^i}) - f_E(P_{n+1}^{a*u^i})) * (1+T)^i
P_n^x = 路径 {0, x/p^n} (x = a*u^i mod p^n 的整数代表), f_E = msfromell(E,1) 模符号.
p=11, n=2: 分母 121 (P_2) 与 1331 (P_3); u = 1+p = 12; a = 1..10.
"""
p = 11
n = 2
u = 1 + p
lines = [
    'default(parisize, 4G);',
    'E = ellinit([0,1,1,-2,0]);',
    'MS = msfromell(E, 1);',
    'M = MS[1];',
    'v = MS[2];',
]
# P_2: 分母 p^2=121; P_3: 分母 p^3=1331
p2, p3 = p ** 2, p ** 3
for i in range(p ** n):          # i = 0..120
    for a in range(1, p):        # a = 1..10 (Teichmuller 代表)
        x2 = (a * (u ** i)) % p2
        x3 = (a * (u ** i)) % p3
        lines.append('print(Str("i=%d a=%d f2=%d/%d=", mseval(M, v, [0,1;%d,%d])));' % (i, a, x2, p2, x2, p2))
        lines.append('print(Str("i=%d a=%d f3=%d/%d=", mseval(M, v, [0,1;%d,%d])));' % (i, a, x3, p3, x3, p3))
lines.append('print("DONE");')
lines.append('quit();')
with open(r"C:\proj2\BSD\Probe389\theta_389a1_11.gp", "w", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
print("written: %d mseval pairs" % (p ** n * (p - 1)))
