# -*- coding: utf-8 -*-
"""389a1/p series(p) 复刻判定 (参数化).
用法: python read_series_p.py <p> <a_p>
验证: T^2 || L_p(T) mod p^k (ord_T = 2), 跨素数数值推广.
参数: n=3, prec=5, padic_prec=7; 分母 p^3 与 p^2 (w=p^{n-1}).
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import series_lp, fmt_series

p = int(sys.argv[1]); ap = int(sys.argv[2])
pd, pw = p ** 3, p ** 2

pari_d, pari_w = {}, {}
m0 = None
raw = []
with open(r"C:\proj2\BSD\Probe389\ms389a1_series%d_out.txt" % p, encoding="utf-8") as fh:
    for line in fh:
        line = line.strip()
        if not line or line == "DONE":
            continue
        m = re.match(r"M\(0\)=([^\s]+)", line)
        if m:
            m0 = F(m.group(1))
            continue
        m = re.match(r"j=(\d+) a=(\d+) r(\d+)=(\d+)/(\d+):\s*([^\s]+)", line)
        if m:
            j, a = int(m.group(1)), int(m.group(2))
            r = F(int(m.group(4)), int(m.group(5)))
            val = F(m.group(6))
            raw.append((j, a, r, val))
            (pari_d if m.group(3) == str(pd) else pari_w)[r] = val

seen, dups_ok = {}, True
for (j, a, r, val) in raw:
    if r in seen:
        if seen[r] != val:
            print("INCONSISTENT:", r, seen[r], "vs", val)
            dups_ok = False
    else:
        seen[r] = val
print("p=%d M(0) = %s | distinct r%d: %d | distinct r%d: %d | dups consistent: %s" % (
    p, m0, pd, len(pari_d), pw, len(pari_w), dups_ok))
assert m0 == 0 and dups_ok

def lam(r):
    d = pari_d if r.denominator == pd else pari_w
    return d[r]

out = series_lp(p=p, ap=ap, lam=lam, real_components=2, n=3, prec=5, eta=0, c_bound=0)
print("\n--- L_%d(T) series(%d) ---" % (p, p))
print(fmt_series(out, p))
for l, (c, bd) in enumerate(out):
    print("T^%d: c = %d mod %d^%d | mod %d = %d | v >= %d" % (l, c, p, bd, p, c % p, bd))
t0, t1, t2 = out[0][0], out[1][0], out[2][0]
b0, b1 = out[0][1], out[1][1]
ok = (t0 % p == 0 and t1 % p == 0 and t2 % p != 0)
print("ord_T 判定: T0≡0 mod %d^%d: %s | T1≡0 mod %d^%d: %s | T2≢0 mod %d: %s ⟹ ord_T = %s" % (
    p, b0, t0 % p == 0, p, b1, t1 % p == 0, p, t2 % p != 0, 2 if ok else "?"))
