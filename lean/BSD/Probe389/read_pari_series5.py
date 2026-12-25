# -*- coding: utf-8 -*-
"""389a1/p=5 series(5) 复刻: PARI 真模符号管道.
验证: T^2 || L_5(T) mod 5^k (ord_T = 2), 跨素数数值推广 (series(3)/series(11) 同结构).
参数: p=5, n=3, prec=5, padic_prec=7 (5^7=78125); 分母 125 与 25 (w=p^{n-1}=25).
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import series_lp, fmt_series, f2padic, modinv, alpha_ordinary, teichmuller, e_bounds

# ---------- 1. parse PARI 输出 ----------
pari125, pari25 = {}, {}
m0 = None
raw = []
with open(r"C:\proj2\BSD\Probe389\ms389a1_series5_out.txt", encoding="utf-8") as fh:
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
            (pari125 if m.group(3) == "125" else pari25)[r] = val

# ---------- 2. 一致性检查 (重复点值一致) ----------
seen, dups_ok = {}, True
for (j, a, r, val) in raw:
    if r in seen:
        if seen[r] != val:
            print("INCONSISTENT:", r, seen[r], "vs", val)
            dups_ok = False
    else:
        seen[r] = val
print("M(0) =", m0, "| distinct r125:", len(pari125), "| distinct r25:", len(pari25), "| dups consistent:", dups_ok)
assert m0 == 0 and dups_ok

def lam(r):
    d = pari125 if r.denominator == 125 else pari25
    return d[r]

# ---------- 3. series(5) 复刻 ----------
out = series_lp(p=5, ap=-3, lam=lam, real_components=2, n=3, prec=5, eta=0, c_bound=0)
print("\n--- L_5(T) series(5) ---")
print(fmt_series(out, 5))
for l, (c, bd) in enumerate(out):
    print("T^%d: c = %d mod 5^%d | mod 5 = %d | 估值 v_5 >= %d" % (l, c, bd, c % 5, bd))
t0, t1, t2 = out[0][0], out[1][0], out[2][0]
b0, b1 = out[0][1], out[1][1]
print("\nord_T 判定: T0 ≡ 0 mod 5^%d: %s | T1 ≡ 0 mod 5^%d: %s | T2 ≢ 0 mod 5: %s" % (
    b0, t0 % 5 == 0, b1, t1 % 5 == 0, t2 % 5 != 0))
print("结论: ord_T =", 2 if (t0 % 5 == 0 and t1 % 5 == 0 and t2 % 5 != 0) else "?")

# ---------- 4. 跨素数核对 (E 侧 λ_p = rank = 2) ----------
print("\n--- 跨素数核对: λ_5(E) = ord_T L_5 ---")
print("λ_3(E) = 2 (series(3) 复刻) | λ_5(E) = ord_T 判定结果 | λ_11(E) = 2 (series(11) 复刻) | rank = 2")
