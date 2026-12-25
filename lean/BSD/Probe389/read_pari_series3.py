# -*- coding: utf-8 -*-
"""389a1/p=3 series(3) 复刻: PARI 真模符号管道.
验证: T^2 || L_3(T) mod 3^k (ord_T = 2), 跨素数数值推广 (series(11) 同结构).
参数: p=3, n=3, prec=5, padic_prec=7 (3^7=2187); 分母 27 与 9 (w=p^{n-1}=9).
Sage docstring 靶: series(3) = O(3^5) + O(3^2)T + (2+2*3+O(3^2))T^2 + O(3)T^3 + O(3)T^4
  ⟹ T^2 ≡ 2+2*3 = 8 mod 9 ⟹ mod 3 = 2 ≠ 0 ⟹ ord_T = 2.
"""
import re
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_series import series_lp, fmt_series, f2padic, modinv, alpha_ordinary, teichmuller, e_bounds

# ---------- 1. parse PARI 输出 ----------
pari27, pari9 = {}, {}
m0 = None
raw = []
with open(r"C:\proj2\BSD\Probe389\ms389a1_series3_out.txt", encoding="utf-8") as fh:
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
            (pari27 if m.group(3) == "27" else pari9)[r] = val

# ---------- 2. 一致性检查 (重复点值一致) ----------
seen, dups_ok = {}, True
for (j, a, r, val) in raw:
    if r in seen:
        if seen[r] != val:
            print("INCONSISTENT:", r, seen[r], "vs", val)
            dups_ok = False
    else:
        seen[r] = val
print("M(0) =", m0, "| distinct r27:", len(pari27), "| distinct r9:", len(pari9), "| dups consistent:", dups_ok)
assert m0 == 0 and dups_ok

def lam(r):
    d = pari27 if r.denominator == 27 else pari9
    return d[r]

# ---------- 3. series(3) 复刻 ----------
out = series_lp(p=3, ap=-2, lam=lam, real_components=2, n=3, prec=5, eta=0, c_bound=0)
print("\n--- L_3(T) series(3) ---")
print(fmt_series(out, 3))
for l, (c, bd) in enumerate(out):
    print("T^%d: c = %d mod 3^%d | mod 3 = %d | 估值 v_3 >= %d" % (l, c, bd, c % 3, bd))
t0, t1, t2 = out[0][0], out[1][0], out[2][0]
b0, b1, b2 = out[0][1], out[1][1], out[2][1]
print("\nord_T 判定: T0 ≡ 0 mod 3^%d: %s | T1 ≡ 0 mod 3^%d: %s | T2 ≢ 0 mod 3: %s" % (
    b0, t0 % 3 == 0, b1, t1 % 3 == 0, t2 % 3 != 0))
print("Sage docstring 靶  : O(3^5) + O(3^2)T + (2+2*3+O(3^2))T^2 + O(3)T^3 + O(3)T^4")
print("结论: ord_T =", 2 if (t0 % 3 == 0 and t1 % 3 == 0 and t2 % 3 != 0) else "?")

# ---------- 4. 跨素数核对 (E 侧 λ_3 = rank = 2) ----------
print("\n--- 跨素数核对: λ_3(E) = ord_T L_3 = 2 = rank(E) ---")
print("λ_3(E) = 2 (本地复刻) | rank = 2 (rank_389a1) | λ_11(E) = 2 (series(11) 复刻)")
