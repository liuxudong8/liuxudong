import mpmath as mp
mp.mp.dps = 40
G  = mp.catalan
vt = mp.mpf("1.0149416064096536")
Vd = mp.mpf("20.5801993539")
Vo = mp.mpf("3.66386237671")
d  = Vd/vt - 20
e  = 4 - Vo/vt
pi = mp.pi
print("G (Catalan) =", mp.nstr(G, 20))
print("d (十二面体偏差) =", mp.nstr(d, 20))
print("e (八面体偏差)   =", mp.nstr(e, 20))
print("e 的恒等式 (4vt-4G)/vt =", mp.nstr((4*vt-4*G)/vt, 20), " 差=", mp.nstr(e-(4*vt-4*G)/vt, 5))
print()
base = {"G":G, "G^2":G**2, "G^3":G**3, "1/G":1/G, "1/G^2":1/G**2,
        "G*pi":G*pi, "G/pi":G/pi, "G*pi^2":G*pi**2, "G/pi^2":G/pi**2,
        "G*vt":G*vt, "G/vt":G/vt, "vt/G":vt/G, "4G":4*G, "4G/vt":4*G/vt,
        "1-G":1-G, "1-1/G":1-1/G, "G/2":G/2, "G/3":G/3, "G/4":G/4,
        "2G":2*G, "3G":3*G, "G+1/4":G+mp.mpf(1)/4, "G-pi/4":G-pi/4,
        "e":e, "e/2":e/2, "e*G":e*G, "e/G":e/G}
rows = sorted(((abs(d-v), k, v) for k, v in base.items()))
print("--- 最接近 d 的 G 组合（前 8）---")
for diff, k, v in rows[:8]:
    print(f"  {k:>12s} = {mp.nstr(v,16):>22s}   |d-{k}| = {mp.nstr(diff,6)}")
print()
print("--- 纯组合候选（不含 G）---")
pure = {"1/pi":1/pi, "1/pi^2":1/pi**2, "ln(4/3)":mp.log(mp.mpf(4)/3), "1/3.6":mp.mpf(1)/mp.mpf("3.6"),
        "1/(2pi)":1/(2*pi), "sqrt2-1":mp.sqrt(2)-1, "(5-sqrt5)/10":(5-mp.sqrt(5))/10,
        "1/72":mp.mpf(1)/72, "pi/12":pi/12, "1-e/3":1-e/3}
for k, v in sorted(pure.items(), key=lambda kv: abs(d-kv[1])):
    print(f"  {k:>12s} = {mp.nstr(v,16):>22s}   |d-{k}| = {mp.nstr(abs(d-v),6)}")
print()
print("--- 比值 e/d ---")
print("  e/d =", mp.nstr(e/d, 16), "  sqrt2 =", mp.nstr(mp.sqrt(2),16), "  差=", mp.nstr(e/d-mp.sqrt(2),6))
print("  Vd/(20vt) =", mp.nstr(Vd/(20*vt), 16))
