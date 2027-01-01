import mpmath as mp
mp.mp.dps = 30
vt = mp.mpf("1.0149416064096536")
Vd = mp.mpf("20.5801993539")
Vo = mp.mpf("3.66386237671")
d  = Vd/vt - 20          # 十二面体体积比残差
e  = 4 - Vo/vt           # 八面体
deg = lambda r: r*180/mp.pi

# 五种柏拉图多面体二面角
di = {"T(3,3)": mp.acos(mp.mpf(1)/3),
      "C(4,3)": mp.pi/2,
      "O(3,4)": mp.acos(-mp.mpf(1)/3),
      "D(5,3)": mp.acos(-1/mp.sqrt(5)),
      "I(3,5)": mp.acos(-mp.sqrt(5)/3)}
print("=== 二面角 ===")
for k,v in di.items(): print(f"  {k}: {mp.nstr(deg(v),8)}° = {mp.nstr(v,8)} rad")

print()
print("=== 把 d 读成角（三种映射）===")
print(f"  d 本身作弧度        : {mp.nstr(deg(d),8)}°")
print(f"  arccos(1-d)         : {mp.nstr(deg(mp.acos(1-d)),8)}°")
print(f"  arcsin(d)           : {mp.nstr(deg(mp.asin(d)),8)}°")
print(f"  d*2pi 作弧度        : {mp.nstr(deg(d*2*mp.pi),8)}°")
print(f"  d*pi  作弧度        : {mp.nstr(deg(d*mp.pi),8)}°")

print()
print("=== 与二面角差值的比对（关键组合）===")
T=di["T(3,3)"]; C=di["C(4,3)"]; O=di["O(3,4)"]; D=di["D(5,3)"]; I=di["I(3,5)"]
combos = {
 "D-C": D-C, "C-T": C-T, "O-C": O-C, "I-D": I-D, "D-O": D-O,
 "(D-C)/2": (D-C)/2, "(O-C)/2": (O-C)/2, "(C-T)/2": (C-T)/2,
 "pi-D": mp.pi-D, "pi-O": mp.pi-O,
 "arctan(1/2)": mp.atan(mp.mpf(1)/2),
 "arctan(1/3)": mp.atan(mp.mpf(1)/3),
}
dd = deg(d)
for k,v in sorted(combos.items(), key=lambda kv: abs(deg(kv[1])-dd)):
    print(f"  {k:>12s} = {mp.nstr(deg(v),8):>10s}°   |差 d| = {mp.nstr(abs(deg(v)-dd),6)}°")

print()
print("=== CKM/PMNS 角对照（PDG 量级）===")
ckm = {"theta12(Cabibbo)": mp.mpf("13.04"), "theta23": mp.mpf("2.38"),
       "theta13": mp.mpf("0.201"), "delta_CP": mp.mpf("65.5"),
       "PMNS theta12": mp.mpf("33.4"), "PMNS theta23": mp.mpf("49.0"), "PMNS theta13": mp.mpf("8.6")}
for k,v in ckm.items():
    print(f"  {k:>16s} = {mp.nstr(v,6):>7s}°   |差 d| = {mp.nstr(abs(v-dd),6)}°")
