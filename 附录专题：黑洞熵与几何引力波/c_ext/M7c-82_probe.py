import mpmath as mp
mp.mp.dps = 30
phi = (1+mp.sqrt(5))/2
deg = lambda r: r*180/mp.pi

print("=== 1. 稿中三个 x 与 tan(theta) ===")
x = {"x1":mp.mpf("2.2519"), "x2":mp.mpf("0.807"), "x3":mp.mpf("0.234")}
t = {"t12":mp.mpf("0.2316"), "t23":mp.mpf("0.0413879"), "t13":mp.mpf("0.003647")}
print("  x1/x2 =", mp.nstr(x["x1"]/x["x2"],8), "  phi^2 =", mp.nstr(phi**2,8), "  差%=", mp.nstr(abs(x["x1"]/x["x2"]/(phi**2)-1)*100,4))
print("  x2/x3 =", mp.nstr(x["x2"]/x["x3"],8), "  phi^2 =", mp.nstr(phi**2,8), "  差%=", mp.nstr(abs(x["x2"]/x["x3"]/(phi**2)-1)*100,4))
print("  x1/x3 =", mp.nstr(x["x1"]/x["x3"],8), "  phi^4 =", mp.nstr(phi**4,8), "  差%=", mp.nstr(abs(x["x1"]/x["x3"]/(phi**4)-1)*100,4))

print()
print("=== 2. tan(theta) 与 1/phi^n 的比对（稿称『都由 1/phi 产生』）===")
for k, v in t.items():
    print(f"  {k} = {mp.nstr(v,8)}")
    for n in range(1, 16):
        c = 1/phi**n
        if abs(c/v - 1) < 0.25:
            print(f"      1/phi^{n:<2d} = {mp.nstr(c,8)}   相对差 {mp.nstr((c/v-1)*100,4)}%")

print()
print("=== 3. arccos(1/phi) 与各角的倍数（精确几何事实）===")
a = mp.acos(1/phi)
print("  arccos(1/phi) =", mp.nstr(deg(a),8), "°   (正十二面体 顶点-中心-面心 角)")
for name, val in [("Cabibbo 13.04", mp.mpf("13.04")), ("theta13 0.201", mp.mpf("0.201")), ("theta23 2.37", mp.mpf("2.37")), ("gamma 66.8", mp.mpf("66.8"))]:
    print(f"  {name:>14s}° / arccos(1/phi) = {mp.nstr(val/deg(a),8)}")
print(f"  arccos(1/phi)/4 = {mp.nstr(deg(a)/4,8)}°   vs Cabibbo 13.04°  差 " + mp.nstr(deg(a)/4-13.04,5) + "° (" + mp.nstr((deg(a)/4-13.04)/13.04*100,4) + "%)")

print()
print("=== 4. 质量间隙：稿 vs PDG 真实夸克质量差 ===")
mq = {"u":mp.mpf("2.16"), "d":mp.mpf("4.67"), "s":mp.mpf("93.4"), "c":mp.mpf("1270"), "b":mp.mpf("4180"), "t":mp.mpf("172700")}
paper = {"dm12 (d-u)":mp.mpf("46.32"), "dm23 (s-d)":mp.mpf("8.28"), "dm13 (b-u)":mp.mpf("0.73")}
real  = {"dm12 (d-u)":mq["d"]-mq["u"], "dm23 (s-d)":mq["s"]-mq["d"], "dm13 (b-u)":mq["b"]-mq["u"]}
print(f"  {'通道':>14s} {'稿(MeV)':>10s} {'PDG(MeV)':>12s} {'倍数':>10s}")
for k in paper:
    r = real[k]/paper[k]
    print(f"  {k:>14s} {mp.nstr(paper[k],6):>10s} {mp.nstr(real[k],6):>12s} {mp.nstr(r,6):>10s}x")
