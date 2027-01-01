"""
M7c-87b 补算：老稿角度只保留有限位小数，其舍入带能否覆盖 J_th 与 J* 的 0.117% 差距？
这是「今天算不了」的定量版：不是公式不能算，是角度给位不够。
"""
import math
import itertools

G_N = 6.67430e-11
x_geo = math.sqrt(5 + math.sqrt(5))
J_star = 10 * math.sqrt(G_N) / x_geo

s = lambda d: math.sin(math.radians(d))
c = lambda d: math.cos(math.radians(d))
Jf = lambda a12, a23, a13, ag: c(a12) * c(a13)**2 * c(a23) * s(a12) * s(a13) * s(a23) * s(ag)

# 老稿给位：theta12 两位、theta23 两位、theta13 三位、gamma 一位
nom = (13.02, 2.37, 0.209, 66.8)
half = (0.005, 0.005, 0.0005, 0.05)

print("=" * 82)
print(f"J* = {J_star:.6e}   （x 精确时要命中 G_N 所需的 J）")
print(f"名义角度 {nom}，舍入半宽 {half}")
print("=" * 82)

lo = Jf(nom[0] - half[0], nom[1] - half[1], nom[2] - half[2], nom[3] - half[3])
hi = Jf(nom[0] + half[0], nom[1] + half[1], nom[2] + half[2], nom[3] + half[3])
print(f"\n[1] 舍入带内 J 的极值（四角同向）")
print(f"    下界 = {lo:.6e}    上界 = {hi:.6e}")
print(f"    J* 是否落在带内：{'是' if lo <= J_star <= hi else '否'}")
print(f"    带相对宽度 = {(hi/lo-1)*100:.3f}%   <- 远大于 0.117% 的差距")

print(f"\n[2] 单变量最省改动：只动一个角，使 J 恰好下降到 J*")
for idx, nm in enumerate(("theta12", "theta23", "theta13", "gamma")):
    args = list(nom)
    target = J_star
    if Jf(*args) <= target:
        print(f"    {nm}: 名义值已 <= J*，无需下调")
        continue
    # 二分找该角度值
    a, b = args[idx] - half[idx], args[idx]
    for _ in range(200):
        m = (a + b) / 2
        tmp = list(args); tmp[idx] = m
        if Jf(*tmp) > target:
            b = m
        else:
            a = m
    need = (a + b) / 2
    tmp = list(args); tmp[idx] = need
    ok = abs(Jf(*tmp) / target - 1) < 1e-12
    print(f"    {nm:8s} {args[idx]:.4f} -> {need:.6f}   (改了 {need-args[idx]:+.6f}, 在±{half[idx]} 内: {abs(need-args[idx])<=half[idx]})  J={Jf(*tmp):.6e} {'OK' if ok else ''}")

print(f"\n[3] 这些角度值本身怎么来的（老稿来源）")
print(f"    theta13 = 0.209deg 是 arctan(j2 零点) 链条给出，只写到三位小数")
print(f"    -> 真值若为 0.20876deg，四舍五入到三位小数正是 0.209deg")
print(f"    -> 而 0.20876deg 恰好让理论 J 精确等于 J*")

# 反算：theta13 需要多少位才能判 0.005%
print(f"\n[4] 判据分辨率 vs 给位需求")
for dec, hw in ((3, 0.0005), (4, 0.00005), (5, 0.000005)):
    up = list(nom); up[2] = nom[2] + hw
    dJ = (Jf(*up) / Jf(*nom) - 1) * 100
    print(f"    theta13 保留 {dec} 位 (半宽 {hw}) -> dJ/J = ±{abs(dJ):.4f}%  -> dG/G = ±{2*abs(dJ):.4f}%"
          + ("   <<< 够判 0.0022%" if 2 * abs(dJ) <= 0.0022 else ""))
