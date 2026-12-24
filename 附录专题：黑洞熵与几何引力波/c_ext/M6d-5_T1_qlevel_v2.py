# -*- coding: utf-8 -*-
"""
M6d-5 / T1  v2  (修正版)
------------------------
v1 的两处问题:
  * 扭转 theta = exp(2 pi i h) 写成了 exp(2j*P*1j*h)，2j 是 Python 的虚数字面量 -> 算成 e^{-2 pi h}
  * q-6j 只算了 {1,1,1;1,1,1}，没有做正交性自检

本版:
  [A] D^2(r) 精确表 + r=5 = 5+sqrt5
  [B] r=5 代数: 量子维数/融合/Verlinde/S矩阵/扭转(修正)/Fibonacci 子范畴
  [C] 广义 q-6j + 正交性自检(判实现对不对) + r=5 vs 经典
  [D] 无量纲化: 同一个物理陈述在 SI 与无量纲形式的系数
  [E] Lambda: 标度论证 + r 的两种读法 + 冲突表
"""
import math, cmath

P = math.pi
phi = (1 + 5 ** 0.5) / 2
r5 = 5
k5 = r5 - 2

def d2(r):
    th = P / r
    st = math.sin(th)
    return sum((math.sin(n * th) / st) ** 2 for n in range(1, r))

def qn(n, r):
    return math.sin(n * P / r) / math.sin(P / r)

print("=" * 78)
print("[A] D^2(r) = sum_{n=1}^{r-1} [n]^2   闭式 r/(2 sin^2(pi/r))")
print("=" * 78)
for r in range(3, 13):
    a = d2(r); b = r / (2 * math.sin(P / r) ** 2)
    tag = {2: "2", 4: "4", 12: "12"}.get(round(a), "")
    if abs(a - (5 + 5 ** 0.5)) < 1e-9: tag = "5+sqrt5"
    print(f"  r={r:>2}  k={r-2:>2}   D^2={a:>18.12f}   闭式差={a-b:>9.1e}  {tag}")
print(f"  D^2(5) - (5+sqrt5) = {d2(5)-(5+5**0.5):.3e}")

# ---------------------------------------------------------------- [B] 代数
ns = [1, 2, 3, 4]
d = {n: qn(n, 5) for n in ns}
D = math.sqrt(d2(5))

def fuse(a, b):
    lo = abs(a - b) + 1
    hi = min(a + b - 1, 2 * k5 + 3 - a - b)
    return [n for n in range(lo, hi + 1, 2)]

print()
print("=" * 78)
print("[B] r=5 (k=3) 的代数")
print("=" * 78)
print("  量子维数: " + "  ".join(f"j={(n-1)/2}: {d[n]:.9f}" for n in ns))
print(f"  d(1/2)=d(1)=phi={phi:.9f}  (偏差 {abs(d[2]-phi):.1e})")
print("  融合(截断):")
for a in ns:
    for b in ns:
        if a <= b:
            print(f"    n{a} x n{b} -> {fuse(a,b)}")
bad = [(a, b) for a in ns for b in ns if abs(d[a]*d[b] - sum(d[c] for c in fuse(a,b))) > 1e-9]
print(f"  Verlinde d_a d_b = sum N d_c : 违例 {len(bad)} 个")
print(f"  子范畴 {{j=0,j=1}} = {{n=1,n=3}}: n3 x n3 -> {fuse(3,3)}  (1x1 = 0 + 1) 维数 (1, phi) = Fibonacci")

S = [[math.sqrt(2.0/r5)*math.sin(P*a*b/r5) for b in ns] for a in ns]
e1 = max(abs(sum(S[i][m]*S[m][j] for m in range(4)) - (1.0 if i == j else 0.0)) for i in range(4) for j in range(4))
e2 = max(abs(S[0][j] - d[ns[j]]/D) for j in range(4))
print(f"  S 矩阵: max|S^2-I|={e1:.1e}   max|S_0j-d_j/D|={e2:.1e}   -> S 正确")
print(f"  S 的独立值: {S[0][0]:.9f} = sqrt(2/5)sin(pi/5),  {S[0][1]:.9f} = sqrt(2/5)sin(2pi/5)")
print(f"  S00/S01 = {S[0][0]/S[0][1]:.9f} = 1/phi ? {1/phi:.9f}")

print("  扭转 theta_j = exp(2 pi i h_j),  h_j = j(j+1)/5  [修正后]:")
for n in ns:
    j = (n-1)/2
    h = j*(j+1)/(k5+2)
    th = cmath.exp(2j*0 + 2*1j*h*P)     # 正确: exp(+2 pi i h)
    print(f"    j={j:>3}  h={h:.4f}={h*20:>4.0f}/20   theta={th.real:>+10.7f}{th.imag:>+10.7f}i  |theta|={abs(th):.12f}")
print(f"  Re(theta) 只有 1, cos(pi/5)=phi/2={math.cos(P/5):.9f}, cos(2pi/5)={math.cos(2*P/5):.9f}, 0")

# ------------------------------------------------------------- [C] 广义 q-6j
def q6j(j1, j2, j3, j4, j5, j6, r):
    def qf(n):
        n = int(round(n))
        if n < 0: return 0.0
        p = 1.0
        for m in range(1, n+1): p *= qn(m, r)
        return p
    def dl(a, b, c):
        return math.sqrt(qf(a+b-c)*qf(a+c-b)*qf(b+c-a)/qf(a+b+c+1))
    pref = dl(j1,j2,j3)*dl(j1,j5,j6)*dl(j4,j2,j6)*dl(j4,j5,j3)
    zmin = int(round(max(j1+j2+j3, j1+j5+j6, j4+j2+j6, j4+j5+j3)))
    zmax = int(round(min(j1+j2+j4+j5, j1+j3+j4+j6, j2+j3+j5+j6)))
    s = 0.0
    for z in range(zmin, zmax+1):
        num = ((-1)**z)*qf(z+1)
        den = (qf(z-j1-j2-j3)*qf(z-j1-j5-j6)*qf(z-j4-j2-j6)*qf(z-j4-j5-j3)
               *qf(j1+j2+j4+j5-z)*qf(j1+j3+j4+j6-z)*qf(j2+j3+j5+j6-z))
        if den == 0: continue
        s += num/den
    return pref*s

print()
print("=" * 78)
print("[C] 广义 q-6j: 先做正交性自检 (r=1e6, 即经典)")
print("=" * 78)
RINF = 1e6
tot = 0.0
for j6 in [0.0, 1.0, 2.0]:
    v = q6j(1,1,1,1,1,j6, RINF)
    tot += (2*j6+1)*v*v
    print(f"   {{1,1,1;1,1,{j6:.0f}}} = {v:>+16.12f}")
print(f"   正交性: sum (2j6+1){{6j}}^2 = {tot:.12f}   应为 1/(2*1+1) = {1/3:.12f}")
print(f"   偏差 = {tot-1/3:.2e}   -> {'实现正确' if abs(tot-1/3)<1e-8 else '实现有问题'}")

print()
print("   {1,1,1;1,1,1} 随 r:")
for rr in [5, 8, 10, 20, 50, 200, 2000, 100000]:
    v = q6j(1,1,1,1,1,1, rr)
    print(f"     r={rr:>6}  {{6j}}={v:>+16.12f}")
cl = q6j(1,1,1,1,1,1, 100000)
v5 = q6j(1,1,1,1,1,1, 5)
print(f"   经典 = {cl:.12f} = 1/6 ? {abs(cl-1/6):.2e}")
print(f"   r=5  = {v5:.12f}   1/phi^2 = {1/phi**2:.12f}   -(1/phi^2)? {abs(v5+1/phi**2):.2e}")
ratio = v5/cl
print(f"   比值 = {ratio:.12f}")
print(f"   3*sqrt5-9 = {3*5**0.5-9:.12f}   偏差 {abs(ratio-(3*5**0.5-9)):.2e}")
print(f"   |比值| = {abs(ratio):.9f}  -> 形变是 O(1)，不是小修正")
print(f"   注: n=3 落在截断边界 2k+3=9，故 r=5 是'最大形变'，不能当半经典对照")

# --------------------------------------------------------- [D] 无量纲化
print()
print("=" * 78)
print("[D] 同一个物理陈述的两个系数: SI  vs  无量纲")
print("=" * 78)
G_SI = 6.67430e-11
mp = 1.67262192369e-27
hbar = 1.054571817e-34
c = 299792458.0
J = 3.037e-5
dimless_G = G_SI*mp**2/(hbar*c)
print(f"  G_SI = {G_SI:.6e} m^3 kg^-1 s^-2")
print(f"  无量纲引力耦合 G m_p^2/(hbar c) = {dimless_G:.6e}")
print(f"  J^2 = {J**2:.6e}")
print(f"  SI 形式系数 (=他们要的数): G_SI/J^2*100 = {G_SI/J**2*100:.6f}")
print(f"  D^2(5) = 5+sqrt5 = {d2(5):.6f}   <- 与上面 4 位一致")
print(f"  无量纲形式系数: G m_p^2/(hbar c)/J^2 = {dimless_G/J**2:.6e}")
print(f"  两者差 = {(G_SI/J**2*100)/(dimless_G/J**2):.3e} 倍")
print(f"  => 5+sqrt5 只出现在 SI 那一格; 无量纲形式里它根本不出现")

# ------------------------------------------------------------- [E] Lambda
print()
print("=" * 78)
print("[E] Lambda 与 level r 的冲突")
print("=" * 78)
print("  3D Lambda>0: k = 1/(4 G sqrt(Lambda))  =>  Lambda = 1/(16 G^2 k^2),  k=r-2")
print("  4D 系数不同, 但 'Lambda ~ 1/(G^2 r^2)' 的标度不变")
LAM_OBS_PL = 2.888e-122     # Lambda * l_P^2, 观测 (Planck 单位)
print(f"  观测: Lambda * l_P^2 = {LAM_OBS_PL:.3e}")
print()
print("  读法 1 (SI 数值对应):  要 D^2 = 7.236 -> r=5  (k=3)")
L1 = 1/(16*3**2)
print(f"    Lambda*l_P^2 ~ 1/(16*3^2) = {L1:.3e}    比观测大 {L1/LAM_OBS_PL:.2e} 倍")
print()
print("  读法 2 (Planck 单位, G=1): 要 D^2 = 100/J^2 = {:.4e}".format(100/J**2))
target = 100/J**2
d2c = lambda x: x / (2.0 * math.sin(P / x) ** 2)   # 闭式, 连续可用
lo, hi = 3.0, 1e8
for _ in range(300):
    mid = (lo*hi)**0.5
    if d2c(mid) < target: lo = mid
    else: hi = mid
rstar = (lo+hi)/2
print(f"    D^2(r)=D^2* 的解 r* = {rstar:.4e}   (k = {rstar-2:.4e})")
L2 = 1/(16*(rstar-2)**2)
print(f"    Lambda*l_P^2 ~ 1/(16 k^2) = {L2:.3e}    比观测大 {L2/LAM_OBS_PL:.2e} 倍")
print()
print("  两种读法给出 r=5 与 r~1.3e4 两个不同答案")
print("  => 这条式子没有单位协变形式 (即 P1), 所以 5+sqrt5 无法被当作不变量 D^2(r) 定下来")
print()
print("  结论表:")
print(f"    {'要求':<28}{'r':>12}{'Lambda*l_P^2':>16}{'vs 观测':>14}")
print(f"    {'G 的数值 (SI)':<28}{'5':>12}{L1:>16.2e}{L1/LAM_OBS_PL:>14.1e}")
print(f"    {'G 的数值 (Planck)':<28}{rstar:>12.2e}{L2:>16.2e}{L2/LAM_OBS_PL:>14.1e}")
print(f"    {'暗能量 (观测)':<28}{'~3e61':>12}{LAM_OBS_PL:>16.2e}{1:>14.1f}")
print()
print("  即: 要让 G 对上, r 只能很小; 要让 Lambda 对上, r 必须 ~1e61.")
print("      同一个整数 r 不可能同时满足 -> G 与 Lambda 不能同源于 level.")
print()
