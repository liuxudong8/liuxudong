# -*- coding: utf-8 -*-
"""
M6d-5 / T1 :  q-形变 (level r) 与 sqrt(5) / Lambda 的归属判定
============================================================
T1 要回答两件事:
  Q1  sqrt5 到底站在哪一格 (归一化? 相位? 几何?)
  Q2  Lambda 能不能以"连续小参数"的方式进入这套框架

做法 (全部不依赖 sympy, 只用 math):
  1) D^2(r) = sum_{n=1}^{r-1} [n]^2  与闭式 r/(2 sin^2(pi/r)) 对照  -> r=5 精确 = 5+sqrt5
  2) r=5 的量子维数 d_j = [2j+1], 融合规则 (截断), Verlinde 校验
  3) r=5 的 S 矩阵 (modular), 校验 S^2 = C, S_{0j} = d_j/D
  4) r=5 的拓扑自旋 h_j = j(j+1)/(k+2), 扭转 theta_j = exp(2 pi i h_j)
  5) q-6j {1,1,1;1,1,1} 在 r=5 (正则四面体配置) 与经典 (r->inf) 之比
     -> 看 sqrt5 落在模长还是相位
  6) Lambda 的量纲/标度论证数值化: Lambda*V ~ j^4 vs S ~ j
"""
import math, cmath

P = math.pi

# ---------------------------------------------------------------- 1) D^2(r)
def d2_num(r):
    th = P / r
    st = math.sin(th)
    return sum((math.sin(n * th) / st) ** 2 for n in range(1, r))

def d2_closed(r):
    return r / (2.0 * math.sin(P / r) ** 2)

phi = (1 + 5 ** 0.5) / 2
print("=" * 74)
print("[1] 总量子维数平方 D^2(r) = sum [n]^2   vs   r/(2 sin^2(pi/r))")
print("=" * 74)
print(f"{'r':>3} {'k=r-2':>6} {'D^2 (求和)':>18} {'闭式':>18} {'差':>10}  代数识别")
for r in range(3, 13):
    a, b = d2_num(r), d2_closed(r)
    tag = ""
    if abs(a - 2) < 1e-9: tag = "2"
    elif abs(a - 4) < 1e-9: tag = "4"
    elif abs(a - (5 + 5 ** 0.5)) < 1e-9: tag = "5+sqrt5  <==="
    elif abs(a - 12) < 1e-9: tag = "12"
    elif abs(a - 9) < 1e-9: tag = "9"
    print(f"{r:>3} {r-2:>6} {a:>18.12f} {b:>18.12f} {a-b:>10.2e}  {tag}")

print()
print(f"  5+sqrt5 = {5+5**0.5:.15f}")
print(f"  D^2(5)  = {d2_num(5):.15f}")
print(f"  差      = {d2_num(5)-(5+5**0.5):.3e}")
print(f"  精确: sin^2(pi/5)=(5-sqrt5)/8 -> 5/(2 sin^2)=20/(5-sqrt5)=20(5+sqrt5)/20=5+sqrt5")
print(f"  r=5 是最小的 r 使 D^2 落在 Q(sqrt5) 上 (r=3,4 落在 Q; r=6 落在 Q(sqrt3))")

# ---------------------------------------------------- 2) r=5 量子维数与融合
r = 5
k = r - 2
qn = lambda n: math.sin(n * P / r) / math.sin(P / r)

ns = list(range(1, k + 2))          # n = 2j+1 = 1..4
js = [(n - 1) / 2 for n in ns]
d = {n: qn(n) for n in ns}
print()
print("=" * 74)
print(f"[2] r=5 (k={k}) 量子维数 d_j = [2j+1]")
print("=" * 74)
for n in ns:
    print(f"  j={js[ns.index(n)]:>4}  n={n}  d_j = {d[n]:>14.12f}")
print(f"  d(1/2)=phi=(1+sqrt5)/2 = {phi:.12f}   -> {abs(d[2]-phi):.2e}")
print(f"  d(1)  =phi               = {phi:.12f}   -> {abs(d[3]-phi):.2e}")

def fuse(a, b):
    """截断 SU(2)_k 融合: n 取值范围 max(1,|a-b|+1) .. min(a+b-1, 2k+3-a-b)"""
    lo = abs(a - b) + 1
    hi = min(a + b - 1, 2 * k + 3 - a - b)
    return [n for n in range(lo, hi + 1, 2)]

print()
print("  融合规则 (n 记法):")
for a in ns:
    for b in ns:
        if a <= b:
            print(f"    n={a} (x) n={b} -> {fuse(a,b)}")

print()
print("  Verlinde 校验  d_a d_b = sum_c N^c_ab d_c :")
ok = True
for a in ns:
    for b in ns:
        lhs = d[a] * d[b]
        rhs = sum(d[c] for c in fuse(a, b))
        if abs(lhs - rhs) > 1e-9:
            ok = False
            print(f"    FAIL a={a} b={b}: {lhs} vs {rhs}")
print(f"    全部通过: {ok}")

print()
print("  子范畴 {0,1} (即 n=1,3) 是否闭合:")
f13 = fuse(1, 3)
print(f"    n=1 (x) n=1 -> {fuse(1,1)}   (j=1/2 的融合)")

# ------------------------------------------------------------- 3) S 矩阵
D = math.sqrt(d2_num(5))
print()
print("=" * 74)
print(f"[3] r=5 S 矩阵  S_ij = sqrt(2/r) sin(pi n_i n_j / r),  D = sqrt(D^2) = {D:.12f}")
print("=" * 74)
S = [[math.sqrt(2.0 / r) * math.sin(P * a * b / r) for b in ns] for a in ns]
for i, a in enumerate(ns):
    print("   " + "  ".join(f"{S[i][j]:>+12.9f}" for j in range(len(ns))))

# S^2 = C (charge conj = identity here, since all j self-conj)
S2 = [[sum(S[i][m] * S[m][j] for m in range(len(ns))) for j in range(len(ns))] for i in range(len(ns))]
err = max(abs(S2[i][j] - (1.0 if i == j else 0.0)) for i in range(len(ns)) for j in range(len(ns)))
print(f"   max|S^2 - I| = {err:.2e}")

err2 = max(abs(S[0][j] - d[ns[j]] / D) for j in range(len(ns)))
print(f"   max|S_0j - d_j/D| = {err2:.2e}")
print(f"   注: 若 S^2=C 且 S_0j=d_j/D 成立, S 矩阵正确")

# ------------------------------------------------------- 4) 拓扑自旋/扭转
print()
print("=" * 74)
print("[4] r=5 拓扑自旋 h_j = j(j+1)/(k+2),  theta_j = exp(2 pi i h_j)")
print("=" * 74)
for n in ns:
    j = (n - 1) / 2
    h = j * (j + 1) / (k + 2)
    th = cmath.exp(2j * P * 1j * h)
    print(f"  j={j:>4}  h={h:>10.6f} = {h*20:>6.4f}/20   theta={th.real:>+10.7f}{th.imag:>+11.7f}i  |theta|={abs(th):.12f}")
print(f"  非平凡扭转全是 20 次单位根  -> arg(theta) 取值为 pi/5 的有理倍数")
print(f"  cos(3pi/10)=1/(2phi)={math.cos(3*P/10):.12f}  vs 1/(2phi)={1/(2*phi):.12f}")

# ---------------------------------------------- 5) q-6j 正则配置 r=5 vs 经典
def q6j_111(rr):
    """{1,1,1;1,1,1}_q, q=exp(i pi/rr).  rr->inf 即经典 Racah 公式。"""
    def qfn(n):
        if n < 0: return 0.0
        p = 1.0
        st = math.sin(P / rr)
        for m in range(1, n + 1):
            p *= math.sin(m * P / rr) / st
        return p
    j = 1.0
    def dl(a, b, c):
        return math.sqrt(qfn(int(round(a+b-c))) * qfn(int(round(a+c-b)))
                         * qfn(int(round(b+c-a))) / qfn(int(round(a+b+c+1))))
    pref = dl(j,j,j) ** 4
    zmin = int(round(max(3*j, 3*j)))
    zmax = int(round(min(4*j, 4*j)))
    s = 0.0
    for z in range(zmin, zmax + 1):
        num = ((-1) ** z) * qfn(z + 1)
        den = (qfn(int(round(z - 3*j))) ** 4) * (qfn(int(round(4*j - z))) ** 3)
        s += num / den
    return pref * s

print()
print("=" * 74)
print("[5] q-6j {1,1,1;1,1,1}:  正则四面体配置,  r=5 (5次单位根) vs 经典 (r->inf)")
print("=" * 74)
vals = {}
for rr in [5, 10, 20, 50, 200, 2000, 200000]:
    v = q6j_111(rr)
    vals[rr] = v
    print(f"  r={rr:>7}   {{6j}} = {v.real:>+16.12f} {v.imag:>+14.2e}i")

cl = vals[200000]
print(f"\n  经典值 (r->inf) = {cl:.12f}")
print(f"  经典 |6j|       = {abs(cl):.12f}")
print(f"  经典 1/|6j|^2   = {1/abs(cl)**2:.9f}   (应 ~ 12*V_tet, V_tet=sqrt2/12)")
print(f"     12*sqrt(2)/12 = sqrt2 = {2**0.5:.9f}")

v5 = vals[5]
print(f"\n  r=5 值 = {v5:.12f}")
print(f"  比值 q5/classical = {v5/cl:.12f}")
print(f"  |比值|            = {abs(v5/cl):.12f}")
print(f"  arg(比值)/pi      = {cmath.phase(v5/cl)/P:.12f}")
print(f"  phi = {phi:.12f}")
print(f"  |比值| 对 1/phi, phi, 1/phi^2, phi^2 的距离:")
for name, t in [("1/phi", 1/phi), ("phi", phi), ("1/phi^2", 1/phi**2), ("phi^2", phi**2), ("1", 1.0)]:
    print(f"     {name:<7} {t:.12f}   差 {abs(abs(v5/cl)-t):.3e}")

# --------------------------------------------------- 6) Lambda 的标度论证
print()
print("=" * 74)
print("[6] Lambda 能否作为连续小参数进入: 标度比较")
print("=" * 74)
print("  相位 = exp(i j S)。两项:")
print("    EH 项:  j * sum_f A_f theta_f   ~ O(j)        (A_f ~ j^2? 见下)")
print("    Lambda 项: Lambda * sum_sigma V_sigma ~ Lambda * j^4")
print("  Regge: A_f ~ j^2, theta ~ O(1) -> sum A theta ~ 15 j^2. 与 15j 的 S=2W 一致到")
print("         |S| ~ O(j) 是因为 15j 的 S 是'角度和'(len 归一), 面积已吸收进 [2j+1]")
print("  关键: Lambda*V/(j) ~ Lambda*j^3 -> j 增大时 Lambda 项压过一切")
print("  数值 (Lambda 固定=1 作无量纲演示):")
for j in [1, 5, 10, 20, 50, 100]:
    print(f"    j={j:>4}:  O(j) 项 = {j:>6.1f}   Lambda*V/j^3 前因子 = {j**3:>10.0f}  比值 = {j**3/j:>10.1f}")
print("  结论: 不存在'小的 Lambda 修正'; 要么 Lambda=0, 要么它不是微扰参数。")

print()
print("=" * 74)
print("  若 G = D^2(r) * J^2 / 100  (r 整数), 则 G 只能取离散集:")
print("=" * 74)
J = 3.037e-5
for rr in range(3, 9):
    g = d2_num(rr) * J ** 2 / 100
    print(f"    r={rr}:  D^2={d2_num(rr):>12.8f}   G_pred={g:.6e}   "
          f"{'  <== 匹配 CODATA 6.67430e-11' if abs(g-6.6743e-11)/6.6743e-11 < 0.01 else ''}")
print(f"    CODATA G = 6.67430e-11")
print()
