# -*- coding: utf-8 -*-
"""
389a1 |Sel2| 三次域复算 — 第 2 阶段 (A): 类空间候选构造
============================================================
类空间 = {delta in A*/A*2 : N(delta) in Q*2},  A = Q[beta], G(x)=x^3+2x^2-8x+2
分解 (v4 已确认):
  P2 = (beta)  (2O_A = P2^3, e=3, f=1;  v_P2(beta)=1, v2(N)=f*v=1)
  389O_A = P^2 Q,  P=(389,beta-209), Q=(389,beta-358)  (Dedekind, 均 f=1)
候选生成元 (N 平方条件 + 模平方):
  - 2 分量: v_P2 须偶 => beta^2 (v=2, N=4)
  - 389 分量: v_P+v_Q 须偶 => 同时含 P 与 Q: gamma = gamma_P * gamma_Q (v_P=v_Q=1, N=389^2)
  - 单位: N=+1 单位模平方类 {1, u1, u2, u1*u2}
候选: delta = beta^{2a} * gamma^b * u,  a,b in {0,1}, u in 单位类
"""
from fractions import Fraction as Fr

def power_sums(a, b, c, N=14):
    s = {0: 3, 1: -a, 2: a*a - 2*b}
    for k in range(3, N+1):
        s[k] = -(a*s[k-1] + b*s[k-2] + c*s[k-3])
    return s
PS = power_sums(2, -8, 2)

def mul(p, q):
    c = [0]*5
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            c[i+j] += a*b
    c[2] += c[4]*12; c[1] += c[4]*(-18); c[0] += c[4]*4
    c[2] += c[3]*(-2); c[1] += c[3]*8;  c[0] += c[3]*(-2)
    return [c[0], c[1], c[2]]

def trace_exact(p):
    return Fr(3*p[0]) + Fr(p[1]*PS[1]) + Fr(p[2]*PS[2])

def norm_exact(p):
    x2 = mul(p, p); x3 = mul(x2, p)
    t1 = trace_exact(p); t2 = trace_exact(x2); t3 = trace_exact(x3)
    return (t1**3 - 3*t1*t2 + 2*t3) // 6

def is_square_rat(n):
    """n 为有理数且是平方"""
    num, den = n.numerator, n.denominator
    return n >= 0 and num >= 0 and int(num**0.5)**2 == num and int(den**0.5)**2 == den

# ---------- 1. 范数 ±389 的元素: gamma_P (在 P 侧), gamma_Q (在 Q 侧) ----------
print("== 搜索范数 ±389 的元素 ==")
found_P = []; found_Q = []
for a in range(-40, 41):
    for b in range(-40, 41):
        for c in range(-40, 41):
            if (a, b, c) == (0, 0, 0):
                continue
            N = norm_exact([a, b, c])
            if abs(N) == 389:
                sp209 = (a + b*209 + c*209**2) % 389   # beta -> 209 (P 侧)
                sp358 = (a + b*358 + c*358**2) % 389   # beta -> 358 (Q 侧)
                if sp209 == 0 and sp358 != 0:
                    found_P.append((a, b, c, N))
                elif sp358 == 0 and sp209 != 0:
                    found_Q.append((a, b, c, N))
print("gamma_P 候选 (beta->209 为 0):", found_P[:5])
print("gamma_Q 候选 (beta->358 为 0):", found_Q[:5])
assert found_P and found_Q
gp = found_P[0][:3]
gq = [c[:3] for c in found_Q if c[3] == 389][0]   # 取 N=+389 的 gamma_Q, 使 N(gamma_P*gamma_Q)=+389^2
print("取 gamma_P =", gp, " gamma_Q =", gq)

# 验证
for name, g, r in [("gamma_P", gp, 209), ("gamma_Q", gq, 358)]:
    N = norm_exact(g)
    sp = (g[0] + g[1]*r + g[2]*r**2) % 389
    print(f"  {name}: N = {N}, specialize(beta->{r}) = {sp} mod 389")

# ---------- 2. 单位类 (N=1, 模平方去重) ----------
print("\n== 单位平方类 ==")
# 已从 v4 找到的 N=+1 单位: u1 = (-7,2,1), u2 = (-3,10,4), u3 = (-5,10,-4)? N 需验
unit_cands = [(-7,2,1), (-3,10,4), (-15,-8,9), (4,2,-17), (-3,10,4)]
units_pos = []
for u in unit_cands:
    N = norm_exact(u)
    if N == 1:
        units_pos.append(u)
print("N=+1 单位:", units_pos)
u1, u2 = units_pos[0], units_pos[1]
u12 = mul(u1, u2)
print("u1 =", u1, " u2 =", u2, " u1*u2 =", u12, " N(u1*u2) =", norm_exact(u12))

# 模平方去重: 检查 u2 是否 = u1^k * (±1) 模平方 -> 用启发: 每类给一个代表
unit_classes = [tuple(x) for x in [u1, u2, u12]]
print("单位平方类代表:", unit_classes)

# ---------- 3. 候选构造 ----------
print("\n== 候选 delta = beta^{2a} * gamma^b * u ==")
beta2 = mul([0,1,0],[0,1,0])          # beta^2
gamma = mul(gp, gq)                    # gamma_P * gamma_Q, N = 389^2
print("beta^2 =", beta2, " N =", norm_exact(beta2))
print("gamma  =", gamma, " N =", norm_exact(gamma))

cands = []
cand_info = []
for a in range(2):
    for b in range(2):
        for ui, u in enumerate([(1,0,0)] + unit_classes):
            d = mul(mul(beta2 if a else [1,0,0], gamma if b else [1,0,0]), list(u))
            N = norm_exact(d)
            cands.append(tuple(d))
            cand_info.append((a, b, ui, N))
# 去重
seen = set(); uniq = []
for i, c in enumerate(cands):
    if c not in seen:
        seen.add(c)
        uniq.append((cand_info[i], c))
print(f"16 候选去重后 {len(uniq)} 个:")
for (a, b, ui, N), c in uniq:
    sq = is_square_rat(Fr(N, 1))
    print(f"  a={a} b={b} u#{ui}: delta={c}  N={N}  平方? {sq}")
    assert sq
print("\n候选全部满足 N(delta) ∈ Q*2 ✓")
