# -*- coding: utf-8 -*-
"""
决定性诊断: 11a1 锚点张成几维? 若 <3 维, 存在 φ 自由度 ψ (锚上为 0),
可拟合 Sage series 期望 (T0=68, T1=4, T2=7, ...) 反解真正的 λ 泛函.
若 =3 维, φ 唯一 → 144≠68 必来自求值层 bug.
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import (build_space, gaussian, kernel_basis, class_coords,
                        expand_path, reduce_v)
from l11_series import (egcd, modinv, f2padic, teichmuller, alpha_ordinary,
                        e_bounds)

# ---------- 1. 重建 11a1 无边界商 (3 维) ----------
Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
K = len(free3)
print("关系商 dim =", K, " free3 =", free3)

# ---------- 2. 锚点坐标矩阵 W (11 x 3) ----------
r_list = [F(1, i) for i in range(1, 12)]   # r=1, 1/2, ..., 1/11 (r=1 -> {∞,1})
W = [class_coords(expand_path(None, r, reps, Nv), ech3, free3) for r in r_list]
anchors_plus = [F(1,5), F(-4,5), F(-3,10), F(7,10), F(6,5), F(6,5),
                F(7,10), F(-3,10), F(-4,5), F(1,5), F(0)]
for i, r in enumerate(r_list):
    print("r=%-4s W=%s anchor=%s" % (str(r), [str(x) for x in W[i]], anchors_plus[i]))

# 秩诊断: 11x3 矩阵的列秩 (对 W 转置做高斯消元)
Wt = [[W[i][k] for i in range(len(W))] for k in range(K)]
echW = gaussian(Wt)
rank = len(echW)
print("\n锚点坐标矩阵秩 =", rank, " (需 3 才唯一确定 φ)")

# ---------- 3. 若秩 < 3: 求 ker ψ (锚上为 0 的非零泛函) ----------
if rank < K:
    # ker 泛函: 求 φ 使 W·φ = 0 (11 方程, K 未知). 对 W 消元找自由变量.
    ker_phi, _ = kernel_basis(gaussian([[W[i][k] for k in range(K)] for i in range(len(W))]), K)
    print("ker(锚上为0的泛函) 维数 =", len(ker_phi))
    for psi in ker_phi:
        print("  ψ =", [str(x) for x in psi])
        # 验证: 所有锚点值为 0
        ok = all(sum(psi[k] * W[i][k] for k in range(K)) == 0 for i in range(len(W)))
        print("  锚点全 0:", ok)

# ---------- 4. 基线 φ (历史拟合) 与 series 系数 ----------
def fit_anchor(anchor_vals, r_list):
    Wm = [class_coords(expand_path(None, r, reps, Nv), ech3, free3) for r in r_list]
    A = [[sum(Wm[i][k] * Wm[i][l] for i in range(len(r_list))) for l in range(K)] for k in range(K)]
    b = [sum(Wm[i][k] * anchor_vals[i] for i in range(len(r_list))) for k in range(K)]
    aug = [A[i] + [b[i]] for i in range(K)]
    echf = gaussian(aug)
    phi = [F(0)] * K
    for row in reversed(echf):
        p = next((c for c in range(K + 1) if row[c] != 0), None)
        if p is None or p == K:
            continue
        s = sum(row[j] * phi[j] for j in range(p + 1, K))
        phi[p] = (row[K] - s) / row[p]
    return phi

phi0 = fit_anchor(anchors_plus, r_list)
print("\n基线 φ⁺ =", [str(x) for x in phi0])
resid = [anchors_plus[i] - sum(phi0[k] * W[i][k] for k in range(K)) for i in range(len(W))]
print("锚残差 =", [str(x) for x in resid])

# ---------- 5. series 系数作为 φ 的线性函数 ----------
p, ap, real_components = 3, -1, 1
n, prec, eta = 3, 5, 0
p_power = p ** (n - 1)
gamma = 1 + p
bounds = [None] + [b for b in e_bounds(n - 1, prec, p)[1:]]   # c_bound=0
padic_prec = max(bounds[1:]) + 5
pk = p ** padic_prec
res_series_prec = min(p_power, prec)
alpha = alpha_ordinary(ap, p, padic_prec)
alpha_inv = modinv(alpha, pk)
zn = pow(alpha_inv, n, pk)
teich = [teichmuller(a, p, padic_prec) for a in range(p)]
w = p ** (n - 1)

# 对任意 φ: s_j(φ) = Σ_a zn·(λ(b/(p·w)) − λ(b/w)/α) mod pk;  λ(r) = Σ φ_k·w3_k(r)
# λ 线性于 φ ⟹ s_j 线性 ⟹ 系数 T_l 线性.  构造线性形式: T_l = Σ_j s_j·C(j,l).

def w3_of(r):
    return class_coords(expand_path(None, r, reps, Nv), ech3, free3)

def s_j_linear(j, gamma_power):
    """返回 s_j 的线性形式系数 (K 维向量): s_j = Σ_k coef[k]·φ_k (mod pk 意义下精确)."""
    coef = [F(0)] * K
    for a in range(1, p):
        b = teich[a] * gamma_power
        for lbl, denom in (("p*w", p * w), ("w", w)):
            rb = F(b % denom, denom)     # 归约求值 (Sage 平移不变语义)
            w3 = w3_of(rb)
            # 贡献到 λ 值: λ(rb) = Σ_k φ_k w3[k]
            pass
        # l1 = λ(b/(p·w)), l2 = λ(b/w);  mu = zn·(l1 − l2/α)
        # 线性形式: 对每个 φ_k, 系数 = zn·(w3p[k] − w3w[k]·α_inv)  (模 pk)
        w3p = w3_of(F(b % (p * w), p * w))
        w3w = w3_of(F(b % w, w))
        for k in range(K):
            coef[k] += F(zn * (w3p[k].numerator * modinv(w3p[k].denominator % pk, pk) -
                               w3w[k].numerator * modinv(w3w[k].denominator % pk, pk) * alpha_inv) % pk, 1)
    return coef

def T_l_linear(l):
    """T_l(φ) 的线性形式 (K 维)."""
    coef = [F(0)] * K
    gamma_power = 1
    # (1+T)^j 的 T^l 系数 = C(j, l)
    for j in range(p_power):
        sjc = s_j_linear(j, gamma_power)
        cjl = F(1)
        for t in range(1, l + 1):
            cjl = cjl * F(j - t + 1, t)
        for k in range(K):
            coef[k] += sjc[k] * cjl
        gamma_power *= gamma
    return coef

print("\n--- series 系数作为 φ 的线性形式 (模 3^%d) ---" % padic_prec)
for l in range(res_series_prec):
    cf = T_l_linear(l)
    print("T^%d 线性形式: %s" % (l, [str(x) for x in cf]))
    # 基线值
    val = sum(cf[k] * phi0[k] for k in range(K))
    bd = padic_prec - 2 if l == 0 else bounds[l]
    print("   基线 φ⁺ 值 = %s  (mod 3^%d → %s)" % (str(val), bd, str(val.numerator % (p ** bd) * modinv(val.denominator % (p ** bd), p ** bd) % (p ** bd))))

# ---------- 6. 拟合: 求 φ = φ0 + Σ c_i ψ_i 使 T_l 匹配 Sage ----------
Sage_T = [68, 4, 7, 0, 0]   # T0..T4: O(3)*T^3 → 0 mod 3, O(3)*T^4 → 0 mod 3
# 精度: T0 mod 3^5, T1/T2 mod 3^2, T3/T4 mod 3^1
mods = [p ** 5, p ** 2, p ** 2, p, p]

if rank < K:
    ker_list, _ = kernel_basis(gaussian([[W[i][k] for k in range(K)] for i in range(len(W))]), K)
    print("\n--- 用 ker 自由度拟合 Sage 期望 ---")
    # 未知数: c_1..c_r (r = K − rank); 方程: T_l(φ0 + Σ c ψ) ≡ Sage_T[l] mod mods[l]
    # 线性方程组: Σ c_i (T_l·ψ_i) ≡ Sage_T[l] − T_l(φ0)  (mod mods[l])
    r = len(ker_list)
    # 构建模方程组 (用 CRT 思想: 解在 Z 中, 但只需模 pk 一致; 先解 Z 方程组, 再取模)
    # 用精确线性代数: 方程数 = res_series_prec, 未知数 = r
    A = [[sum(T_l_linear(l)[k] * ker_list[i][k] for k in range(K)) for i in range(r)] for l in range(res_series_prec)]
    bvec = [Sage_T[l] - sum(T_l_linear(l)[k] * phi0[k] for k in range(K)) for l in range(res_series_prec)]
    print("方程组 A (5x%d):" % r)
    for l in range(res_series_prec):
        print("  row%d: %s  target=%s (mod %s)" % (l, [str(x) for x in A[l]], str(bvec[l]), mods[l]))
    # 解最小二乘/精确 (5 方程 r 未知): 用前 r 个独立方程 (行消元)
    if r == 1:
        # 单个自由度: 找使 T0 匹配的 c (T0 mod 3^5)
        a0 = A[0][0]
        b0 = bvec[0]
        # a0·c ≡ b0 (mod 3^5): 若 a0 可逆
        g, x, _ = egcd(a0.numerator, p ** 5) if a0.denominator == 1 else (None, None, None)
        print("  a0 =", a0, " b0 =", b0)
        if a0.denominator == 1 and g == 1:
            c = (x * b0.numerator) % (p ** 5)
            print("  c (使 T0 ≡ 68 mod 243) =", c)
            phi_new = [phi0[k] + c * ker_list[0][k] for k in range(K)]
            print("  φ_new =", [str(x) for x in phi_new])
            # 检查全部系数
            for l in range(res_series_prec):
                val = sum(T_l_linear(l)[k] * phi_new[k] for k in range(K))
                vmod = val.numerator % mods[l] * modinv(val.denominator % mods[l], mods[l]) % mods[l] if val.denominator % mods[l] != 0 else None
                print("    T^%d: 新值 mod %d = %s  (Sage 期望 %s)" % (l, mods[l], vmod, Sage_T[l]))
        else:
            print("  a0 不可逆或非整数 → 需要模方程组求解")
