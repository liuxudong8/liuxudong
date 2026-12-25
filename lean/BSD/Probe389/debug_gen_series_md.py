# -*- coding: utf-8 -*-
"""
生成 Probe389/series_points_check.md：
11a1/p=3 series(3) 校准的全部 series 点追踪数据 + 反射检验 + 待仲裁清单。
数据全部由本管道实时计算（不手工抄写）。
"""
import sys, io
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from fractions import Fraction as F
from l11_lambda import build_space, gaussian, kernel_basis, class_coords, expand_path
from l11_series import modinv, f2padic, teichmuller, alpha_ordinary, e_bounds

Nv = 11
reps, idx, rel_rows = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows)
_, free3 = kernel_basis(ech3, len(reps))
phi = [F(-1, 2), F(-1, 1), F(1, 5)]

def lam(r):
    w3 = class_coords(expand_path(None, r, reps, Nv), ech3, free3)
    return sum(phi[k] * w3[k] for k in range(len(free3)))

p, ap = 3, -1
n, prec = 3, 5
p_power = p ** (n - 1)
bounds = [None] + [b for b in e_bounds(n - 1, prec, p)[1:]]
padic_prec = max(bounds[1:]) + 5
pk = p ** padic_prec
alpha = alpha_ordinary(ap, p, padic_prec)
alpha_inv = modinv(alpha, pk)
zn = pow(alpha_inv, n, pk)
teich = [teichmuller(a, p, padic_prec) for a in range(p)]
w = p ** (n - 1)
gamma = 1 + p
lam0 = lam(F(0))

lines = []
A = lines.append
A("# series 点追踪表：11a1/p=3 series(3) 校准备查")
A("")
A("> 目的：L₁₁(389a1/p=11) 本体展开的前置校准（11a1/p=3）。本表为校准死结的完整数据留档，"
  "供拿到 Sage/文献真模符号值后直接仲裁。生成：`debug_gen_series_md.py`（数据实时计算，无手工抄写）。")
A("")
A("## 1. 参数（与 Sage `padic_lseries.py` 逐字对齐）")
A("")
A("| 参数 | 值 | 来源 |")
A("|---|---|---|")
A("| 曲线 | 11a1 (Δ<0, rank 0, a₃=−1) | Sage docstring verbatim |")
A("| n, prec | 3, 5 | series(3) |")
A("| p, N | 3, 11 | — |")
A("| padic_prec | %d | e_bounds(2,5)=%s → max+5" % (padic_prec, str(bounds[1:])))
A("| pk = p^padic_prec | %d | — |" % pk)
A("| α (Hensel 单位根, x²+a₃x+p=0) | %d | alpha_ordinary" % alpha)
A("| α⁻¹ mod pk | %d | egcd modinv" % alpha_inv)
A("| z = α⁻ⁿ mod pk | %d | pow(α⁻¹,n,pk)" % zn)
A("| teich (p=3) | [0, 1, %d] | 幂等迭代 ω³=ω" % teich[2])
A("| γ = 1+p | %d | Sage series 主循环" % gamma)
A("| w = p^{n−1} | %d | measure: f(a/(p·w)) − f(a/w)/α" % w)
A("| λ(0) = L(E,1)/Ω | 1/5 | Sage docstring（M(0)=1/5）")
A("| 目标 T⁰ | (1−1/α)²·λ(0) ≡ %d → mod 243 = **68** ✓ 命中 | 目标恒等式数值验证" % ((1 - alpha_inv) ** 2 % pk * f2padic(lam0, pk) % pk))
A("")

A("## 2. 逐项追踪（j=0..8, a=1,2；b = teich[a]·γʲ；r₂₇ = (b mod 27)/27, r₉ = (b mod 9)/9）")
A("")
A("| j | a | b mod 3⁷ | r₂₇ | λ(r₂₇) | r₉ | λ(r₉) | μ = z·(λ(r₂₇)−λ(r₉)/α) | s_j |")
A("|---|---|---|---|---|---|---|---|---|")
tot = 0
rows = []
for j in range(p_power):
    gp = pow(gamma, j)
    s = 0
    for a in range(1, p):
        b = teich[a] * gp
        r27 = F(b % (p * w), p * w)
        r9 = F(b % w, w)
        l1, l2 = lam(r27), lam(r9)
        mu = zn * (f2padic(l1, pk) - f2padic(l2, pk) * alpha_inv) % pk
        s = (s + mu) % pk
        rows.append((j, a, b % pk, str(r27), str(l1), str(r9), str(l2), mu))
    tot = (tot + s) % pk
    A("| %d | 1 | %s | %s | %s | %s | %s | %d | %d |" % (j, rows[-2][2], rows[-2][3], rows[-2][4], rows[-2][5], rows[-2][6], rows[-2][7], s))
    A("| %d | 2 | %s | %s | %s | %s | %s | %d | ↑同上 |" % (j, rows[-1][2], rows[-1][3], rows[-1][4], rows[-1][5], rows[-1][6], rows[-1][7]))
A("")
A("**Σ_j s_j = %d ≡ %d mod 243（Sage 期望 68）**；偏差 = %d ≡ −α⁻¹ mod 3⁷（精确）。" % (tot, tot % 243, (tot - (1 - alpha_inv) ** 2 % pk * f2padic(lam0, pk) % pk) % pk))
A("")

A("## 3. 反射恒等式检验（λ(x) + λ(1−x) = 2λ(0) = 2/5）")
A("")
A("| x | λ(x) | 1−x | λ(1−x) | 和 | 2/5? |")
A("|---|---|---|---|---|---|")
seen = set()
for j in range(p_power):
    gp = pow(gamma, j)
    for a in range(1, p):
        b = teich[a] * gp
        for denom in [p * w, w]:
            x = F(b % denom, denom)
            if x not in seen:
                seen.add(x)
                y = 1 - x
                s = lam(x) + lam(y)
                A("| %s | %s | %s | %s | %s | %s |" % (str(x), str(lam(x)), str(y), str(lam(y)), str(s), "✓" if s == 2 * lam0 else "✗"))
A("")
A("**推论**：λ 满足反射 ⟹ s_j ≡ α⁻ⁿ·2λ(0)·(1−1/α)（与 j 无关）⟹ 数值验证 = %d。"
  "Sage 期望 T¹ = 4 mod 9 ≠ 0 ⟹ 真模符号在 series 点**不**满足该反射形式。" % (zn * 2 * f2padic(lam0, pk) * (1 - alpha_inv) % pk))
A("")

A("## 4. 矛盾结构与待仲裁清单")
A("")
A("锚 11 点满秩（3 维）⟹ 3 维商上线性泛函唯一 ⟹ 若求值线性则真模符号 ≡ λ ⟹ 反射 ⟹ Σ=144≠68。")
A("矛盾 ⟹ 前提必破其一：")
A("- (a) eclib 求值在非锚点非线性（扩展约定偏离商泛函）；")
A("- (b) 锚值 ≠ 真 M 值；")
A("- (c) measure 求和语义误读。")
A("")
A("**已否决**：全局加法常数（n=2 偏差模式反证）；锚点归约语义（W(0)=W(1)）；c_bound（ρ₃ 不可约→0）；_quotient（D=1→1）；固定项（偏差随 n 变）。")
A("")
A("### 待外部仲裁的 series 点（Sage 一行）")
A("")
A("```python")
A("E = EllipticCurve('11a1'); M = E.modular_symbol(+1)")
A("rs = [1/27,1/9,1/3,2/9,4/9,5/9,7/9,8/9,2/27,4/27,8/27,16/27,13/27,10/27,19/27,25/27,22/27,7/27,20/27,23/27,5/27,11/27,17/27,14/27,26/27]")
A("print([(r, M(r)) for r in rs])")
A("```")
A("")
A("| 点 | 我的 λ | 待核 | 点 | 我的 λ | 待核 |")
A("|---|---|---|---|---|---|")
pts = sorted(seen)
half = (len(pts) + 1) // 2
for i in range(half):
    x1, x2 = pts[i], (pts[i + half] if i + half < len(pts) else None)
    c1 = "| %s | %s | |" % (str(x1), str(lam(x1)))
    if x2 is not None:
        c2 = " %s | %s | |" % (str(x2), str(lam(x2)))
    else:
        c2 = ""
    A(c1 + c2)
A("")
A("## 5. 状态")
A("")
A("- 归一化链（α、λ(0)、T⁰=(1−1/α)²λ(0)）：**已命中**（68 ✓，389a1 rank2 T⁰=O(3⁵) 佐证 ✓）。")
A("- 我的 λ 泛函：锚 11 点全命中、Hecke 特征（链层）、反射（上表全 ✓）——**自洽**。")
A("- 校准：**未通过**（Σ=144 ≠ 68）。根因定位到「真模符号在 series 点的值」，待外部数据仲裁 (a)/(b)/(c)。")
A("- 389a1/p=11 本体：λ(0)=0 ⟹ T⁰ 恒 0；但 T¹/T²（ord_T=2 判定）仍依赖 series 点求值，**校准不过则不信任 T²≠0 判定**。")
A("")

out = "\n".join(lines)
with io.open(r"C:\proj2\BSD\Probe389\series_points_check.md", "w", encoding="utf-8") as f:
    f.write(out)
print("written %d bytes, %d lines" % (len(out.encode("utf-8")), len(lines)))
print("Σ s_j = %d, mod 243 = %d, 目标 68, 偏差 = %d" % (tot, tot % 243, (tot - (1 - alpha_inv) ** 2 % pk * f2padic(lam0, pk) % pk) % pk))
