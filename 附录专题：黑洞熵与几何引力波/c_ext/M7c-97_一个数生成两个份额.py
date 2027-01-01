# -*- coding: utf-8 -*-
"""M7c-97: B 路线的结构——一个数生成两个份额，自由度 2 -> 1"""
import sympy as sp

s5 = sp.sqrt(5)
phi = (1 + s5) / 2          # 黄金比
phi_inv = 1 / phi           # = phi - 1

print("=" * 100)
print("A 段：三个恒等式（精确）")
print("=" * 100)
ids = [
    ("phi + 1/phi = sqrt5",        phi + phi_inv,            s5),
    ("1 + sqrt5 = 2phi",           1 + s5,                   2 * phi),
    ("1 + phi + 1/phi = 2phi",     1 + phi + phi_inv,        2 * phi),
    ("1/(2phi) = (sqrt5-1)/4",     1 / (2 * phi),            (s5 - 1) / 4),
    ("sqrt5/(1+sqrt5) = 1 - 1/(1+sqrt5)", s5 / (1 + s5),     1 - 1 / (1 + s5)),
]
for name, lhs, rhs in ids:
    d = sp.simplify(lhs - rhs)
    print(f"  {name:<38} 差 = {d}   {'OK' if d == 0 else 'FAIL'}")

print()
print("=" * 100)
print("B 段：一个数生成两个份额")
print("=" * 100)
Om_m = 1 / (1 + s5)
Om_L = s5 / (1 + s5)
print(f"  Omega_m = 1/(1+sqrt5) = {sp.nsimplify(Om_m)} = {float(Om_m):.12f}")
print(f"  Omega_L = sqrt5/(1+sqrt5) = {float(Om_L):.12f}")
print(f"  和 = {sp.simplify(Om_m + Om_L)} = {float(Om_m + Om_L):.12f}")
print()
print("  同一件事的三种写法：")
print(f"    Omega_m = 1/(2phi)      = {float(1/(2*phi)):.12f}")
print(f"    Omega_m = (sqrt5-1)/4   = {float((s5-1)/4):.12f}")
print(f"    Omega_m = 1/(phi+phi^-1+1) = {float(1/(phi+phi_inv+1)):.12f}")
print()
print("  ==> 和恒等于 1，是代数恒等（分子 1+sqrt5 = 分母 1+sqrt5），不是拟合")
print("  ==> 自由度：1 个数（Omega_m）决定两个份额")

print()
print("=" * 100)
print("C 段：与 LambdaCDM 的参数计数对比")
print("=" * 100)
print("  LambdaCDM：")
print("    Omega_m 独立参数、Omega_L 独立参数，平坦性 Omega_k=0 是额外约束")
print("    -> 自由度 2（+1 约束）")
print("  本框架：")
print("    Omega_m = 1/(2phi) 一个纯数生成；Omega_L = 1 - Omega_m 恒等")
print("    -> 自由度 1，无约束")
print("  ==> 自由度 2 -> 1")

print()
print("=" * 100)
print("D 段：可判关系——rho_Lambda/(M_P^2 H^2) 是纯数")
print("=" * 100)
rho_A = sp.Rational(1, 12)
rho_B = 3 * s5 / (8 * sp.pi * (1 + s5))
print(f"  rho_c = 3 M_P^2 H^2/(8pi)")
print(f"  A 路线: rho_Lambda/(M_P^2 H^2) = 1/12                 = {float(rho_A):.12f}")
print(f"  B 路线: rho_Lambda/(M_P^2 H^2) = 3sqrt5/(8pi(1+sqrt5)) = {float(rho_B):.12f}")
print()
print("  ==> 两条路线都把 rho_Lambda 锁到 H^2 上，不给自由参数")
print("  ==> 这是可判关系：给定 H0，rho_Lambda 被预言；LambdaCDM 里两者独立")

print()
print("=" * 100)
print("E 段：phi 的 3D 身份（十二面体顶点坐标的非零分量）")
print("=" * 100)
print("  十二面体顶点 (0, ±1/phi, ±phi) 及循环置换、(±1,±1,±1)")
print(f"    非零分量集合 = {{1/phi, 1, phi}} = {{{float(phi_inv):.6f}, 1, {float(phi):.6f}}}")
print(f"    三项和 = {float(phi_inv + 1 + phi):.6f} = 2phi = 1+sqrt5")
print()
print("  二十面体顶点 (0, ±1, ±phi) 及循环置换")
print(f"    非零分量集合 = {{1, phi}}")
print()
print("  ==> 十二面体坐标系的三个尺度恰是 1/phi, 1, phi（公比 phi 的等比数列）")
print("  ==> 其和 2phi 正是 Omega_m 的分母")
print()
print("  但须核：这个「和」有没有被结构选中？还是只是众多组合之一？")
combos = [
    ("1/phi + 1 + phi", phi_inv + 1 + phi),
    ("phi + 1/phi", phi_inv + phi),
    ("phi^2 + 1/phi", phi**2 + phi_inv),
    ("phi^2 + 1", phi**2 + 1),
    ("phi + 1", phi + 1),
    ("2phi", 2*phi),
]
for name, v in combos:
    print(f"    {name:<24} = {float(v):.10f}   {'= 2phi' if abs(float(v)-float(2*phi))<1e-12 else ''}")

print()
print("=" * 100)
print("F 段：与观测对比")
print("=" * 100)
obs_m, err_m = 0.3111, 0.0056
print(f"  预言 Omega_m = {float(Om_m):.6f}")
print(f"  观测 Omega_m = {obs_m} +- {err_m}  (Planck 2018)")
print(f"  偏差 = {(float(Om_m)-obs_m)/err_m:+.2f} sigma")
print()
print(f"  预言 Omega_L = {float(Om_L):.6f}")
obs_L, err_L = 0.6889, 0.0056
print(f"  观测 Omega_L = {obs_L} +- {err_L}")
print(f"  偏差 = {(float(Om_L)-obs_L)/err_L:+.2f} sigma")

print()
print("=" * 100)
print("G 段：三层账")
print("=" * 100)
print("  ① 本体论：自由度 2 -> 1，平坦性是代数恒等而非约束      【进展】")
print("  ② 数值：Omega_m 0.37σ，无新可观测量                  【无变化】")
print("  ③ 可判：rho_Lambda/(M_P^2 H^2) = 纯数，给定 H0 即预言  【有】")
print()
print("  未解：为什么是 phi？为什么分母用「三个尺度的和」而不是别的组合？")
print("        —— 本关只把 Omega_m 写成一个纯数 1/(2phi)，未解释为何是这个纯数")
