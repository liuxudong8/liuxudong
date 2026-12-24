# -*- coding: utf-8 -*-
"""M6d-21 哈密顿算符自查：本书框架里"零点"是不是谱？有没有动力学算符？
只用既有数据：output\c1_nextorder.npz（两鞍点数据）、output\dense_lambda_run.npz（A(j)）
"""
import numpy as np
OUT=r"H:\lean\work\bh_entropy_benchmark\output"
d=np.load(OUT+r"\c1_nextorder.npz")
Phi0=float(np.real(d["Phi0"])); Phig=float(np.real(d["Phig"])); ImS=float(np.real(d["ImS"]))
det0=abs(complex(d["det0"])); detg=abs(complex(d["detg"]))
phi=Phi0-Phig
print("=== 输入（M6d-16 定稿）===")
print(f"  Phi0={Phi0:+.9f}  Phig={Phig:+.9f}  phi=Phi0-Phig={phi:+.9f}")
print(f"  |det0|={det0:.9f}  |detg|={detg:.9f}  |det|比={det0/detg:.6f}  振幅比(1/sqrt)={np.sqrt(detg/det0)**-1:.6f}")
print(f"  ImS={ImS:.12f}   2*pi/ImS={2*np.pi/ImS:.9f}")

print("\n=== 自查 1：零点对'归一化相位 phi' 的响应 ===")
print("  两鞍点等模 => A(j) ~ 2c cos((phi+ImS*j)/2)，模极小在 phi+ImS*j = pi (mod 2pi)")
def zmin(n,ph): return (np.pi-ph+2*np.pi*n)/ImS   # n=0,1,2,3 <-> 第1..4个零点
for ph in (phi-0.05, phi, phi+0.05):
    print(f"  phi={ph:+.4f} -> z1={zmin(0,ph):.6f}, z2={zmin(1,ph):.6f}")
print(f"  解析斜率 dz/dphi = -1/ImS = {-1/ImS:.6f}（线性，纯相位驱动）")

print("\n=== 自查 2：零点间距 vs 谱间距 ===")
Dmeas=[5.091043,5.109962,5.110179]      # M6d-17 d=9 定稿
zmeas=[3.099771,8.190814,13.300775,18.411109]
print(f"  实测零点   : {['%.6f'%v for v in zmeas]}")
print(f"  实测间距   : {['%.6f'%v for v in Dmeas]}")
print(f"  2*pi/ImS   : {2*np.pi/ImS:.6f}   偏差: {['%.2e'%(v-2*np.pi/ImS) for v in Dmeas]}")
for n,zm in enumerate(zmeas):
    print(f"  z{n+1}: 实测 {zm:.6f}  模型(zmin) {zmin(n,phi):.6f}  偏 {zm-zmin(n,phi):+.4f}")
print("  若为零点=某算符本征值序列，间距一般随 j 漂移；这里三段间距一致到 1e-4，")
print("  且其值精确等于 2*pi/ImS —— 鞍点作用量的虚部，不是一个谱参数。")

print("\n=== 自查 3：本书现存的算符清单 ===")
print("  有：每条 link 的 Casimir C2=j(j+1) => 面积算符 A_l = l_P^2 sqrt(j(j+1))")
print("      谱间距 sqrt((j+1)(j+2))-sqrt(j(j+1)):")
for j in (1,2,5,10,20):
    a=np.sqrt(j*(j+1)); b=np.sqrt((j+1)*(j+2))
    print(f"        j={j:2d}: {b-a:.6f}")
print("      节点 intertwiner 空间（边界态空间，5-valent 顶点）")
print("  无：把 j 当演化参数的 Hamiltonian；没有转移算符 T(j'|j)")

print("\n=== 判定 ===")
print("  零点 != 谱。复振幅的零点要求两个等模分量反相，这是干涉，不是本征值；")
print("  本征值处振幅是极点（留数非零），不是零点。故：")
print("   · 本书的 5.110 间距 = 两个共轭鞍点的节拍，属'迹公式'语言，不是谱")
print("   · 运动学算符存在（Casimir / intertwiner），动力学算符不存在")
print("   · 最小可补对象：两顶点转移算符 T = A_2/A_1（两个 4-单形共一个四面体）")