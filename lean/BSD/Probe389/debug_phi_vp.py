"""验证 N=11: fit 出的 λ⁺ 泛函 φ⁺ (free3 基坐标) 与核特征向量 v+ 的关系.
若 φ⁺ 的核部分 = v+ 的 free3 坐标 (坐标内积对偶), 则 389 侧 φ⁺ = v+_389 的 free3 坐标 + 归一化.
"""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from l11_lambda import (F, build_space, gaussian, kernel_basis, matvec, matmul,
                        sigma_matrix, hecke_matrix, restrict_to, class_coords,
                        expand_path)

Nv = 11
A_P = {2: -2, 3: -1}
reps, idx, rel_rows = build_space(Nv, include_boundary=True)
n = len(reps)
ech = gaussian(rel_rows)
ker, free = kernel_basis(ech, n)
d = len(ker)
reps3, idx3, rel_rows3 = build_space(Nv, include_boundary=False)
ech3 = gaussian(rel_rows3)
_, free3 = kernel_basis(ech3, n)
d3 = len(free3)

T = {p: restrict_to(hecke_matrix(p, reps, Nv), ker) for p in A_P}
rows = []
for p, a in A_P.items():
    M = [[T[p][i][j] - (F(a) if i == j else F(0)) for j in range(d)] for i in range(d)]
    rows.extend(M)
ck, _ = kernel_basis(gaussian(rows), d)
dk = len(ck)
ckT = [[ck[i][j] for i in range(dk)] for j in range(d)]

S = sigma_matrix(reps, Nv)
Sk = [[matvec(S, ker[j])[f] for f in free] for j in range(d)]
Sk = [[Sk[j][i] for j in range(d)] for i in range(d)]
Gk = matmul(ck, ckT)
augk = [[F(0)] * (2 * dk) for _ in range(dk)]
for i in range(dk):
    for j in range(dk):
        augk[i][j] = Gk[i][j]
    augk[i][dk + i] = F(1)
Gkinv = [[gaussian(augk)[i][dk + j] for j in range(dk)] for i in range(dk)]
Sck = matmul(Gkinv, matmul(ck, matmul(Sk, ckT)))

def eigvec(Mm, val):
    Mmv = [[Mm[i][j] - (F(val) if i == j else F(0)) for j in range(dk)] for i in range(dk)]
    vv, _ = kernel_basis(gaussian(Mmv), dk)
    return vv

vp = eigvec(Sck, +1)[0]
vm = eigvec(Sck, -1)[0]

def to_v12(alpha_ck):
    wd = matvec(ckT, alpha_ck)
    v12 = [F(0)] * n
    for i in range(d):
        for j in range(n):
            v12[j] += ker[i][j] * wd[i]
    return v12

Vp12 = to_v12(vp)
Vm12 = to_v12(vm)

# v+/v− 的 free3 坐标
vp_f3 = class_coords(Vp12, ech3, free3)
vm_f3 = class_coords(Vm12, ech3, free3)
print("v+ free3 坐标:", vp_f3)
print("v− free3 坐标:", vm_f3)

# fit 出的泛函 (锚反推)
phi_p = [F(-1, 2), F(-1, 1), F(1, 5)]
phi_m = [F(-1, 2), F(0, 1), F(0, 1)]

# 关系: φ⁺ 与 v+_f3 成比例? (核部分 + 边界部分)
print("\nφ⁺ =", phi_p, "  v+_f3 =", vp_f3)
# φ⁺ 是否 = c·v+_f3?
cs = []
for k in range(3):
    if vp_f3[k] != 0:
        cs.append(phi_p[k] / vp_f3[k])
print("比例 c (φ⁺/v+_f3, 非零分量):", cs, " 全部相等:", len(set(cs)) == 1)

# φ⁻ vs v−_f3
print("φ⁻ =", phi_m, "  v−_f3 =", vm_f3)
cs2 = []
for k in range(3):
    if vm_f3[k] != 0:
        cs2.append(phi_m[k] / vm_f3[k])
print("比例 c (φ⁻/v−_f3):", cs2, " 全部相等:", len(set(cs2)) == 1)

# φ⁺ 的核限制 = 与 V+ 的点积 (free3 坐标内积) 应有特征值性质?
# λ⁺ 泛函在核上: φ⁺(V+) 与 φ⁺(V−) = 0 (已知), 检验 φ⁺(V+) ≠ 0
val_p = sum(phi_p[k] * vp_f3[k] for k in range(3))
val_pm = sum(phi_p[k] * vm_f3[k] for k in range(3))
print("\nφ⁺(V+) =", val_p, "  φ⁺(V−) =", val_pm)
val_m = sum(phi_m[k] * vm_f3[k] for k in range(3))
val_mp = sum(phi_m[k] * vp_f3[k] for k in range(3))
print("φ⁻(V−) =", val_m, "  φ⁻(V+) =", val_mp)
