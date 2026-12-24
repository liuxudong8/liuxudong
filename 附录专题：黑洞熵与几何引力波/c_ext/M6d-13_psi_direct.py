# -*- coding: utf-8 -*-
"""M6d-13：psi 的正面计算。
结论路径：arg A(j) = j*arg A(1)（实测起伏 2.6e-14）=> psi 就是 A(1) 的相位。
故只需把 A(1) 逐项算清：psi 从哪一项、哪个节点的相位来。
"""
import numpy as np, importlib.util, os, itertools
HERE = r"H:\lean\work\bh_entropy_benchmark"

def load(name, fn):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, fn))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

cv  = load("cv", "coherent_vertex.py")
eng = load("eng", "wigxjpf_engine.py")
ci  = cv.ci; geom = cv.geom; fj = cv.fj
pts = geom.regular_4simplex(1.0)

j = 1
print("="*78); print("[1] j=1 各节点的系数 c(k)（k=0,1,2）")
coeffs_all, ks_all = {}, {}
for a in range(5):
    normals = cv.node_face_normals(pts, a)
    others = [b for b in range(5) if b != a]
    n_list = [ci.vec_to_angles(normals[b]) for b in others]
    co = ci.analytic_coefficients([j]*4, n_list)
    coeffs_all[a] = co
    ks_all[a] = [k for k in co if abs(co[k]) > 1e-12]
    print(f"  node {a}: alpha={[round(x[0],6) for x in n_list]}  beta={[round(x[1],6) for x in n_list]}")
    for k in ks_all[a]:
        v = co[k]
        print(f"     k={k:4.1f} |c|={abs(v):.9f} arg={np.angle(v):+10.7f}  Re={v.real:+.9f} Im={v.imag:+.3e}")

print("\n"+"="*78); print("[2] 全部 combo 的贡献（按 |贡献| 降序，前 12）")
terms = []
for combo in itertools.product(*[ks_all[a] for a in range(5)]):
    nk = {a+1: combo[a] for a in range(5)}
    edge = {e: j for e in fj.EDGES}
    cp = np.prod([coeffs_all[a][combo[a]] for a in range(5)])
    n15 = eng.n15(edge, nk)
    terms.append((abs(cp*n15), combo, cp, n15, cp*n15))
terms.sort(key=lambda t: -t[0])
print("   #  combo(k0..k4)        prod c (Re,Im)              15j_N       贡献")
for i, (m, cb, cp, n15, c) in enumerate(terms[:12]):
    print(f"  {i:2d}  {str(cb):18s} {cp.real:+.6e}{cp.imag:+.2e}i {n15:+.6e} {c.real:+.6e}{c.imag:+.2e}i")
tot = sum(t[4] for t in terms)
print(f"\n  合计 A(1) = {tot.real:+.9e} {tot.imag:+.9e} i   arg = {np.angle(tot):+.12f}")
print(f"  psi 实测 = +0.043454180753   差 = {np.angle(tot)-0.04345418075273:+.2e}")
print(f"  Im/Re = {tot.imag/tot.real:+.9f}  tan(psi) = {np.tan(np.angle(tot)):+.9f}")

print("\n[3] 虚部来自谁：把贡献按 |Im| 排序（前 8）")
for i, (m, cb, cp, n15, c) in enumerate(sorted(terms, key=lambda t: -abs(t[4].imag))[:8]):
    print(f"  {i:2d}  {str(cb):18s} 贡献 Im={c.imag:+.4e}  Re={c.real:+.4e}")
print(f"\n  总虚部 = {tot.imag:+.6e} ; 总实部 = {tot.real:+.6e}")

print("\n[4] 单个节点的相位是否也是 j-线性的？(node 0 的主项)")
for jj in [1, 2, 3, 4, 5]:
    normals = cv.node_face_normals(pts, 0)
    n_list = [ci.vec_to_angles(normals[b]) for b in [1, 2, 3, 4]]
    co = ci.analytic_coefficients([jj]*4, n_list)
    kdom = max(co, key=lambda k: abs(co[k]))
    v = co[kdom]
    print(f"  j={jj}: 主项 k={kdom:4.1f} |c|={abs(v):.6e} arg={np.angle(v):+10.7f} arg/j={np.angle(v)/jj:+10.7f}")