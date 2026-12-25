from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
T2 = B.hecke_matrix(2)
T3 = B.hecke_matrix(3)
T5 = B.hecke_matrix(5)
print("dims:", T2.dimensions(), T3.dimensions(), T5.dimensions())

# T2 的 -2 特征空间
Es = T2.eigenspaces_right()
print("num eigenspaces =", len(Es))
for lam, sp in Es:
    if lam == -2:
        print("T2 -2 eigenspace dim =", sp.dimension())
        # 在此子空间中对角化 T3
        basis = sp.basis_matrix()  # k x 33
        # T3 限制到子空间
        T3restr = (basis * T3 * basis.transpose())
        Es3 = T3restr.eigenspaces_right()
        for lam3, sp3 in Es3:
            if lam3 == -2:
                print("  T3 -2 subspace dim =", sp3.dimension())
                # 基向量在原始 33 维空间
                v = sp3.basis_matrix()[0] * basis  # 1x33
                print("  T5 eval on v: <v, T5 v> ratio =", (v * T5 * v.column())[0,0] / (v * v.column())[0,0])
                print("  T2 eval on v:", (v * T2 * v.column())[0,0] / (v * v.column())[0,0])

# 探索 API
attrs = [a for a in dir(B) if not a.startswith('_')]
print("API:", attrs)
