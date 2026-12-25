from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()

print("Q =", Q)
print("gens:", Q.gens())
print("gen(0)^2 =", Q.gen(0)**2)
print("gen(1)^2 =", Q.gen(1)**2)
print("gen(2)^2 =", Q.gen(2)**2)
print("gen(0)*gen(1) =", Q.gen(0)*Q.gen(1))
print("gen(1)*gen(0) =", Q.gen(1)*Q.gen(0))

# O 的基与 i,j,k 的关系
ob = O.basis()
print("O basis:", ob)
# 把基元用 gens 线性表出
for b in ob:
    print("basis elem:", b, "| coeffs in gens:", b.coefficient_tuple() if hasattr(b,'coefficient_tuple') else '?')
