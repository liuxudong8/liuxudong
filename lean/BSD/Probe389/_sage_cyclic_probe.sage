from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
O = B.maximal_order()
ris = B.right_ideals()
I0 = ris[0]

# 1) gens_reduced / reduce 行为
print("I0:", I0)
print("I0 reduced:", I0.gens_reduced())
print("I0 norm:", I0.norm())

# 2) 从 I0 提升 level 11: cyclic_right_subideals(I0, 11)
try:
    Js = I0.cyclic_right_subideals(11)
    print("num level-11 lifts =", len(Js))
    for J in Js[:3]:
        print("  J:", J, "norm:", J.norm(), "reduced:", J.gens_reduced())
except Exception as e:
    print("cyclic err:", e)

# 3) 从 R 本身出发（trivial ideal）
print("=== from O ===")
try:
    JO = O.cyclic_right_subideals(11)
    print("O level-11 lifts =", len(JO))
except Exception as e:
    print("O cyclic err:", e)
