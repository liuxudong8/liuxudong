from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
T2 = B.hecke_matrix(2)
T3 = B.hecke_matrix(3)
T5 = B.hecke_matrix(5)

Es = T2.eigenspaces_right()
v = None
for lam, sp in Es:
    if lam == -2:
        basis = sp.basis_matrix()
        v = basis[0]

if v is not None:
    w2 = v * T2
    w3 = v * T3
    w5 = v * T5
    den = v.dot_product(v)
    print("lambda2 =", w2.dot_product(v)/den)
    print("lambda3 =", w3.dot_product(v)/den)
    print("lambda5 =", w5.dot_product(v)/den)
    # 归一化：首非零分量 = 1（p-adic normalized 待定）
    print("f_E =", list(v))

print("=== maximal_order ===")
O = B.maximal_order()
print(O)
print("basis:", O.basis())
print("disc of order:", O.discriminant())
print("=== right_ideals count ===")
ris = B.right_ideals()
print("num =", len(ris))
print("=== quaternion algebra ===")
Q = B.quaternion_algebra()
print("Q =", Q)
print("disc =", Q.discriminant(), "ramified =", Q.ramified_primes())
