# v15: 诊断类乘表——ris[0]*ris[k] 与 ris[1]*ris[k] 的匹配
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import EllipticCurve

E = EllipticCurve("389a1")
N = E.conductor()
B = BrandtModule(N, 1)
ris = B.right_ideals()

ri_theta = [I.theta_series_vector(10) for I in ris]

def mul_class(cA, cB):
    I = ris[cA] * ris[cB]
    tI = I.theta_series_vector(10)
    cands = [k for k in range(len(ris)) if tI == ri_theta[k]]
    for k in cands:
        if I.is_equivalent(ris[k]):
            return k
    return -1

for cA in [0, 1, 9]:
    row = []
    for cB in range(10):
        row.append(mul_class(cA, cB))
    print(f"mulrow[{cA}][0..9]:", row)

# 对照: ris[0] 是否单位类 (ris[0]*ris[k] 应 = k)
print("ris[0].norm()=", ris[0].norm())
print("ris[1].norm()=", ris[1].norm())
