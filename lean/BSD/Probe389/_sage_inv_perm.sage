# 干净的逆类置换: conj(I_k) 的 theta(50) 匹配 + 唯一性检查
# 若 theta(50) 唯一匹配, 逆类置换可确定
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import EllipticCurve

label = "389a1"
E = EllipticCurve(label)
N = E.conductor()
B = BrandtModule(N, 1)
ris = B.right_ideals()

# theta(50) 唯一性检查: 33 个类的 theta(50) 是否两两不同
t50 = [I.theta_series_vector(50) for I in ris]
uniq = {}
for k, t in enumerate(t50):
    uniq.setdefault(tuple(t), []).append(k)
multi = {k: v for k, v in uniq.items() if len(v) > 1}
print("theta(50) 重复类组数:", len(multi), "（应 0）")
for k, v in list(multi.items())[:5]:
    print("  theta", v)

# conj 匹配
conj_map = {}
for k in range(len(ris)):
    ck = ris[k].conjugate()
    tck = tuple(ck.theta_series_vector(50))
    if tck in uniq:
        # 找一个右理想 j 使 theta(conj(I_k)) == theta(I_j)
        found = [j for j in range(len(ris)) if t50[j] == tck]
        conj_map[k] = found
    else:
        conj_map[k] = []

print("conj 匹配（非唯一/缺失）:", [(k, v) for k, v in conj_map.items() if len(v) != 1])
