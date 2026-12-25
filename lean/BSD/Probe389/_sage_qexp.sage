# 验证 Brandt 恒等式: Σ_k f[k]·θ_k(q) == 389a1 的 q-展开 (前 30 项)
from sage.modular.quatalg.brandt import BrandtModule
from sage.all import EllipticCurve

label = "389a1"
E = EllipticCurve(label)
N = E.conductor()
B = BrandtModule(N, 1)
ris = B.right_ideals()

T2 = B.hecke_matrix(2)
a2 = E.ap(2)
f = None
for lam, sp in T2.eigenspaces_right():
    if lam == a2:
        f = sp.basis_matrix()[0]
f = list(f)

# 类的 theta 级数 (weight 2, 归一化: theta_series_vector 给系数 r(n))
# Brandt 恒等式: Σ_k f[k] * theta_k(q) 的 n 系数 == a_n(f) * (n 相关因子?)
PREC = 30
r = [ris[k].theta_series_vector(PREC) for k in range(len(ris))]
combo = []
for n in range(PREC):
    s = sum(f[k]*r[k][n] for k in range(len(ris)))
    combo.append(s)
print("Σ f[k]·θ_k:", combo)
print("E q-expansion a_n (n=0..29):", [E.ap(n) if n > 1 else (0 if n == 0 else 1) for n in range(PREC)])
# 更准确: E 的 q-展开 q - 2q^2 - 2q^3 + ...
qexp = E.q_expansion(PREC)
print("E.q_expansion:", list(qexp))
