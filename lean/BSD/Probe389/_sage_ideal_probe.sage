from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()

# cyclic_submodules 签名
import inspect
try:
    print("cyclic_submodules doc:", B.cyclic_submodules.__doc__[:600])
except Exception as e:
    print("err:", e)

# 右理想 API
ris = B.right_ideals()
I0 = ris[0]
print("ideal 0:", I0)
print("ideal 0 type:", type(I0))
print("ideal 0 gens:", I0.gens())
print("ideal 0 basis:", I0.basis())
print("ideal methods:", [a for a in dir(I0) if not a.startswith('_') and ('ideal' in a or 'norm' in a or 'order' in a or 'basis' in a or 'reduc' in a)])

# 构造一个右理想：O.right_ideal(gens)
try:
    I = O.right_ideal([Q(1), Q.gen(1)*Q.gen(2)])  # 随便试
    print("constructed ideal:", I)
except Exception as e:
    print("right_ideal err:", e)

# 试探 reduced norm / 类
print("Q gens:", Q.gens())
print("Q(i) i^2:", Q.gen(1)**2, " j^2:", Q.gen(2)**2)
