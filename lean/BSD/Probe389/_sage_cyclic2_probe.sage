from sage.modular.quatalg.brandt import BrandtModule
import inspect

B = BrandtModule(389, 1)
# cyclic_submodules 文档
doc = B.cyclic_submodules.__doc__
print("=== cyclic_submodules doc ===")
print(doc[:1500] if doc else "NONE")

# 试调用: cyclic_submodules(alpha, beta)
Q = B.quaternion_algebra()
# 对 level 1: alpha, beta 应该是元素?
try:
    cs = B.cyclic_submodules(Q(1), Q.gen(0))
    print("cyclic_submodules(1, i) len =", len(cs))
    for c in cs[:3]:
        print("  ", c)
except Exception as e:
    print("call err:", e)
