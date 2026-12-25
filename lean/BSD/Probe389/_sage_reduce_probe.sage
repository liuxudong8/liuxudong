from sage.modular.quatalg.brandt import BrandtModule

B = BrandtModule(389, 1)
ris = B.right_ideals()

# 测试 reduce() 是否规范（唯一代表）
seen = {}
for k, I in enumerate(ris):
    r = I.reduce()
    key = str(r.gens_reduced())
    if key in seen:
        print("DUP reduce:", key, "between", seen[key], "and", k)
    else:
        seen[key] = k
print("distinct reduced =", len(seen), "of", len(ris))

# 打印全部 reduced 的基（检查是否都不同）
for k, I in enumerate(ris):
    print(k, ":", I.gens_reduced())

# modp_splitting_data 输出
Q = B.quaternion_algebra()
try:
    data = Q.modp_splitting_data(11)
    print("modp_splitting_data(11):")
    for d in data:
        print("  ", d)
except Exception as e:
    print("modp err:", e)
