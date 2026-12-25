from sage.modular.quatalg.brandt import BrandtModule

# 试 BrandtModule(disc=389, level=1)
B = BrandtModule(389, 1)
print("dim =", B.dimension())
print("level =", B.level())
print("weight =", B.weight())

# Hecke 矩阵 T_2
T2 = B.hecke_matrix(2)
print("T2 shape =", T2.dimensions())
# T2 特征值 -2 的特征空间维数
try:
    ev = T2.eigenvalues()
    print("T2 eigenvalues =", ev)
except Exception as e:
    print("T2 eig err:", e)

# 若 T2 特征向量空间太麻烦，用特征多项式的因子
f = T2.characteristic_polynomial()
print("T2 charpoly =", f)
