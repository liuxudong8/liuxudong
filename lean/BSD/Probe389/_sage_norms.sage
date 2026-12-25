from sage.modular.quatalg.brandt import BrandtModule
from sage.all import matrix, ZZ, vector, QQ

B = BrandtModule(389, 1)
O = B.maximal_order()
Q = B.quaternion_algebra()
ob = O.basis()
ris = B.right_ideals()

print("right_ideals norms:")
norms = {}
for k, I in enumerate(ris):
    n = I.norm()
    norms[n] = norms.get(n, []) + [k]
    print(k, ":", n)

# 右同构判定：I, J 右 R-理想，I·b = J for some b ∈ B^×
# 用 free_module 格判定（简化版）：I 的基生成的格与 J 的格"右乘等价"
# 直接实现: 对 I 的每个基元 g，g·b 的 O-坐标 ∈ L_J（J 的格），且 norm(b) 匹配
def right_equiv(I, J, verbose=False):
    # 先 norm 快筛：同类 ⟹ norm 差单位，但 b ∈ B^× 任意 —— 不筛，直接试
    gensI = I.basis()
    # L_J: J.basis() 的 O-基坐标矩阵（4x4），行 = 基元 O 坐标
    LJ = []
    for jb in J.basis():
        c = jb.coefficient_tuple()  # (1,i,j,k) 坐标
        d0 = 2*c[0]; d1 = 4*c[1]
        d2 = -c[0] - 2*c[1] + c[2]
        d3 = -c[0] - c[1] + c[3]
        LJ.append([d0, d1, d2, d3])
    # 格 L_J 的 Hermite 形（行阶梯）
    MLJ = matrix(ZZ, LJ)
    H = MLJ.hermite_form()
    # 条件: d ∈ L_J ⟺ d 在 H 生成的格中
    # 用"模判定": d ∈ L_J ⟺ solve H·z = d, z ∈ Z^4
    # 转置: L_J = 行空间 —— 用 Hermite 形判断包含
    # 简化: d ∈ L_J ⟺ H^-1? —— 用 sage 的 linear_code? 直接解
    # 对 g ∈ gensI: g·b 的 O 坐标 d(x) 必须 ∈ L_J
    # d(x) 是 x=(x0,x1,x2,x3) 的线性式
    # 构造 4x4 线性系统（每个 g 4 个分量）+ 模 L_J 条件
    # 用枚举 x mod（L_J 的判别式）? 太慢 —— 改用: 条件 = H 的"行空间商"
    # 判定 d ∈ L_J: L_J 的 Hermite 形 H 上三角 —— d ∈ rowspace(H) ⟺ H'·d 整（H' = 满足 H'·H = I 的分数矩阵）
    # 用 Sage: L_J 的 dual? —— 直接: MLJ.solve_left? 不行
    # 换法: d ∈ L_J ⟺ 对 L_J 的每个"行"关系 r（r·d ∈ Z）
    # 用 L_J 的"行空间正交补"判定不行（包含不是正交）
    # 最直接: d ∈ L_J ⟺ d = z·MLJ 有解 z ∈ Z^4 ⟺ MLJ^T·z = d^T 有解
    # 用 integer matrix solve: MLJ.transpose().solve_right(d) with integer check
    return None  # 占位

print("=== norm histogram ===")
print(sorted(norms.items()))
