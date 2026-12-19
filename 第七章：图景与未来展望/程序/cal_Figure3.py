import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D
from mpl_toolkits.mplot3d.art3d import Poly3DCollection  # 导入3D面绘制工具
plt.switch_backend('TkAgg')  # 强制弹窗后端

# 初始化3D绘图环境
plt.rcParams['font.size'] = 12
fig = plt.figure(figsize=(10, 8))
ax = fig.add_subplot(111, projection='3d')

# -------------------------- 修正：用Poly3DCollection绘制3D金属块的面 --------------------------
# 定义立方体的面（每个面由4个顶点组成）
cube_vertices = [
    # 底面(z=-1)
    [(-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1)],
    # 顶面(z=1)
    [(-1, -1, 1), (1, -1, 1), (1, 1, 1), (-1, 1, 1)],
    # 前面(y=1)
    [(-1, 1, -1), (1, 1, -1), (1, 1, 1), (-1, 1, 1)],
    # 后面(y=-1)
    [(-1, -1, -1), (1, -1, -1), (1, -1, 1), (-1, -1, 1)],
    # 左面(x=-1)
    [(-1, -1, -1), (-1, 1, -1), (-1, 1, 1), (-1, -1, 1)],
    # 右面(x=1)
    [(1, -1, -1), (1, 1, -1), (1, 1, 1), (1, -1, 1)]
]

# 绘制立方体的面（金属质感）
for face in cube_vertices:
    poly3d = Poly3DCollection([face], alpha=0.6)
    # 底面暗、顶面亮，模拟金属反光
    if face[0][2] == -1:  # 底面(z=-1)
        poly3d.set_facecolor('#b0b0b0')
    elif face[0][2] == 1:  # 顶面(z=1)
        poly3d.set_facecolor('#d0d0d0')
    else:  # 侧面
        poly3d.set_facecolor('#c0c0c0')
    poly3d.set_edgecolor('#cccccc')
    poly3d.set_linewidth(1.5)
    ax.add_collection3d(poly3d)

# -------------------------- 绘制3D高斯分布云图（|ψ|²） --------------------------
x = np.linspace(-1.5, 1.5, 30)
y = np.linspace(-1.5, 1.5, 30)
z = np.linspace(-1.5, 1.5, 30)
X, Y, Z = np.meshgrid(x, y, z)

sigma = 0.8
psi_sq = np.exp(-(X**2 + Y**2 + Z**2) / (2 * sigma**2))
mask = psi_sq > 0.1
X_gauss = X[mask]
Y_gauss = Y[mask]
Z_gauss = Z[mask]
psi_sq_gauss = psi_sq[mask]

# 绘制高斯云图
scatter = ax.scatter(X_gauss, Y_gauss, Z_gauss, 
                     c=psi_sq_gauss, cmap='plasma', 
                     alpha=0.4, s=3, edgecolors='none')

# -------------------------- 添加积分公式标注 --------------------------
ax.text2D(0.85, 0.8, r'κ ∫_V |ψ(r)|² dV = M', 
          transform=ax.transAxes, fontsize=16, 
          bbox=dict(boxstyle="round,pad=0.3", facecolor='white', alpha=0.8))

# -------------------------- 调整样式并显示 --------------------------
ax.set_axis_off()
ax.view_init(elev=20, azim=45)
ax.set_title('3D Metal Block + |ψ|² Gaussian Distribution', fontsize=14, pad=20)

plt.tight_layout()
plt.show(block=True)