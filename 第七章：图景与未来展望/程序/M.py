import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

# -------------------------- 1. 后端与基础配置（更稳定） --------------------------
plt.rcParams.update({
    'font.size': 12,
    'font.family': 'Arial',  # 通用字体，避免渲染问题
    'figure.facecolor': '#f5f5f5',  # 浅灰背景，突出主体
    'axes.facecolor': '#f5f5f5'
})
try:
    plt.switch_backend('Qt5Agg')
except:
    plt.switch_backend('TkAgg')

# -------------------------- 2. 初始化绘图环境 --------------------------
fig = plt.figure(figsize=(12, 9), dpi=100)  # 更大画布，更高清晰度
ax = fig.add_subplot(111, projection='3d')

# -------------------------- 3. 先画高斯云图（避免遮挡金属块） --------------------------
# 优化高斯分布：冷色调（蓝→白），更贴合实验吸收成像的亮度分布
x = np.linspace(-2.2, 2.2, 45)
y = np.linspace(-2.2, 2.2, 45)
z = np.linspace(-2.2, 2.2, 45)
X, Y, Z = np.meshgrid(x, y, z)

sigma = 1.1  # 微调分布范围，更贴合金属块
psi_sq = np.exp(-(X**2 + Y**2 + Z**2) / (2 * sigma**2))
mask = (psi_sq > 0.03) & (psi_sq < 1.0)  # 过滤过暗/过亮的点，更自然
X_gauss = X[mask]
Y_gauss = Y[mask]
Z_gauss = Z[mask]
psi_sq_gauss = psi_sq[mask]

# 冷色调配色：深蓝（边缘，ψ²小）→ 亮白（中心，ψ²大），贴合实验观测
scatter = ax.scatter(X_gauss, Y_gauss, Z_gauss, 
                     c=psi_sq_gauss, cmap='Blues_r',  # 反相Blues，中心白
                     alpha=0.35,  # 更低透明度，不遮挡金属块
                     s=4, edgecolors='none',
                     vmin=0, vmax=1)  # 固定颜色范围，保证配色统一

# -------------------------- 4. 绘制增强版金属块（不锈钢质感） --------------------------
cube_faces = [
    [(-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1)],  # 底面
    [(-1, -1, 1), (1, -1, 1), (1, 1, 1), (-1, 1, 1)],      # 顶面
    [(-1, 1, -1), (1, 1, -1), (1, 1, 1), (-1, 1, 1)],      # 前面
    [(-1, -1, -1), (1, -1, -1), (1, -1, 1), (-1, -1, 1)],  # 后面
    [(-1, -1, -1), (-1, 1, -1), (-1, 1, 1), (-1, -1, 1)],  # 左面
    [(1, -1, -1), (1, 1, -1), (1, 1, 1), (1, -1, 1)]       # 右面
]

# 不锈钢质感配色：顶面高光（浅银）、底面暗银、侧面中性银，加细边框
face_colors = {
    'bottom': '#b8c0c8',  # 暗银（底面）
    'top': '#e8edf2',     # 高光银（顶面）
    'side': '#cad2db'     # 中性银（侧面）
}

for i, face in enumerate(cube_faces):
    poly3d = Poly3DCollection([face], alpha=0.9)  # 高不透明度，突出金属块
    # 区分面并设置颜色
    if i == 0:  # 底面
        poly3d.set_facecolor(face_colors['bottom'])
    elif i == 1:  # 顶面
        poly3d.set_facecolor(face_colors['top'])
    else:  # 侧面
        poly3d.set_facecolor(face_colors['side'])
    poly3d.set_edgecolor('#8e9cad')  # 浅灰边框，模拟金属拉丝
    poly3d.set_linewidth(0.8)        # 细边框，更真实
    ax.add_collection3d(poly3d)

# -------------------------- 5. 优化公式标注与视角 --------------------------
# 公式标注：更大字体，深色边框，更醒目
ax.text2D(0.72, 0.82, r'$\kappa \int_V |\psi(\mathbf{r})|^2 dV = M$', 
          transform=ax.transAxes, fontsize=18, fontweight='bold',
          bbox=dict(boxstyle="round,pad=0.4", facecolor='white', edgecolor='#666666', alpha=0.9))

# 最优视角：突出金属块和云图的3D层次
ax.view_init(elev=28, azim=55)
# 关闭坐标轴，清理视觉干扰
ax.set_axis_off()
# 标题：更精准的物理含义
ax.set_title('3D Metal Block + $|\psi|^2$ Gaussian Distribution (Absorption Imaging Style)', 
             fontsize=16, fontweight='bold', pad=30, color='#333333')

# -------------------------- 6. 显示图形 --------------------------
plt.tight_layout()
plt.show()