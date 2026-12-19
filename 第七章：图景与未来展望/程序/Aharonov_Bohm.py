import numpy as np
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from matplotlib.patches import FancyArrowPatch
from mpl_toolkits.mplot3d.proj3d import proj_transform

# -------------------------- 中文字体+关闭LaTeX --------------------------
plt.rcParams['font.sans-serif'] = ['SimHei']
plt.rcParams['axes.unicode_minus'] = False
plt.rcParams['figure.dpi'] = 100
plt.rcParams['text.usetex'] = False

# -------------------------- 修正Arrow3D类：添加do_3d_projection方法 --------------------------
class Arrow3D(FancyArrowPatch):
    def __init__(self, xs, ys, zs, *args, **kwargs):
        super().__init__((0,0), (0,0), *args, **kwargs)
        self._verts3d = xs, ys, zs
        self.axes = None  # 初始化axes属性

    def draw(self, renderer):
        xs3d, ys3d, zs3d = self._verts3d
        xs, ys, zs = proj_transform(xs3d, ys3d, zs3d, self.axes.M)
        self.set_positions((xs[0], ys[0]), (xs[1], ys[1]))
        super().draw(renderer)

    def do_3d_projection(self, renderer=None):
        # 实现3D投影方法，适配新版本Matplotlib
        xs3d, ys3d, zs3d = self._verts3d
        xs, ys, zs = proj_transform(xs3d, ys3d, zs3d, self.axes.M)
        self.set_positions((xs[0], ys[0]), (xs[1], ys[1]))
        return np.min(zs)  # 返回投影后的z值（用于排序）

# -------------------------- 初始化3D绘图环境 --------------------------
fig = plt.figure(figsize=(12, 8))
ax = fig.add_subplot(111, projection='3d')
ax.set_facecolor('#f8f9fa')

# -------------------------- 1. 绘制磁通管 --------------------------
r0 = 0.5
h = 2.0
theta = np.linspace(0, 2*np.pi, 20)
x_cyl = r0 * np.cos(theta)
y_cyl = r0 * np.sin(theta)
z_cyl_top = np.full_like(theta, h/2)
z_cyl_bottom = np.full_like(theta, -h/2)

# 圆柱侧面
cyl_side = [list(zip(x_cyl, y_cyl, z_cyl_bottom)) + list(zip(x_cyl[::-1], y_cyl[::-1], z_cyl_top[::-1]))]
cyl_poly = Poly3DCollection(cyl_side, alpha=0.7, facecolor='#3498db', edgecolor='#2980b9', linewidth=1)
ax.add_collection3d(cyl_poly)

# 上下底面
top_face = [list(zip(x_cyl, y_cyl, z_cyl_top))]
bottom_face = [list(zip(x_cyl, y_cyl, z_cyl_bottom))]
ax.add_collection3d(Poly3DCollection(top_face, alpha=0.8, facecolor='#2980b9', edgecolor='#2980b9'))
ax.add_collection3d(Poly3DCollection(bottom_face, alpha=0.8, facecolor='#2980b9', edgecolor='#2980b9'))

# -------------------------- 2. 绘制电子路径+箭头（修复后） --------------------------
r_path = r0 + 0.2
z_path = np.linspace(-h/2 + 0.2, h/2 - 0.2, 50)
theta_path1 = np.linspace(0, 2*np.pi, 50)
theta_path2 = np.linspace(2*np.pi, 0, 50)

# 路径1（顺时针）
x1 = r_path * np.cos(theta_path1)
y1 = r_path * np.sin(theta_path1)
z1 = z_path
ax.plot3D(x1, y1, z1, color='#e74c3c', linewidth=2.5)
# 箭头：绑定axes属性
arrow1 = Arrow3D([x1[25], x1[26]], [y1[25], y1[26]], [z1[25], z1[26]], 
                 arrowstyle='->', color='#e74c3c', lw=3, mutation_scale=20)
arrow1.axes = ax  # 给箭头指定axes
ax.add_artist(arrow1)

# 路径2（逆时针）
x2 = r_path * np.cos(theta_path2)
y2 = r_path * np.sin(theta_path2)
z2 = z_path
ax.plot3D(x2, y2, z2, color='#e74c3c', linewidth=2.5)
# 箭头：绑定axes属性
arrow2 = Arrow3D([x2[25], x2[26]], [y2[25], y2[26]], [z2[25], z2[26]], 
                 arrowstyle='->', color='#e74c3c', lw=3, mutation_scale=20)
arrow2.axes = ax  # 给箭头指定axes
ax.add_artist(arrow2)

# -------------------------- 3. 绘制相位色环 --------------------------
r_phase = r_path + 0.1
theta_phase = np.linspace(0, 2*np.pi, 100)
z_phase = np.full_like(theta_phase, 0)
colors = plt.cm.hsv(theta_phase/(2*np.pi))
ax.scatter(r_phase*np.cos(theta_phase), r_phase*np.sin(theta_phase), z_phase, 
           c=colors, s=20, edgecolors='none')
ax.plot3D(r_phase*np.cos(theta_phase), r_phase*np.sin(theta_phase), z_phase, 
          c='#666666', linewidth=0.5)

# -------------------------- 4. 添加标注 --------------------------
ax.set_title('图2b：Aharonov-Bohm效应示意图', fontsize=16, fontweight='bold', pad=20)
ax.text2D(0.05, 0.9, '核心概念：磁通Φ导致拓扑相位差', transform=ax.transAxes, 
          fontsize=12, bbox=dict(facecolor='white', alpha=0.8, pad=5))
ax.text2D(0.7, 0.8, r'$\Delta\theta = \frac{e}{\hbar}\Delta\Phi$', 
          transform=ax.transAxes, fontsize=14, color='#2c3e50',
          bbox=dict(facecolor='white', alpha=0.9, pad=6))
ax.text2D(0.05, 0.8, '● 电子路径：红色闭环箭头（环绕磁通的路径C）', transform=ax.transAxes, fontsize=11)
ax.text2D(0.05, 0.75, '● 磁通管：蓝色圆柱体（禁止电子进入的区域）', transform=ax.transAxes, fontsize=11)
ax.text2D(0.05, 0.7, '● 相位色环：彩虹渐变（绕行一周相位变化2π）', transform=ax.transAxes, fontsize=11)

# -------------------------- 调整视角 --------------------------
ax.view_init(elev=30, azim=45)
ax.set_axis_off()
ax.set_xlim(-2, 2)
ax.set_ylim(-2, 2)
ax.set_zlim(-1.5, 1.5)

# -------------------------- 保存+显示 --------------------------
plt.tight_layout()
plt.savefig('Aharonov_Bohm_schematic.png', dpi=300, bbox_inches='tight')
plt.show()