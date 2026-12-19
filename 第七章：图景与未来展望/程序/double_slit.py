import numpy as np
import matplotlib.pyplot as plt

# -------------------------- 中文字体配置 --------------------------
plt.rcParams['font.sans-serif'] = ['SimHei']
plt.rcParams['axes.unicode_minus'] = False
plt.rcParams['figure.dpi'] = 100
plt.rcParams['lines.linewidth'] = 2
plt.rcParams['grid.alpha'] = 0.2

# -------------------------- 物理参数（双缝干涉+衍射，匹配波纹状条纹） --------------------------
wavelength = 500e-9  # 波长500nm
d = 0.5e-3           # 双缝间距0.5mm
a = 0.1e-3           # 单缝宽度0.1mm（引入衍射调制）
L = 1.0              # 屏距1m
x_range = 0.02       # 观测范围±2cm（匹配新图的坐标轴范围）

# -------------------------- 计算“干涉+衍射”的实际强度分布（波纹状） --------------------------
x = np.linspace(-x_range, x_range, 2000)
# 双缝干涉项
beta = np.pi * d * x / (wavelength * L)
interference = np.cos(beta) ** 2
# 单缝衍射项（调制干涉条纹，形成波纹状）
alpha = np.pi * a * x / (wavelength * L)
diffraction = (np.sin(alpha) / alpha) ** 2
# 实际强度（干涉+衍射）
I = interference * diffraction

# -------------------------- 绘图（匹配新图的装置+条纹样式） --------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12, 5), gridspec_kw={'width_ratios': [1, 1.2]})

# 子图1：双缝装置示意图（匹配新图的双缝样式）
## 光源
ax1.axvline(x=0.5, ymin=0.1, ymax=0.9, color='#333333', linewidth=2)
ax1.text(0.5, 0.95, '光源', fontsize=11, ha='center', va='bottom')
## 双缝（匹配新图的“虚线+多点”样式）
ax1.axvline(x=3, ymin=0.1, ymax=0.9, color='#333333', linestyle='--', linewidth=1.5)
# 双缝用多个点表示
ax1.scatter([3]*5, np.linspace(0.3, 0.7, 5), color='#e74c3c', s=15, zorder=5)
ax1.text(3, 0.95, '双缝 (间距d)', fontsize=11, ha='center', va='bottom')
## 观测屏
ax1.axvline(x=5.5, ymin=0.1, ymax=0.9, color='#333333', linewidth=2)
ax1.text(5.5, 0.95, '观测屏', fontsize=11, ha='center', va='bottom')
## 光路（匹配新图）
ax1.plot([0.5, 3, 5.5], [0.5, 0.6, 0.5], color='#95a5a6', linestyle=':', linewidth=1.5)
ax1.plot([0.5, 3, 5.5], [0.5, 0.4, 0.5], color='#95a5a6', linestyle=':', linewidth=1.5)
## 子图1样式
ax1.set_xlim(0, 6)
ax1.set_ylim(0, 1)
ax1.axis('off')
ax1.set_title('双缝干涉装置示意图', fontsize=13, fontweight='bold', pad=10)

# 子图2：干涉+衍射强度分布（波纹状，匹配新图）
## 绘制波纹状条纹
ax2.plot(x * 100, I, color='#2980b9', linewidth=2.5)  # x转cm
## 填充波纹区域（匹配新图的淡蓝色填充）
ax2.fill_between(x * 100, 0, I, color='#3498db', alpha=0.3)
## 公式标注（匹配新图位置）
ax2.text(0.5, 0.8, r'$\Delta\theta = \frac{2\pi}{\lambda}d\sin\phi$', 
         color='#e74c3c', fontsize=12, fontweight='bold')
## 子图2样式（匹配新图的坐标轴范围）
ax2.set_xlabel('观测屏位置 (cm)', fontsize=11)
ax2.set_ylabel('归一化光强', fontsize=11)
ax2.set_title('双缝干涉强度分布', fontsize=13, fontweight='bold', pad=10)
ax2.grid(True, linestyle='--')
ax2.set_ylim(0, 1.1)
ax2.set_xlim(-2, 2)  # 匹配新图的±2cm范围
ax2.legend(['干涉强度'], loc='upper right', framealpha=0.9)

# -------------------------- 布局+保存+显示 --------------------------
plt.tight_layout()
plt.subplots_adjust(wspace=0.2)
plt.savefig('double_slit_wave.png', dpi=300, bbox_inches='tight')
plt.show()