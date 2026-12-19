import numpy as np
import matplotlib.pyplot as plt
from scipy.special import spherical_jn
from scipy.optimize import fsolve

# --------------------------
# 修复中文乱码问题
# --------------------------
plt.rcParams['font.sans-serif'] = ['SimHei']  # 黑体
plt.rcParams['axes.unicode_minus'] = False   # 解决负号显示问题

def j2(x):
    return spherical_jn(2, x)

# 三个目标 tanθ
tan12 = 0.2316
tan23 = 0.0413879
tan13 = 0.003647

def find_intersection(target, guess):
    root = fsolve(lambda v: j2(v) - target, guess)[0]
    return root, target

# --------------------------
# 找 6 个交点（前 3 个 + 后 3 个）
# --------------------------
# 前交点（上升段）
x1_f, y1_f = find_intersection(tan12, 2.25)
x2_f, y2_f = find_intersection(tan23, 0.8)
x3_f, y3_f = find_intersection(tan13, 0.23)

# 后交点（下降段）
x1_b, y1_b = find_intersection(tan12, 4.4)
x2_b, y2_b = find_intersection(tan23, 5.5)
x3_b, y3_b = find_intersection(tan13, 5.7)

# --------------------------
# 控制台输出（清晰分组）
# --------------------------
print("=== 前 3 个交点（上升段） ===")
print(f"tanθ₁₂ = {tan12:.6f} → x = {x1_f:.4f}, j₂(x) = {y1_f:.6f}")
print(f"tanθ₂₃ = {tan23:.6f} → x = {x2_f:.4f}, j₂(x) = {y2_f:.6f}")
print(f"tanθ₁₃ = {tan13:.6f} → x = {x3_f:.4f}, j₂(x) = {y3_f:.6f}")

print("\n=== 后 3 个交点（下降段） ===")
print(f"tanθ₁₂ = {tan12:.6f} → x = {x1_b:.4f}, j₂(x) = {y1_b:.6f}")
print(f"tanθ₂₃ = {tan23:.6f} → x = {x2_b:.4f}, j₂(x) = {y2_b:.6f}")
print(f"tanθ₁₃ = {tan13:.6f} → x = {x3_b:.4f}, j₂(x) = {y3_b:.6f}")

# --------------------------
# 画图（无乱码 + 清晰标注）
# --------------------------
x = np.linspace(0, 8, 1000)
y = j2(x)

plt.figure(figsize=(14, 8))
plt.plot(x, y, 'b-', linewidth=2, label=r'$j_2(x)$ 曲线')

# 画三条目标线
plt.axhline(tan12, color='red', linestyle='--', alpha=0.7, label=f'tanθ₁₂ = {tan12}')
plt.axhline(tan23, color='green', linestyle='--', alpha=0.7, label=f'tanθ₂₃ = {tan23}')
plt.axhline(tan13, color='orange', linestyle='--', alpha=0.7, label=f'tanθ₁₃ = {tan13}')

# 画 6 个交点
# 前交点（空心圆）
plt.scatter([x1_f, x2_f, x3_f], [y1_f, y2_f, y3_f], 
            s=120, facecolors='none', edgecolors='black', linewidth=2, label='前交点（上升段）')
# 后交点（实心圆）
plt.scatter([x1_b, x2_b, x3_b], [y1_b, y2_b, y3_b], 
            color='black', s=120, label='后交点（下降段）')

# 标注 6 个 x 值
plt.annotate(f'x = {x1_f:.3f}', (x1_f, y1_f), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='red')
plt.annotate(f'x = {x2_f:.3f}', (x2_f, y2_f), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='green')
plt.annotate(f'x = {x3_f:.3f}', (x3_f, y3_f), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='orange')

plt.annotate(f'x = {x1_b:.3f}', (x1_b, y1_b), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='red')
plt.annotate(f'x = {x2_b:.3f}', (x2_b, y2_b), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='green')
plt.annotate(f'x = {x3_b:.3f}', (x3_b, y3_b), xytext=(0, 20), textcoords='offset points', 
             fontsize=11, color='orange')

plt.title(r'$j_2(x)$ 与三个 $\tan\theta$ 的 6 个交点（上升段+下降段）', fontsize=16)
plt.xlabel('x', fontsize=14)
plt.ylabel(r'$j_2(x)$', fontsize=14)
plt.grid(alpha=0.3)
plt.legend(fontsize=12)
plt.ylim(-0.1, 0.35)
plt.tight_layout()
plt.show()