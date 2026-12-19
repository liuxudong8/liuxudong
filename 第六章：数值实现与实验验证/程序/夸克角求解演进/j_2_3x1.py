import numpy as np
import matplotlib.pyplot as plt

# 修复后的 j2(x) 函数
def j2(x):
    x = np.asarray(x)
    with np.errstate(divide='ignore', invalid='ignore'):
        term1 = (3 / x**2 - 1) * np.sin(x)
        term2 = -3 * np.cos(x) / x
        res = (term1 + term2) / x
    res[x == 0] = 0.0
    return res

def find_first_intersection(target, x_max=10, n_points=20000):
    x = np.linspace(0.001, x_max, n_points)
    y = j2(x)
    idx = np.where(np.diff(np.sign(y - target)))[0]
    if len(idx) > 0:
        i = idx[0]
        x1, x2 = x[i], x[i+1]
        y1, y2 = y[i], y[i+1]
        if y1 == y2:
            return x1, y1
        x_root = x1 + (target - y1) * (x2 - x1) / (y2 - y1)
        return x_root, target
    return None, None

# 三个目标值（确保数值正确）
tan12 = 0.2316
tan23 = 0.0413879
tan13 = 0.003647

# 找交点
x1, y1 = find_first_intersection(tan12)
x2, y2 = find_first_intersection(tan23)
x3, y3 = find_first_intersection(tan13)

def x2angle(x):
    return (x / np.pi) * 180 % 180

angle1 = x2angle(x1)
angle2 = x2angle(x2)
angle3 = x2angle(x3)

print("=== j2(x) 最前面第一个交点 ===")
print(f"tanθ₁₂ = {tan12:.6f} → x = {x1:.4f}, 角度 = {angle1:.1f}°")
print(f"tanθ₂₃ = {tan23:.6f} → x = {x2:.4f}, 角度 = {angle2:.1f}°")
print(f"tanθ₁₃ = {tan13:.6f} → x = {x3:.4f}, 角度 = {angle3:.1f}°")

# 画图（重点：确保三条线的位置正确）
x = np.linspace(0, 8, 1000)
y = j2(x)

plt.figure(figsize=(14, 7))
plt.plot(x, y, 'b-', linewidth=2, label=r'$j_2(x)$')

# 三条线：严格对应数值
plt.axhline(y=tan12, color='r', linestyle='--', label=f'tanθ₁₂={tan12}')
plt.axhline(y=tan23, color='g', linestyle='--', label=f'tanθ₂₃={tan23}')
plt.axhline(y=tan13, color='orange', linestyle='--', label=f'tanθ₁₃={tan13}')

# 标出交点
plt.scatter([x1, x2, x3], [y1, y2, y3], color='red', s=100, zorder=5)

# 标注
plt.annotate(f'x={x1:.3f}\n{angle1:.1f}°', (x1, y1), xytext=(5,10), textcoords='offset points')
plt.annotate(f'x={x2:.3f}\n{angle2:.1f}°', (x2, y2), xytext=(5,10), textcoords='offset points')
plt.annotate(f'x={x3:.3f}\n{angle3:.1f}°', (x3, y3), xytext=(5,10), textcoords='offset points')

plt.title(r'$j_2(x)$ vs. $\tan\theta_{12},\tan\theta_{23},\tan\theta_{13}$', fontsize=14)
plt.xlabel('x')
plt.ylabel(r'$j_2(x)$')
plt.grid(alpha=0.3)
plt.legend()
# 调整 y 轴范围，让三条线的位置清晰可见
plt.ylim(-0.1, 0.35)
plt.show()
