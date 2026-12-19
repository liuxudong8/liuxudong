import numpy as np
import matplotlib.pyplot as plt

def j3(x):
    if x == 0:
        return 0.0
    term1 = ((3/x**3) - (1/x)) * np.sin(x)
    term2 = (3/x**2) * np.cos(x)
    return term1 - term2

# 目标值
tan23 = 0.0419124
tan13 = 0.003647

# 生成足够密的曲线点
x = np.linspace(0, 10, 10000)
y = np.vectorize(j3)(x)

# 1. 找 tanθ23 的交点
idx23 = np.argwhere(np.diff(np.sign(y - tan23))).flatten()
x23 = (x[idx23[0]] + x[idx23[0]+1])/2
y23 = tan23

# 2. 找 tanθ13 的交点
idx13 = np.argwhere(np.diff(np.sign(y - tan13))).flatten()
x13 = (x[idx13[0]] + x[idx13[0]+1])/2
y13 = tan13

print("=== 正确交点 ===")
print(f"tanθ23 = {tan23:.6f} → x={x23:.4f}, j3(x)={j3(x23):.6f}")
print(f"tanθ13 = {tan13:.6f} → x={x13:.4f}, j3(x)={j3(x13):.6f}")

# 画图
plt.figure(figsize=(14, 7))
plt.plot(x, y, 'b-', linewidth=2, label=r'$j_3(x)$')

plt.axhline(tan23, color='red', linestyle='--', linewidth=1.5, label=f'tanθ23 = {tan23}')
plt.axhline(tan13, color='green', linestyle='--', linewidth=1.5, label=f'tanθ13 = {tan13}')

# 标出交点
plt.scatter(x23, y23, color='red', s=120, zorder=5)
plt.scatter(x13, y13, color='green', s=120, zorder=5)

# 标注
plt.annotate(f'x={x23:.4f}\nj3={y23:.6f}', (x23, y23),
             xytext=(10, 15), textcoords='offset points', fontsize=12, color='red')
plt.annotate(f'x={x13:.4f}\nj3={y13:.6f}', (x13, y13),
             xytext=(10, -30), textcoords='offset points', fontsize=12, color='green')

plt.title(r'$j_3(x)$ vs. $\tan\theta_{23}, \tan\theta_{13}$', fontsize=16)
plt.xlabel('x', fontsize=14)
plt.ylabel(r'$j_3(x)$', fontsize=14)
plt.grid(alpha=0.3)
plt.legend(fontsize=12)
plt.ylim(-0.05, 0.08)
plt.show()
