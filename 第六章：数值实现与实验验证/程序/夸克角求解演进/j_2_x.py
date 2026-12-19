import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import fsolve

# ---------------------
# 1. 定义 j₂(x) 函数
# ---------------------
def j2(x):
    if x == 0:
        return 0.0
    term1 = (3 / x**3 - 1 / x) * np.sin(x)
    term2 = (3 / x**2) * np.cos(x)
    return term1 - term2

# ---------------------
# 2. 解方程 j2(x) = 0.2316
# ---------------------
def equation(x):
    return j2(x) - 0.2316

# 搜索根
x1, info, _, _ = fsolve(equation, 2.0, full_output=True)
x2, info, _, _ = fsolve(equation, 2.5, full_output=True)
x3, info, _, _ = fsolve(equation, 3.5, full_output=True)

x_sol1 = round(float(x1[0]), 5)
x_sol2 = round(float(x2[0]), 5)
val1 = round(j2(x_sol1), 5)
val2 = round(j2(x_sol2), 5)

# ---------------------
# 3. 画图
# ---------------------
x = np.linspace(0.1, 6, 1000)
y = np.vectorize(j2)(x)

plt.figure(figsize=(10,5))
plt.plot(x, y, label=r'$j_2(x)$', linewidth=2, color='#2E86AB')
plt.axhline(0.2316, color='red', linestyle='--', label='0.2316')
plt.scatter([x_sol1, x_sol2], [val1, val2], color='red', s=80, zorder=5)

plt.annotate(f'x={x_sol1}\nj2={val1}', (x_sol1, val1), 
             xytext=(10, 15), textcoords='offset points', fontsize=12)
plt.annotate(f'x={x_sol2}\nj2={val2}', (x_sol2, val2), 
             xytext=(10, -25), textcoords='offset points', fontsize=12)

plt.title(r'2nd Spherical Bessel Function $j_2(x)$', fontsize=14)
plt.xlabel('x', fontsize=12)
plt.ylabel(r'$j_2(x)$', fontsize=12)
plt.grid(alpha=0.3)
plt.legend(fontsize=12)
plt.ylim(-0.3, 0.5)
plt.show()

# ---------------------
# 4. 输出精确结果
# ---------------------
print("="*60)
print(" 精确求解 j2(x) = 0.2316")
print("="*60)
print(f"第一个根：x = {x_sol1}   -> j2(x) = {val1}")
print(f"第二个根：x = {x_sol2}   -> j2(x) = {val2}")
print(f"你之前的值：x=2.558   -> j2(2.558) = {round(j2(2.558),5)}")
print(f"你之前的值：x=2.320   -> j2(2.320) = {round(j2(2.320),5)}")
print(f"你之前的值：x=2.300   -> j2(2.300) = {round(j2(2.300),5)}")