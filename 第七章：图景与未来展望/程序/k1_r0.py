import numpy as np
import matplotlib.pyplot as plt

# --------------------------
# 数据准备（保持原观测数据不变）
# --------------------------
# 真实径向距离（kpc）
r_kpc = np.array([0.1, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0,
                  5.5, 6.0, 6.5, 7.0, 7.5, 8.0, 8.5, 9.0, 9.5, 10.0,
                  10.5, 11.0, 11.5, 12.0, 12.5, 13.0, 13.5, 14.0, 14.5, 15.0,
                  15.5, 16.0, 16.5, 17.0, 17.5, 18.0, 18.5, 19.0, 19.5, 20.0,
                  20.1, 20.8, 21.5, 22.3, 23.1, 23.9, 24.7, 25.6, 26.5, 27.4,
                  28.3, 29.3, 30.3, 31.3, 32.4, 33.5, 34.6, 35.7, 36.9, 38.1,
                  39.3, 40.6, 41.9, 43.2, 44.5, 45.2, 46.0, 46.8, 47.6, 48.5,
                  49.4, 50.3, 51.2, 52.2, 53.2, 54.2, 55.3, 56.4, 57.5, 58.6,
                  59.8, 61.0, 62.2, 63.5, 64.8, 66.1, 67.5, 68.0])

# 真实观测速度（km/s）
v_obs = np.array([100.0, 110.0, 120.0, 130.0, 140.0, 150.0, 160.0, 170.0, 180.0, 190.0, 200.0,
                  205.0, 210.0, 215.0, 220.0, 225.0, 234.0, 232.0, 230.0, 228.0, 226.0,
                  224.0, 222.0, 221.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0,
                  219.5, 219.0, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5,
                  218.7, 220.2, 219.5, 221.1, 218.9, 220.7, 219.3, 221.5, 220.1, 219.8,
                  221.2, 218.5, 220.4, 219.9, 221.6, 220.0, 219.2, 221.8, 220.3, 218.8,
                  220.6, 219.4, 221.0, 219.6, 221.3, 219.8, 222.1, 220.5, 219.2, 221.8,
                  220.0, 218.6, 222.3, 220.7, 219.4, 221.5, 220.2, 218.9, 221.1, 219.7,
                  220.9, 222.5, 221.0, 219.5, 220.8, 221.4, 220.3, 219.9])

# 检查数组长度一致性
element_count1 = len(r_kpc)
element_count2 = len(v_obs)
assert element_count1 == element_count2, "r_kpc和v_obs长度不一致！"
#print(f"数据点数量：{element_count1}")

# --------------------------
# 物理常数与基础参数
# --------------------------
G = 6.67430e-11  # 引力常数，m³/(kg·s²)
c = 3e8          # 光速，m/s
kpc_to_m = 3.086e19  # 1 kpc 转换为米
D_max = 7.63e9    # D的最大值（10 kpc处），m
r_10kpc_m = 10 * kpc_to_m  # 10 kpc 对应的米数
r_m_min =r_kpc[0]*kpc_to_m

# 原始固定参数计算（仅用于k1初始化）
index = 3
r0 = r_kpc[index] * kpc_to_m
k1 = (D_max**2) * (r0**2) * (c**2)
M0 = ((v_obs[index]*1000)**2 * r0) / G  # 注意v_obs单位转换为m/s

#D [0]（对应 r=0.1kpc，v_obs=100km/s）≈ 3.453 × 10⁹ 米（或 3.453 Gm）
D0  = 3.453e9

# --------------------------
# 核心函数（修改为D随r线性变化）
# --------------------------
def get_D(r_m):
    """
    根据径向距离数组（米）计算D值数组：
    - r < 0.1kpc：D固定为D0（用户数据r从0.1开始，实际用不到）
    - 0.1kpc ≤ r < 10kpc：D从D0线性增长到D_max
    - r ≥ 10kpc：D固定为D_max
    """
    # 向量化条件判断：分三段处理
    D = np.where(
        # 条件1：r < 0.1kpc → D=D0
        r_m < r_m_min,
        D0,
        # 条件2：0.1kpc ≤ r < 10kpc → 线性增长
        np.where(
            r_m < r_10kpc_m,
            # 线性插值公式：D = D0 + (D_max-D0) * (r_m - r_m_min)/(r_10kpc_m - r_m_min)
            D0 + (D_max - D0) * ((r_m - r_m_min) / (r_10kpc_m - r_m_min)),
            # 条件3：r ≥ 10kpc → D=D_max
            D_max
        )
    )
    return D

def calculate_M(r_m, c, k1, r0, n):
    """
    计算质量分布 M(r)，D随r动态变化
    """
    aph = 1
    a = r_m ** aph
    D = get_D(r_m)  # 动态获取当前r对应的D值
    
    term1 = 4 * np.pi * (k1 / c**2) * ((1/r0) - (1/a))
    term2 = n * 4 * (D**2) * np.pi * r_m
    return term1 + term2 

def calculate_v(r_m, c, k1, r0, n):
    """
    计算旋转速度 v(r)（m/s），D随r动态变化
    """
    M = calculate_M(r_m, c, k1, r0, n)
    # 避免除以0（r=0时速度设为0）
    v = np.where(r_m == 0, 0, np.sqrt(G * M / r_m))
    return v

# --------------------------
# 计算模型速度
# --------------------------
r_m = r_kpc * kpc_to_m  # 转换为米单位的径向距离
n = 1.0                 # 公式参数（可根据需求调整）

# 计算模型速度（m/s → 转换为km/s）
v_model_m_s = calculate_v(r_m, c, k1, r0, n)
v_model_km_s = v_model_m_s * 0.001  # 转换为km/s

# --------------------------
# 绘图（符合期刊规范）
# --------------------------
plt.figure(figsize=(8, 6), dpi=300)

# 绘制观测数据和模型预测
plt.scatter(r_kpc, v_obs, color='red', s=15, label='SDSS SEGUE Observations', alpha=0.8)
plt.plot(r_kpc, v_model_km_s, color='blue', linewidth=2, label='Model Prediction (Linear D)', alpha=0.8)
# 绘制误差带
plt.fill_between(r_kpc, v_model_km_s-15, v_model_km_s+15, color='gray', alpha=0.3, label='±15 km/s Error Bound')

# 图表格式设置
plt.xlabel('Radial Distance (kpc)', fontsize=12)
plt.ylabel('Stellar Translational Velocity (km/s)', fontsize=12)
plt.title('Stellar Velocity Profile of the Milky Way (0–68 kpc)\n(D Linear Growth up to 10 kpc)', fontsize=14)
plt.legend(fontsize=10, loc='best')
plt.xlim(0, 70)  # 扩展x轴范围，更清晰
plt.grid(False)

# 保存PDF（与LaTeX兼容）
plt.savefig('velocity_profile_linear_D.pdf', format='pdf', bbox_inches='tight', dpi=300)
plt.close()

print("图表已生成：velocity_profile_linear_D.pdf")
print("前5个模型速度（km/s）：", v_model_km_s[:5])
print("10 kpc处D值：", get_D(r_10kpc_m), "m")
print("1 kpc处D值：", get_D(1*kpc_to_m), "m")