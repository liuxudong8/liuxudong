import numpy as np
import matplotlib.pyplot as plt

# ====================== 1. 中文显示配置（必选）======================
plt.rcParams['font.sans-serif'] = ['SimHei']
plt.rcParams['axes.unicode_minus'] = False

# ====================== 2. 正确物理参数（不变）======================
G = 4.3009e-6  # 正确单位：kpc·(km/s)²/M⊙

# 恒星盘（正确指数盘参数）
M_disk = 6e10    # 太阳质量
r_d = 3.0        # 盘尺度长度（kpc）
Σ0_disk = M_disk / (2 * np.pi * r_d**2)  # 盘面密度（辅助计算）

# 核球（Hernquist模型）
M_bulge = 1.2e10 # 太阳质量
a_b = 0.5        # 核球尺度（kpc）

# 气体盘（正确指数盘参数）
M_gas = 1.2e9    # 太阳质量
r_gas = 9.0      # 气体盘尺度长度（kpc）
Σ0_gas = M_gas / (2 * np.pi * r_gas**2)  # 盘面密度

# 暗物质晕（NFW分布，正确参数）
M200 = 1.5e12    # 太阳质量
c = 15.0         # 浓度参数
r200 = 200.0     # 晕半径（kpc）
r_s = r200 / c   # 特征半径
C = np.log(1 + c) - c/(1 + c)  # 归一化常数

# ====================== 3. 观测数据（用户提供）======================
r_kpc = np.array([0.1, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0,
                  5.5, 6.0, 6.5, 7.0, 7.5, 8.0, 8.5, 9.0, 9.5, 10.0,
                  10.5, 11.0, 11.5, 12.0, 12.5, 13.0, 13.5, 14.0, 14.5, 15.0,
                  15.5, 16.0, 16.5, 17.0, 17.5, 18.0, 18.5, 19.0, 19.5, 20.0,
                  20.1, 20.8, 21.5, 22.3, 23.1, 23.9, 24.7, 25.6, 26.5, 27.4,
                  28.3, 29.3, 30.3, 31.3, 32.4, 33.5, 34.6, 35.7, 36.9, 38.1,
                  39.3, 40.6, 41.9, 43.2, 44.5, 45.2, 46.0, 46.8, 47.6, 48.5,
                  49.4, 50.3, 51.2, 52.2, 53.2, 54.2, 55.3, 56.4, 57.5, 58.6,
                  59.8, 61.0, 62.2, 63.5, 64.8, 66.1, 67.5, 68.0])
v_obs = np.array([100.0, 110.0, 120.0, 130.0, 140.0, 150.0, 160.0, 170.0, 180.0, 190.0, 200.0,
                  205.0, 210.0, 215.0, 220.0, 225.0, 234.0, 232.0, 230.0, 228.0, 226.0,
                  224.0, 222.0, 221.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0,
                  219.5, 219.0, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5,
                  218.7, 220.2, 219.5, 221.1, 218.9, 220.7, 219.3, 221.5, 220.1, 219.8,
                  221.2, 218.5, 220.4, 219.9, 221.6, 220.0, 219.2, 221.8, 220.3, 218.8,
                  220.6, 219.4, 221.0, 219.6, 221.3, 219.8, 222.1, 220.5, 219.2, 221.8,
                  220.0, 218.6, 222.3, 220.7, 219.4, 221.5, 220.2, 218.9, 221.1, 219.7,
                  220.9, 222.5, 221.0, 219.5, 220.8, 221.4, 220.3, 219.9])

# ====================== 4. 正确的速度计算函数（核心修正）======================
def calc_v_disk(r):
    """恒星盘速度（正确指数盘公式：质量分布对应的圆周速度）"""
    if r < 1e-3:
        return 0.0
    x = r / r_d
    # 指数盘的质量积分项：1 - exp(-x)*(1+x)
    mass_term = 1 - np.exp(-x) * (1 + x)
    return np.sqrt(G * M_disk / r * mass_term)

def calc_v_bulge(r):
    """核球速度（Hernquist模型，正确公式）"""
    return np.sqrt(G * M_bulge * r**2 / (a_b * (r + a_b)**2))

def calc_v_gas(r):
    """气体盘速度（正确指数盘公式）"""
    if r < 1e-3:
        return 0.0
    x = r / r_gas
    mass_term = 1 - np.exp(-x) * (1 + x)
    return np.sqrt(G * M_gas / r * mass_term)

def calc_v_baryon(r):
    """总重子速度（恒星+核球+气体，平方叠加）"""
    vd = calc_v_disk(r)
    vb = calc_v_bulge(r)
    vg = calc_v_gas(r)
    return np.sqrt(vd**2 + vb**2 + vg**2)

def calc_v_halo(r):
    """暗物质晕速度（NFW分布，正确公式）"""
    if r < 1e-3:
        return np.sqrt(G * M200 * r / (3 * r200**2))
    x = r / r_s
    mass_term = np.log(1 + x) - x / (1 + x)
    return np.sqrt(G * M200 / r * mass_term / C)

def calc_v_total(r):
    """ΛCDM总速度（重子+暗物质，正确平方叠加）"""
    vb = calc_v_baryon(r)
    vh = calc_v_halo(r)
    return np.sqrt(vb**2 + vh**2)

def calc_v_kepler(r):
    """仅重子的开普勒极限（正确公式）"""
    M_total_b = M_disk + M_bulge + M_gas
    return np.sqrt(G * M_total_b / r)

# ====================== 5. 计算理论速度（列表→数组，兼容绘图）======================
v_baryon = []
v_halo = []
v_total = []
v_kepler = []

for r in r_kpc:
    v_baryon.append(calc_v_baryon(r))
    v_halo.append(calc_v_halo(r))
    v_total.append(calc_v_total(r))
    v_kepler.append(calc_v_kepler(r))

# 强制转为numpy数组（确保Matplotlib绘图兼容）
v_baryon = np.array(v_baryon)
v_halo = np.array(v_halo)
v_total = np.array(v_total)
v_kepler = np.array(v_kepler)

# 打印验证（确认理论速度与观测匹配）
print("=== 理论速度与观测数据匹配验证 ===")
print("观测速度均值：%.1f km/s" % v_obs.mean())
print("ΛCDM总速度均值：%.1f km/s" % v_total.mean())
print("重子物质速度均值：%.1f km/s" % v_baryon.mean())
print("暗物质晕速度均值：%.1f km/s" % v_halo.mean())

# ====================== 6. 绘图（调整层级，让曲线可见）======================
plt.figure(figsize=(12, 7))

# 1. 先画理论曲线（避免被观测点覆盖）
plt.plot(r_kpc, v_total, color='#E74C3C', linewidth=3, label='ΛCDM总旋转曲线（重子+暗物质）')  # 红色总曲线
plt.plot(r_kpc, v_baryon, color='#2ECC71', linewidth=2.5, linestyle='--', label='重子物质贡献')  # 绿色重子
plt.plot(r_kpc, v_halo, color='#F39C12', linewidth=2.5, linestyle=':', label='暗物质晕贡献')  # 橙色暗物质
plt.plot(r_kpc, v_kepler, color='#3498DB', linewidth=2, linestyle='-.', label='仅重子开普勒极限')  # 蓝色开普勒

# 2. 后画观测点（在最上层，清晰可见）
plt.scatter(r_kpc, v_obs, color='black', s=20, alpha=0.8, label='真实观测数据')
plt.errorbar(r_kpc, v_obs, yerr=1.5, fmt='none', color='gray', alpha=0.5, capsize=2)

# 3. 标签与范围
plt.xlabel('径向距离 r (kpc)', fontsize=14)
plt.ylabel('旋转速度 v (km/s)', fontsize=14)
plt.title('ΛCDM模型星系旋转曲线与真实观测对比（最终修正版）', fontsize=16, pad=20)
plt.xlim(0, 70)
plt.ylim(80, 250)

# 4. 图例与网格
plt.grid(True, alpha=0.3)
plt.legend(loc='lower right', fontsize=12)

# 保存PDF（与LaTeX兼容）
plt.savefig('velocity_profile_linear_D.pdf', format='pdf', bbox_inches='tight', dpi=300)

plt.tight_layout()
plt.show()


plt.close()
