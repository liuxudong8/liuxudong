import numpy as np
import matplotlib.pyplot as plt
plt.rcParams['font.sans-serif'] = ['SimHei']  # 支持中文
plt.rcParams['axes.unicode_minus'] = False    # 支持负号

# ===================== 1. 定义参数（保留你的原始设置） =====================
k0 = 3e24       
mu = 0.001     
k3 = 1e-26      
G = 6.67e-11   
k = 1.0        
c = 3.0e8      
kpc_to_m = 3.086e19  # 1 千秒差距转米
r_min = -5.0*kpc_to_m   # 扩展到-5.0 kpc
r_max = 5.0*kpc_to_m    
n_points = 100  # 保留你的采样点数

# ===================== 2. 生成半径数组（保留你的设置） =====================
r = np.linspace(r_min, r_max, n_points)  # 单位：米
r_kpc = r / kpc_to_m  # 转换为kpc（仅用于绘图标注）

# ===================== 3. 保留你给出的θ函数逻辑 =====================
def theta(r, k3, G, k, c):
    arccos_arg_raw = - (3 * np.sqrt(3) * k3 * G * (r **4)) / (k**2 * c**5)
    max_abs = np.max(np.abs(arccos_arg_raw))
    if max_abs > 1:
        arccos_arg = arccos_arg_raw / max_abs
    else:
        arccos_arg = arccos_arg_raw
    arccos_result = np.arccos(arccos_arg)  
    arccos_arg_mod = np.mod(arccos_result, 2 * np.pi)  
    value1 = -(1/3) * arccos_arg_mod
    value2 = (2 * 1 * np.pi) / 3  
    return value1 + value2

# 计算θ和cosθ
theta_vals = theta(r, k3, G, k, c)
cos_theta = np.cos(theta_vals)

# ===================== 4. 密度曲线（调整中间线的cosθ权重） =====================
r_safe = np.where(r == 0, 1e-6, r)

# 原有曲线
rho_no_theta = (k0 * c * mu) **2 / (r_safe **4)  # 黄线
rho_theta = (k0 * c * mu * cos_theta) **2 / (r_safe **4)  # 蓝线

# 调整中间线：降低“无θ调整（cosθ=1）”的权重（从0.5→0.1），让绿线更靠近蓝线
cos_theta_mid = 0.1 * 1 + 0.9 * cos_theta  # 权重偏向蓝线的cosθ，密度更小
rho_mid = (k0 * c * mu * cos_theta_mid) **2 / (r_safe **4)  # 调整后的中间线

# 传统NFW尖核
rho_nfw = 1 / np.abs(r_safe)  

# ===================== 5. 绘图（保留所有逻辑） =====================
fig, ax = plt.subplots(figsize=(12, 6))

ax.plot(r_kpc, rho_nfw, label='传统NFW尖核 (ρ∝1/|r|)', color='red', linestyle='--', linewidth=2)
ax.plot(r_kpc, rho_no_theta, label='无θ调整的超尖核 (ρ∝1/r⁴)', color='orange', linestyle='-.', linewidth=2)
ax.plot(r_kpc, rho_mid, label='半θ调整中间线（更靠近蓝线）', color='green', linewidth=3)  # 调整后的绿线
ax.plot(r_kpc, rho_theta, label='有θ调整的平核（你的理论）', color='blue', linewidth=3)

ax.axvline(x=-0.5, color='gray', linestyle=':')
ax.axvline(x=0.5, color='gray', linestyle=':', label="θ过渡半径 |r|=0.5 kpc")
ax.fill_between(r_kpc[np.abs(r_kpc) < 0.5], 0, max(rho_mid)*1.1, color='lightgreen', alpha=0.2, label='中心平核区 (|r|<0.5 kpc)')

ax.set_xlabel('半径 r（kpc）', fontsize=12)
ax.set_ylabel('密度 ρ', fontsize=12)
ax.set_title('暗物质晕密度（r∈[-5,5] kpc，绿线更靠近蓝线）', fontsize=14)
ax.set_xscale('linear')
ax.set_yscale('log')

# 关键调整：缩小Y轴范围，聚焦曲线主要区域（根据你的曲线密度调整）
ax.set_ylim(1e-33, 1e-6)  # 覆盖曲线的核心分布区间，避免“压抑”

ax.legend(fontsize=10)
ax.grid(True, alpha=0.3)

ax.text(-4.5, 1e2, 
        '''θ函数逻辑：
1. arccos参数缩放至[-1,1]
2. arccos结果对2π取模
3. θ = -(1/3)×模值 + 2π/3
中间线：cosθ_mid=0.2×1 + 0.8×cosθ，更靠近蓝线''',
        fontsize=9, bbox=dict(boxstyle='round', facecolor='lightgreen', alpha=0.5))

# 2. 图例：放在图的上方右侧（与信息框并排）
ax.legend(
    loc='upper center',
    bbox_to_anchor=(0.5, 0.95),  # 全局坐标：x=50%（中），y=95%（上）
    fontsize=10,
    frameon=True,
    ncol=3  # 图例分行显示，避免过长
)

plt.tight_layout()
plt.show()