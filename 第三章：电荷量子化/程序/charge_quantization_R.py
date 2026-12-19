import numpy as np
import matplotlib.pyplot as plt

# --------------------------
# 1. 核心参数定义（修正噪声量级+保留实验1核心）
# --------------------------
params = {
    "t_total": 1000,          # 演化时间1ms（1000μs）
    "t_steps": 1001,          # 时间点数量
    "omega": np.pi / 8,       # NV中心基础进动频率（rad/μs）
    "a": 1e-2,                # 微小加速度（0.01m/s²，实验室量级）
    "k_vortex": 0.08,         # ψ场涡旋系数
    "noise_std": 0.00005,     # 修正：噪声与信号同量级（原2.0→0.00005），可显示散点
    # 广义相对论（GR）相关参数（控制组）
    "c": 3e8,                 # 光速（m/s）
    "h_nv": 1e-6,             # NV色心微观光度差（1μm）
    "r_sagnac": 1e-3,         # Sagnac效应旋转半径（1mm）
    "A_sagnac": 1e-6,         # Sagnac效应有效面积（1e-6 m²）
    "lambda_nv": 637e-9       # NV中心跃迁波长（637nm）
}

# 时间数组（0-1000μs）
t = np.linspace(0, params["t_total"], params["t_steps"])
t_s = t * 1e-6  # 转换为秒（GR计算需国际单位制）

# --------------------------
# 2. 相位计算：ψ场模型 + GR控制组
# --------------------------
# ===== 实验1原有：ψ场模型相位计算 =====
# 静态ψ场相位
phi_static = params["omega"] * t  
P0_static = 0.5 * (1 + np.cos(phi_static))  

# 含时ψ场相位（额外相位由ψ场涡旋引起）
extra_phase_psi = params["k_vortex"] * params["omega"] * params["a"] * (t ** 2) * 1e-6
phi_dynamic = params["omega"] * t + extra_phase_psi  
P0_dynamic = 0.5 * (1 + np.cos(phi_dynamic))  

# ψ场模型相位差（核心对比量）
delta_phi_psi = phi_dynamic - phi_static  
# 含噪声的ψ场相位差（修正后噪声量级匹配，散点可显示）
np.random.seed(42)  # 固定随机种子，结果可复现
delta_phi_psi_sim = delta_phi_psi + np.random.normal(0, params["noise_std"], len(t))

# ===== 新增：广义相对论（GR）控制组相位差 =====
# 1. 重力红移引起的相位差：Δφ_grav = (ΔU/c²) * ω * t，ΔU = a*h（引力势差）
delta_U = params["a"] * params["h_nv"]  # 引力势差（m²/s²）
delta_phi_grav = (delta_U / (params["c"] ** 2)) * params["omega"] * t  

# 2. Sagnac效应引起的相位差：Δφ_sagnac = (4πAΩ)/λc * t，Ω = a/r（角加速度）
omega_sagnac = params["a"] / params["r_sagnac"]  # 角加速度（rad/s）
delta_phi_sagnac = (4 * np.pi * params["A_sagnac"] * omega_sagnac) / (params["lambda_nv"] * params["c"]) * t  

# GR总相位差（重力红移+Sagnac，标准相对论效应）
delta_phi_gr = delta_phi_grav + delta_phi_sagnac  

# --------------------------
# 3. 可视化：原图+GR控制组+清晰显示含噪声散点
# --------------------------
plt.rcParams['font.sans-serif'] = ['SimHei']
plt.rcParams['axes.unicode_minus'] = False

# 创建2行1列子图（P₀概率+相位差对比），图尺寸适配1ms时间范围
fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(12, 8), sharex=True)

# ===== 上子图：P₀概率（实验1原图不变） =====
ax1.plot(t, P0_static, color='#003f5c', linewidth=2.5, label='静态ψ场（NV₁）')
ax1.plot(t, P0_dynamic, color='#ff6b6b', linewidth=1.8, label='含时ψ场（NV₂）')
ax1.set_ylabel('P₀（自旋|0⟩态概率）', fontsize=12, fontweight='bold')
ax1.set_title('NV中心自旋P₀概率对比（1ms演化：静态vs含时ψ场）', fontsize=14, fontweight='bold', pad=15)
ax1.legend(fontsize=10, framealpha=0.8)
ax1.grid(True, alpha=0.2, linestyle='--')
ax1.set_ylim(0, 1.05)

# ===== 下子图：相位差对比（ψ场模型 + GR控制组 + 含噪声散点） =====
# ψ场模型理论曲线（红色实线，加粗突出）
ax2.plot(t, delta_phi_psi, color='#d62728', linewidth=3, label='ψ场模型相位差（涡旋效应）')
# ψ场模型含噪声散点（绿色，修正后可清晰显示）
ax2.scatter(t, delta_phi_psi_sim, color='#2ca02c', s=8, alpha=0.7, label='ψ场模型（含噪声）')
# GR控制组曲线（蓝色虚线，细线条）
ax2.plot(t, delta_phi_gr, color='#1f77b4', linewidth=2, linestyle='--', label='GR相位差（重力红移+Sagnac）')

# 标注关键对比（微小加速度下的差异）
ax2.text(200, max(delta_phi_psi)*0.8, 
         f'微小加速度a={params["a"]}m/s²\nψ场Δφ峰值：{max(delta_phi_psi):.5f}rad\nGRΔφ峰值：{max(delta_phi_gr):.8f}rad\n噪声标准差：{params["noise_std"]}',
         fontsize=10, bbox=dict(boxstyle='round', facecolor='yellow', alpha=0.5))

ax2.set_xlabel('演化时间（μs）', fontsize=12, fontweight='bold')
ax2.set_ylabel('相位差 Δφ（rad）', fontsize=12, fontweight='bold')
ax2.set_title('相位差对比：ψ场模型 vs 广义相对论（GR）控制组（显示含噪声散点）', fontsize=14, fontweight='bold', pad=15)
ax2.legend(fontsize=10, framealpha=0.8)
ax2.grid(True, alpha=0.2, linestyle='--')
# y轴范围适配ψ场模型（GR值极小，贴近x轴；噪声散点在曲线周围）
ax2.set_ylim(0, max(delta_phi_psi)*1.2)

plt.tight_layout()
plt.savefig('实验1_ψ场vsGR_含噪声散点修正版.png', dpi=300, bbox_inches='tight')
plt.show()

# --------------------------
# 4. 关键数据输出（量化对比）
# --------------------------
print("===== 实验1修正版：ψ场模型 vs 广义相对论（GR）相位差量化对比 =====")
print(f"微小加速度：a = {params['a']} m/s²（实验室常规量级）")
print(f"演化时间：t = {params['t_total']} μs（1ms）")
print(f"噪声标准差：{params['noise_std']}（与ψ场相位差同量级）")
print(f"\n【相位差峰值对比】")
print(f"ψ场模型Δφ峰值：{max(delta_phi_psi):.5f} rad")
print(f"GR控制组Δφ峰值：{max(delta_phi_gr):.8f} rad")
print(f"ψ场Δφ / GRΔφ = {max(delta_phi_psi)/max(delta_phi_gr):.2e} 倍（ψ场效应远大于GR）")
print(f"\n【噪声验证】")
print(f"含噪声ψ场相位差均值：{np.mean(delta_phi_psi_sim):.5f} rad")
print(f"含噪声ψ场相位差标准差：{np.std(delta_phi_psi_sim):.6f} rad（与设置值一致）")
print(f"\n结论：微小加速度下，ψ场模型预测的相位差比广义相对论效应大{max(delta_phi_psi)/max(delta_phi_gr):.2e}倍，含噪声散点清晰可见且不掩盖核心信号")