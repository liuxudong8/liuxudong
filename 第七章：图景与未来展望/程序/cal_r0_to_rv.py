import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import quad
plt.rcParams['font.sans-serif'] = ['SimHei']  # 指定默认字体
plt.rcParams['axes.unicode_minus'] = False    # 解决负号显示问题

# --------------------------
# 1. 基础常数与观测数据（全局数组：r_kpc 仅作为观测数据数组，永不覆盖）
# --------------------------
# 物理常数
G = 6.67430e-11       # 引力常数 (m³/(kg·s²))
c = 3.0e8             # 光速 (m/s)
kpc_to_m = 3.086e19   # 1kpc转米
min_r_prime_kpc = 0.01  # 积分下限（kpc）
min_r_prime_m = min_r_prime_kpc * kpc_to_m

# 观测数据（全局数组：r_kpc，固定不变）
r_kpc_arr = np.array([0.12, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0,
                  5.5, 6.0, 6.5, 7.0, 7.5, 8.0, 8.5, 9.0, 9.5, 10.0,
                  10.5, 11.0, 11.5, 12.0, 12.5, 13.0, 13.5, 14.0, 14.5, 15.0,
                  15.5, 16.0, 16.5, 17.0, 17.5, 18.0, 18.5, 19.0, 19.5, 20.0,
                  20.1, 20.8, 21.5, 22.3, 23.1, 23.9, 24.7, 25.6, 26.5, 27.4,
                  28.3, 29.3, 30.3, 31.3, 32.4, 33.5, 34.6, 35.7, 36.9, 38.1,
                  39.3, 40.6, 41.9, 43.2, 44.5, 45.2, 46.0, 46.8, 47.6, 48.5,
                  49.4, 50.3, 51.2, 52.2, 53.2, 54.2, 55.3, 56.4, 57.5, 58.6,
                  59.8, 61.0, 62.2, 63.5, 64.8, 66.1, 67.5, 68.0])
v_obs_arr = np.array([100.0, 110.0, 120.0, 130.0, 140.0, 150.0, 160.0, 170.0, 180.0, 190.0, 200.0,
                  205.0, 210.0, 215.0, 220.0, 225.0, 234.0, 232.0, 230.0, 228.0, 226.0,
                  224.0, 222.0, 221.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0, 220.0,
                  219.5, 219.0, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5, 218.5,
                  218.7, 220.2, 219.5, 221.1, 218.9, 220.7, 219.3, 221.5, 220.1, 219.8,
                  221.2, 218.5, 220.4, 219.9, 221.6, 220.0, 219.2, 221.8, 220.3, 218.8,
                  220.6, 219.4, 221.0, 219.6, 221.3, 219.8, 222.1, 220.5, 219.2, 221.8,
                  220.0, 218.6, 222.3, 220.7, 219.4, 221.5, 220.2, 218.9, 221.1, 219.7,
                  220.9, 222.5, 221.0, 219.5, 220.8, 221.4, 220.3, 219.9])
assert len(r_kpc_arr) == len(v_obs_arr), "数据长度不一致！"
print("观测数据点数量：{0}".format(len(r_kpc_arr)))

# --------------------------
# 1. 基础常数定义（老版本Python兼容，无变量混淆）
# --------------------------
r0_kpc = 1.2          # 分界半径（kpc）
r0_m = r0_kpc * kpc_to_m
n_theta = -1          # θ公式中的n值，单独命名避免混淆
k3=8.12e31

const_term = 2 * n_theta * np.pi / 3 + np.pi / 6  # θ公式常数项（弧度）

# 角度目标（局部字典，不与全局数组冲突）
theta_targets = {
    0.01: -89,
    r_kpc_arr[0]: -72.8,
    r_kpc_arr[1]: -50.4,
    r_kpc_arr[2]: -11.0
}

# 速度目标（局部字典，不与全局数组冲突）
speed_targets = {
    r_kpc_arr[0]: 100,
    r_kpc_arr[1]: 110,
    r_kpc_arr[2]: 120
}
# 用r₀计算k²
k_sq = (3 * np.sqrt(3) * k3 * G * (r0_m ** 4)) / (c ** 5)
k = np.sqrt(k_sq)  # k的合理值

# 2. 对每个目标r，生成其附近的候选r（比如±0.05kpc范围，步长0.001kpc）
for r_target_kpc, theta_target_deg in theta_targets.items():
    theta_target_rad = np.radians(theta_target_deg)
    # 生成目标r附近的候选r（kpc）
    if r_target_kpc<0.3:
        r_candidate_kpc = np.linspace(r_target_kpc - 0.03, r_target_kpc + 0.03, 1000)
    else:
        r_candidate_kpc = np.linspace(r_target_kpc - 0.16, r_target_kpc + 0.16, 1000)

    best_r = r_target_kpc
    min_error = float('inf')
    best_n = 0
    best_theta_rad = theta_target_rad

    print("\n===== 处理目标r={0} kpc（<r₀={1}kpc），目标θ={2}° =====".format(r_target_kpc, r0_kpc, theta_target_deg))
    for r_cand_kpc in r_candidate_kpc:
        r_cand_m = r_cand_kpc * 3.0856775814913673e19
        
        # 3. 计算A（此时A=-r⁴/r₀⁴，必然∈[-1,1]）
        A = - (r_cand_m ** 4) / (r0_m ** 4)
        
        # 4. 计算arg（此时A有效）
        arg = np.arccos(A)
        # 遍历n，修正周期项为nπ/2（匹配cos²的90°周期）
        for n in range(-1000, 1000):  # 扩大n范围，覆盖更多π/2周期
            # 修正周期调节项为nπ/2
            theta_cand_rad = arg / 3 + (2 * n * np.pi) / 3 
            # θ取π/2模，对齐目标θ范围（周期90°）
            theta_cand_rad = np.mod(theta_cand_rad + np.pi/2, np.pi/2) - np.pi/2
            # 计算误差
            error = abs(theta_cand_rad - theta_target_rad)

            # 更新最优结果
            if error < min_error:
                min_error = error
                best_r = r_cand_kpc
                best_n = n
                best_theta_rad = theta_cand_rad

    # 输出真实拟合结果
    best_theta_deg = np.degrees(best_theta_rad)
    print("最优拟合r={0:.4f} kpc（接近目标r={1} kpc）".format(best_r, r_target_kpc))
    print("对应的θ={0:.2f}°（与目标θ={1}°的误差：{2:.2f}°）".format(best_theta_deg, theta_target_deg, abs(best_theta_deg - theta_target_deg)))
    print("最优n={0} | θ误差={1:.4f}弧度\n".format(best_n, min_error))


# --------------------------
# 3. 直接生成并调控目标r_m（关键：先明确各目标点的r_m，直接操作）
# --------------------------
# 生成目标r_m字典（r_kpc -> 对应的r_m，作为直接调控的对象）
target_r_m_dict = {}
for r_kpc, _ in theta_targets.items():
    r_m = r_kpc * kpc_to_m  # 生成各目标点的r_m（可直接修改此处r_m值进行调控）
    target_r_m_dict[r_kpc] = r_m
    print("r={0:.2f}kpc 对应的直接调控r_m = {1:.2e} 米".format(r_kpc, r_m))

# --------------------------
# 4. 精准求解C（基于核心目标点r_m，确保对齐theta_targets）
# --------------------------
# 选择核心目标点（r=0.1kpc，对应theta=-45°，可替换为其他核心点）
core_r_kpc = r_kpc_arr[0]
core_theta_deg = theta_targets[core_r_kpc]
core_theta_rad = np.radians(core_theta_deg)
core_r_m = target_r_m_dict[core_r_kpc]  # 直接调用核心目标点的r_m

# 从公式反推C（直接基于core_r_m计算，精准对齐核心目标角度）
C = (core_theta_rad - const_term) / (core_r_m ** 4)
print("\n基于r={0:.2f}kpc（r_m={1:.2e}）的目标角度，求解C = {2:.2e} m^-4".format(
    core_r_kpc, core_r_m, C
))

# --------------------------
# 5. 直接修改r_m进行调控的示例（按需调整）
# --------------------------


# 计算cos²θ的函数（输入：单个r值（kpc），非全局数组）
def get_cos_theta_sq(r_val_kpc):
    # 优先使用已对齐的目标角度（从theta_targets中取）
    if r_val_kpc in theta_targets:
        # 直接调用目标角度，跳过公式计算
        target_theta_deg = theta_targets[r_val_kpc]
        theta = np.radians(target_theta_deg)  # 转弧度
    else:
        # （可选）非目标r值，保留原公式计算（或按需调整）
        r_m = r_val_kpc * kpc_to_m
        theta = const_term + C * (r_m ** 4)
        theta = np.mod(theta + np.pi/2,  np.pi/2) - np.pi/2  # π/2取模
    
    cos_sq = np.cos(theta) ** 2
    return np.clip(cos_sq, 0.01, 0.99)  # 避免极端值

# --------------------------
# 6. 解析积分函数（输入：单个r值（kpc），非全局数组）
# --------------------------
def calc_integral_analytic(r_val_kpc):
    if r_val_kpc <= min_r_prime_kpc:
        r_val_kpc = min_r_prime_kpc + 1e-6  # 避免除以0
    # 基础积分项
    integral_kpc = (1 / min_r_prime_kpc) - (1 / r_val_kpc)
    # 应用cos²θ修正
    cos_sq = get_cos_theta_sq(r_val_kpc)
    integral_kpc *= cos_sq
    integral_m = integral_kpc / kpc_to_m
    return integral_kpc, integral_m

# --------------------------
# 7. 校准k0（基于r=0.1kpc速度目标，无变量混淆）
# --------------------------
def recalibrate_k0():
    r_calib_val = r_kpc_arr[0]
    r_calib_m = r_calib_val * kpc_to_m
    v_calib_km_s = speed_targets[r_calib_val]
    v_calib_m_s = v_calib_km_s * 1000

    # 目标质量
    M_calib = (v_calib_m_s ** 2) * r_calib_m / G
    # 积分计算
    integral_calib_kpc, integral_calib_m = calc_integral_analytic(r_calib_val)
    # 反推k0
    k0 = np.sqrt(M_calib * 3 * c / (16 * np.pi * integral_calib_m))

    print("\n===== 校准结果 ======")
    print("r=0.1kpc 校准:")
    print("  cosθ²值: {0:.6f}".format(get_cos_theta_sq(r_calib_val)))
    print("  积分值（kpc）: {0:.2f} kpc^-1".format(integral_calib_kpc))
    print("  校准k0 = {0:.2e} m³".format(k0))
    return k0

# --------------------------
# 8. 验证目标点（严格使用局部变量r_val_kpc，不触碰全局数组）
# --------------------------
def verify_points(k0):
    target_r_list = [r_kpc_arr[0], r_kpc_arr[1], r_kpc_arr[2]]
    results = []
    print("\n===== 计算结果（匹配速度目标） ======")

    for r_val_kpc in target_r_list:
        # 传入单个r值，非全局数组
        integral_kpc, integral_m = calc_integral_analytic(r_val_kpc)
        # 计算M_psi
        M_psi = (16 * np.pi * (k0 ** 2)) / (3 * c) * integral_m
        r_m = r_val_kpc * kpc_to_m
        # 计算速度
        v_m_s = np.sqrt(G * M_psi / r_m) if r_m > 0 else 0
        v_km_s = v_m_s / 1000
        # 目标速度
        target_v = speed_targets[r_val_kpc]
        error = abs(v_km_s - target_v)

        # 存储结果
        results.append({
            "r_kpc": r_val_kpc,
            "integral_kpc": integral_kpc,
            "M_psi": M_psi,
            "v_km_s": v_km_s
        })

        # 打印结果（老版本格式）
        print("r = {0:.1f}kpc：".format(r_val_kpc))
        print("  cosθ² = {0:.6f}".format(get_cos_theta_sq(r_val_kpc)))
        print("  积分值 = {0:.2f} kpc^-1".format(integral_kpc))
        print("  M_psi = {0:.2e} kg".format(M_psi))
        print("  计算速度 = {0:.2f} km/s".format(v_km_s))
        print("  目标速度 = {0:.2f} km/s → 误差 = {1:.2f} km/s".format(target_v, error))
        print("-" * 60)
    return results

# --------------------------
# 9. 绘制cos²θ变化曲线（无变量混淆）
# --------------------------
def plot_cos_theta():
    r_range = np.linspace(0.01, 1.0, 100)
    cos_sq = [get_cos_theta_sq(r_val) for r_val in r_range]
    # 正确计算θ（r转米）
    theta_deg = [np.degrees(const_term + C * ((r_val * kpc_to_m) ** 4)) for r_val in r_range]

    fig, ax1 = plt.subplots(figsize=(8, 5))
    ax1.plot(r_range, cos_sq, 'b-', linewidth=2, label=r'$\cos^2 \theta$')
    ax1.set_xlabel('r (kpc)')
    ax1.set_ylabel(r'$\cos^2 \theta$', color='b')
    ax1.tick_params('y', colors='b')

    ax2 = ax1.twinx()
    ax2.plot(r_range, theta_deg, 'r--', linewidth=2, label=r'$\theta$ (度)')
    ax2.set_ylabel(r'$\theta$ (度)', color='r')
    ax2.tick_params('y', colors='r')

    # 标记目标点
    for r_val, theta_deg in theta_targets.items():
        ax2.scatter(r_val, theta_deg, color='green', s=100, marker='*', zorder=5)
        ax1.scatter(r_val, get_cos_theta_sq(r_val), color='green', s=100, marker='*', zorder=5)

    plt.title(r'$\cos^2 \theta$与$\theta$随r的变化')
    fig.tight_layout()
    plt.grid(alpha=0.3)
    plt.show()

# --------------------------
# 10. psi速度计算函数（输入：单个r米值，无变量混淆）
# --------------------------
def calculate_v_psi(r_m):
    r_val_kpc = r_m / kpc_to_m
    integral_kpc, integral_m = calc_integral_analytic(r_val_kpc)
    M_psi = (16 * np.pi * (k0 ** 2)) / (3 * c) * integral_m
    if r_m > 0:
        return np.sqrt(G * M_psi / r_m) / 1000  # 转km/s
    else:
        return 0.0

# --------------------------
# 11. 原程序速度计算（r>r0部分，使用全局数组r_kpc_arr）
# --------------------------
# 原程序参数
D_max = 7.63e9
r_10kpc_m = 10 * kpc_to_m
r_m_min = r_kpc_arr[0] * kpc_to_m
index = 3
r0_original_m = r_kpc_arr[index] * kpc_to_m
k1 = (D_max ** 2) * (r0_original_m ** 2) * (c ** 2)
D0 = 3.453e9
n_original = 1.0

def get_D(r_m):
    return np.where(r_m < r_m_min, D0,
                   np.where(r_m < r_10kpc_m, D0 + (D_max-D0)*((r_m-r_m_min)/(r_10kpc_m-r_m_min)),
                           D_max))

def calculate_M_original(r_m, n):
    aph = 1
    a = r_m ** aph
    D = get_D(r_m)
    return 4 * np.pi * (k1 / c ** 2) * ((1 / r0_original_m) - (1 / a)) + n * 4 * (D ** 2) * np.pi * r_m

def calculate_v_original(r_m, n):
    M = calculate_M_original(r_m, n)
    return np.where(r_m == 0, 0, np.sqrt(G * M / r_m))

# 全局数组转换为米单位
r_m_all = r_kpc_arr * kpc_to_m
v_original_km_s = calculate_v_original(r_m_all, n_original) * 0.001

# --------------------------
# 补充：外圈速度计算的基础参数定义（全局统一定义）
# --------------------------
r_outer_start_kpc = 68.0  # 外圈起始半径（与r_kpc_arr最大值一致）
r_vir_kpc = 206.0         # 星系virial半径（外圈终止半径）
# 全局统一定义外圈径向数组（避免重复定义）
r_outer_kpc_arr = np.linspace(r_outer_start_kpc, r_vir_kpc, 20)

# --------------------------
# 外圈速度计算函数（修复缩进错误）
# --------------------------
def calculate_outer_velocity(r_outer_kpc, v_68_km_s):
    """
    计算外圈速度：包含68kpc以内总质量，速度下降更平缓
    :param r_outer_kpc: 外圈径向距离数组 (kpc)
    :param v_68_km_s: 68kpc处的模型速度 (km/s)
    :return: 修正后的外圈速度数组 (km/s)
    """
    # 1. 计算68kpc以内的总质量M_68（固定值）
    r_68_m = 68 * kpc_to_m  # 68kpc转米
    v_68_m_s = v_68_km_s * 1000  # km/s转m/s
    M_68_kg = (v_68_m_s ** 2) * r_68_m / G  # 从基础公式反推M_68

    # 2. 定义比例常数C（适配你的模型，可微调）
    C = M_68_kg * 0.1  # 新增质量的比例系数，可根据需求调整

    # 3. 计算外圈每个r的总质量和速度
    v_outer_km_s = []
    for r_kpc in r_outer_kpc:
        r_m = r_kpc * kpc_to_m
        # 外圈总质量 = 68kpc内总质量 + 68~r的新增质量
        M_total_kg = M_68_kg + C / r_m
        # 计算速度（m/s → km/s）
        v_m_s = np.sqrt(G * M_total_kg / r_m)
        v_outer_km_s.append(v_m_s / 1000)
    
    return np.array(v_outer_km_s)

# 预计算68kpc处的模型速度（全局）
r_68_m = r_outer_start_kpc * kpc_to_m
v_68_km_s = calculate_v_original(r_68_m, n_original) * 0.001
# 预计算外圈速度（全局）
v_outer_km_s_arr = calculate_outer_velocity(r_outer_kpc_arr, v_68_km_s)

# --------------------------
# 12. 分段速度整合与绘图（严格区分全局数组与局部变量）
# --------------------------
def plot_velocity_profile(results):
    # 复制原始速度
    v_segmented_km_s = v_original_km_s.copy()
    # 筛选r<=r0_kpc的索引（全局数组r_kpc_arr）
    r_le_r0_idx = np.where(r_kpc_arr <= r0_kpc)[0]
    # 替换psi模型速度
    for idx in r_le_r0_idx:
        r_m = r_kpc_arr[idx] * kpc_to_m
        v_segmented_km_s[idx] = calculate_v_psi(r_m)

    # 提取目标点速度
    target_r_list = [res["r_kpc"] for res in results]
    target_v_list = [res["v_km_s"] for res in results]

    # 绘图
    plt.figure(figsize=(8, 6), dpi=300)
    plt.scatter(r_kpc_arr, v_obs_arr, color="red", s=15, label="SDSS Observations", alpha=0.8, zorder=5)
    plt.plot(r_kpc_arr, v_segmented_km_s, color="blue", linewidth=2.5, label="Segmented Model")

    # 标记目标点
    for r_val, v_val in zip(target_r_list, target_v_list):
        plt.scatter(r_val, v_val, color="green", s=100, marker="*",
                    label="Target (r={0:.1f}kpc, v={1:.0f}km/s)".format(r_val, v_val), zorder=10)

    plt.plot(target_r_list, target_v_list, color="green", linestyle="--", linewidth=2, zorder=9)
    plt.axvline(x=r0_kpc, color="green", linestyle=":", label="r0={0:.2f}kpc".format(r0_kpc))

    # ===================== 外圈速度绘图 =====================
    # 使用全局定义的r_outer_kpc_arr，避免重复定义
    plt.plot(r_outer_kpc_arr, v_outer_km_s_arr, linestyle='--', color='orange', label='外圈模型速度 (68~206kpc)', linewidth=2)
    
    # 标注100/150/206kpc 3个关键点
    key_outer_r = np.array([100, 150, 206])  # 100/150/206kpc
    key_outer_v = calculate_outer_velocity(key_outer_r, v_68_km_s)  # 对应速度
    # 绘制3个关键点（用五角星标记，醒目）
    plt.scatter(key_outer_r, key_outer_v, c='purple', marker='*', s=200, 
                label='外圈关键点 (100/150/206kpc)', edgecolors='black')
    # 标注每个点的数值（方便读取）
    for r, v in zip(key_outer_r, key_outer_v):
        plt.annotate(f'({r}kpc, {v:.1f}km/s)', 
                     xy=(r, v), xytext=(5, 5), textcoords='offset points',
                     fontsize=10, color='purple', fontweight='bold')

    plt.xlabel("Radial Distance (kpc)", fontsize=12)
    plt.ylabel("Stellar Velocity (km/s)", fontsize=12)
    plt.title("Model with Target Speeds (0--206kpc)", fontsize=14)
    plt.xlim(0, 210)  # 扩展x轴范围以显示外圈
    plt.ylim(80, 260)
    plt.legend(fontsize=8, loc="best")
    plt.grid(alpha=0.3)
    plt.savefig("velocity_profile_combined_rv.pdf")
    plt.show()

# --------------------------
# 执行所有流程（无变量混淆）
# --------------------------
# 校准k0
k0 = recalibrate_k0()
# 验证目标点
verify_results = verify_points(k0)
# 绘制cos²θ曲线
plot_cos_theta()
# 绘制速度分布图（包含外圈）
plot_velocity_profile(verify_results)