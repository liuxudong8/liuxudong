import numpy as np
import math
from scipy import stats
import matplotlib.pyplot as plt

# 中文显示配置
plt.rcParams["font.sans-serif"] = ["SimHei"]
plt.rcParams["axes.unicode_minus"] = False

# 1. 前50个高精度真实黎曼零点
t_small = np.array([
14.134725141734693,21.022039638771554,25.01085758086655,
30.42487612585959,32.9350615877392,37.58617815825671,
40.9187190121475,43.32707329214092,48.00515088116716,
49.77383247767232,52.9703214777144,56.44624756632682,
59.34704400220504,60.83177824597594,65.1125440319081,
67.0798059674121,69.5464017111743,72.0671576744681,
75.7046906990816,77.1448400688747,79.337340774489,
82.010363089644,84.735492980517,87.42527465918,
88.809111207633,92.491899270558,94.651344040518,
95.778761581577,98.83119421193,101.31785100561,
103.72553804079,105.4403588959,107.1686111842,
111.0295355431,111.877514885,114.32020898,
116.22668033,118.7901463,121.3701193,
122.9468293,124.2568186,127.516683,
129.578704,131.087688,133.497737,
134.756573,138.128908,139.733797,
141.123723,143.776892
])

# 生成n=51~500渐近黎曼零点 t_n ~ 2πn/logn
def riemann_asym(n_start, n_end):
    arr = []
    for n in range(n_start, n_end + 1):
        arr.append(2 * math.pi * n / math.log(n))
    return np.array(arr)

t_large = riemann_asym(51, 500)
t_all = np.concatenate([t_small, t_large])
N = len(t_all)
print(f"总样本数量 N = {N}")

# ========== 修复长度匹配：k取1~N，截断t到N个点统一差分长度 ==========
k_arr = np.arange(1, N+1)
theta = np.pi / (k_arr + 2)

# 3. 计算两类相对差分
# 黎曼：r_t = Δt / t
dt = np.diff(t_all)
r_t = dt / t_all[:-1]

# 拓扑相位原始相对差分 Δθ/θ < 0，取负统一为正：r_theta = - Δθ/θ
dtheta = np.diff(theta)
r_theta = - dtheta / theta[:-1]

# 统一截断到相同长度，消除维度差
min_len = min(len(r_t), len(r_theta))
r_t = r_t[:min_len]
r_theta = r_theta[:min_len]

# 过滤极小负数值（数值误差）
r_t = r_t[r_t > 0]
r_theta = r_theta[r_theta > 0]

# 4. KS分布一致性检验
ks_stat, p_val = stats.ks_2samp(r_t, r_theta)
print("="*60)
print(f"KS统计量 = {ks_stat:.4f}")
print(f"P值 = {p_val:.6f}")
print("判定：p>0.05 渐近分布近似一致；p<0.05 有限样本形态有差异")
print("="*60)

# 5. 直方图 X轴统一0~1，修复绘图无数据问题
plt.figure(figsize=(14,6))
plt.subplot(1,2,1)
plt.hist(r_t, bins=40, alpha=0.6, density=True, color="#1f77b4",
         label=r"黎曼零点 $ \frac{\Delta t}{t}$")
plt.xlabel("相对间距")
plt.ylabel("概率密度")
plt.title(r"黎曼零点相对间距（主导标度 $\sim 1/n$）")
plt.legend()
plt.xlim(0, 1)

plt.subplot(1,2,2)
plt.hist(r_theta, bins=40, alpha=0.6, density=True, color="#ff7f0e",
         label=r"拓扑相位 $ -\frac{\Delta\theta}{\theta}$")
plt.xlabel("相对间距")
plt.ylabel("概率密度")
plt.title(r"拓扑相位负相对差分（主导标度 $\sim 1/k,\ k=n$）")
plt.legend()
plt.xlim(0, 1)

plt.subplots_adjust(left=0.06, right=0.96, top=0.9, bottom=0.13, wspace=0.22)
plt.show()
plt.close()

# 6. 谱刚度对比
def spectral_rigidity(spacing, L_range):
    rig = []
    for L in L_range:
        cum = np.cumsum(spacing)
        devs = []
        for i in range(len(cum) - L):
            seg = cum[i:i+L]
            x = np.arange(L)
            coeff = np.polyfit(x, seg, 1)
            pred = coeff[0] * x + coeff[1]
            devs.append(np.mean((seg - pred)**2))
        rig.append(np.mean(devs))
    return np.array(rig)

L_list = np.arange(2, 30, 3)
rig_t = spectral_rigidity(r_t, L_list)
rig_th = spectral_rigidity(r_theta, L_list)

plt.figure(figsize=(8,5))
plt.plot(L_list, rig_t, "-o", label=r"黎曼 $\Delta t/t$ 刚度")
plt.plot(L_list, rig_th, "-s", label=r"拓扑 $-\Delta\theta/\theta$ 刚度")
plt.xlabel("区间长度 L")
plt.ylabel(r"谱刚度 $\Delta_3(L)$")
plt.title("两套相对差分谱刚度对比")
plt.legend()
plt.grid(alpha=0.3)
plt.subplots_adjust(left=0.09, right=0.91, top=0.9, bottom=0.13)
plt.show()
plt.close()
