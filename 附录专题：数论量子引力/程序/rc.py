import numpy as np
import matplotlib.pyplot as plt

# -------------------------- 全局配置 --------------------------
plt.rcParams["font.sans-serif"] = ["SimHei"]
plt.rcParams["axes.unicode_minus"] = False
np.random.seed(42)

# 超参
N_total = 1200
N_c = 300

# 1. 短尺度段 n < N_c：模拟GUE黎曼零点，从n=2起步避开log(1)=0奇点
n_short = np.arange(2, N_c)
def gen_gue_series(n_arr):
    t_base = 2 * np.pi * n_arr / np.log(n_arr)
    t = np.zeros_like(t_base)
    t[0] = t_base[0]
    for i in range(1, len(t_base)):
        dt_raw = t_base[i] - t[i-1]
        if dt_raw < 0.25:
            t[i] = t[i-1] + 0.25 + np.random.rand()*0.6
        else:
            t[i] = t_base[i] + np.random.randn()*0.3
    return t

t_short = gen_gue_series(n_short)
dt_short = np.diff(t_short)
r_short = dt_short / t_short[:-1]
n_r_short = n_short[:-1]

# 过滤无效NaN、inf、负数
mask_valid_short = np.isfinite(r_short) & (r_short > 0)
r_short = r_short[mask_valid_short]
n_r_short = n_r_short[mask_valid_short]

# 2. 长尺度段 n >= N_c：纯拓扑相位
n_long = np.arange(N_c, N_total+1)
theta_long = np.pi / (n_long + 2)
dtheta_long = np.diff(theta_long)
r_long = -dtheta_long / theta_long[:-1]
n_r_long = n_long[:-1]

# 过滤长尺度无效值
mask_valid_long = np.isfinite(r_long) & (r_long > 0)
r_long = r_long[mask_valid_long]
n_r_long = n_r_long

# 打印数值范围，直观确认数据大小
print("GUE短尺度 r_short 最小/最大值：", np.min(r_short), np.max(r_short))
print("拓扑长尺度 r_long 最小/最大值：", np.min(r_long), np.max(r_long))

# -------------------------- 图1：散点总图 --------------------------
plt.figure(figsize=(14,6))
plt.scatter(n_r_short, r_short, c="#2277bb", s=8, alpha=0.6,
            label=rf"$n<N_c,\ r\ll r_c$：GUE随机排斥（早期物质/黎曼谱）")
plt.scatter(n_r_long, r_long, c="#dd5522", s=8, alpha=0.7,
            label=rf"$n >= N_c,\ r\gg r_c$：确定性拓扑长程有序")
plt.axvline(x=N_c, c="black", ls="--", lw=1.5, label=rf"临界分界 $N_c={N_c}$（相变尺度 $r_c$）")

plt.xlabel("序列序号 n（从小到大 = 尺度由小到大）", fontsize=12)
plt.ylabel(r"归一化相对间距 $\frac{\Delta x}{x}$", fontsize=12)
plt.title(r"小n(GUE素数型随机排斥) —— $r_c$相变分界 —— 大n(拓扑长程$1/k$有序)", fontsize=13)
plt.legend(fontsize=11)
plt.grid(alpha=0.3)
plt.subplots_adjust(left=0.06, right=0.96, top=0.92, bottom=0.11)
plt.show()
plt.close()

# -------------------------- 图2：短尺度GUE直方图 --------------------------
plt.figure(figsize=(10,5))
plt.hist(r_short, bins=40, density=True, alpha=0.7, color="#2277bb", range=(0, 0.2))
plt.xlabel(r"相对间距 $\frac{\Delta t}{t}$")
plt.ylabel("概率密度")
plt.title(rf"$n<{N_c}$ 短尺度：GUE能级排斥\n极小间距被抑制，早期物质像素数随机")
plt.xlim(0, 0.2)
plt.grid(alpha=0.2)
plt.subplots_adjust(left=0.08, right=0.94, top=0.9, bottom=0.13)
plt.show()
plt.close()

# -------------------------- 图3：拓扑直方图（放大1000倍线性坐标） --------------------------
plt.figure(figsize=(10,5))
r_long_scaled = r_long * 1000
plt.hist(r_long_scaled, bins=100, density=True, alpha=0.7, color="#dd5522")
plt.xlabel(r"相对间距 $-\frac{\Delta\theta}{\theta} \times 10^3$")
plt.ylabel("概率密度")
plt.title(rf"$n >= {N_c}$ 长尺度：确定性拓扑分布\n大量极小间距堆积，长程$1/k$有序")
plt.grid(alpha=0.2)
plt.subplots_adjust(left=0.08, right=0.94, top=0.9, bottom=0.13)
plt.show()
plt.close()

# -------------------------- 统计输出 --------------------------
print("="*70)
print(f"【短尺度 n < {N_c} GUE段 统计特征】")
print(f"样本总数: {len(r_short)}")
print(f"平均相对间距: {np.mean(r_short):.4f}")
print(f"极小间距(<0.05)占比: {np.sum(r_short<0.05)/len(r_short):.2%}")
print("-"*70)
print(f"【长尺度 n ≥ {N_c} 拓扑有序段 统计特征】")
print(f"样本总数: {len(r_long)}")
print(f"平均相对间距: {np.mean(r_long):.6f}")
print(f"极小间距(<0.005)占比: {np.sum(r_long<0.005)/len(r_long):.2%}")
print("="*70)
