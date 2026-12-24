import numpy as np
# predicted envelope of the two-sector product: 0.5*|cos(t) + cos(g*t)|
for g in (0.5, 1/3, 0.127):
    t = np.linspace(0.0, 6*np.pi, 2000001)
    f = 0.5*np.abs(np.cos(t) + np.cos(g*t))
    # local maxima
    mx = [f[i] for i in range(1, len(t)-1) if f[i] > f[i-1] and f[i] > f[i+1]]
    # zero depths: minima between consecutive maxima
    mn = [f[i] for i in range(1, len(t)-1) if f[i] < f[i-1] and f[i] < f[i+1]]
    print(f"gamma={g:.4f}: max sequence {['%.3f'%v for v in mx[:8]]}")
    print(f"            min sequence {['%.2e'%v for v in mn[:8]]}")
# single sector reference
t = np.linspace(0, 6*np.pi, 2000001)
f1 = np.abs(np.cos(t))
mx1 = [f1[i] for i in range(1, len(t)-1) if f1[i] > f1[i-1] and f1[i] > f1[i+1]]
print("single sector max sequence", ["%.3f" % v for v in mx1[:8]])

d = np.load(r'H:\lean\work\bh_entropy_benchmark\output\dense_lambda_run.npz')
js = d["js"]; Y = np.abs(d["re"] + 1j*d["im"]) * js**6
print("\nmeasured Y=|A|j^6:")
for j, y in zip(js, Y):
    print(f"  j={j:2d}  Y={y:.4e}", end="")
    if j % 4 == 0: print()
print()
pk = [(js[i], Y[i]) for i in range(1, len(Y)-1) if Y[i] > Y[i-1] and Y[i] > Y[i+1] and js[i] >= 8]
print("measured peaks (j>=8):", ["j=%d Y=%.3e" % p for p in pk])
print("peak height ratios:", ["%.3f" % (pk[i+1][1]/pk[i][1]) for i in range(len(pk)-1)])