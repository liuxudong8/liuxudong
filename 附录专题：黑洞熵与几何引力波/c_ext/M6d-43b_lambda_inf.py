# -*- coding: utf-8 -*-
"""
M6d-43b: lambda(J) 的收敛性（含两处自批）
1) DP 精确到 J=120
2) Richardson 外推
3) BM 阶=n/2 的自批：递推是插值型，续算作废
4) 解析线索：theta->0 的分支点 y*=1-1/sqrt2 -> 2ln(2+sqrt2)，但被测度抹平
"""
import math

JMAX = 120
KMAX = 2 * JMAX
dp = [[0] * (KMAX + 1) for _ in range(KMAX + 1)]
dp[0][0] = 1
N = [0] * (JMAX + 1)
for K in range(0, KMAX + 1):
    row = dp[K]
    if not any(row):
        continue
    if K % 2 == 0:
        N[K // 2] = row[0]
    for s, w in [(s, w) for s, w in enumerate(row) if w]:
        for c in range(1, KMAX - K + 1):
            lo, hi = abs(s - c), s + c
            tgt = dp[K + c]
            for sp in range(lo, hi + 1, 2):
                tgt[sp] += w

print("=" * 74)
print("§1  lambda(J)：DP 精确值（N(120) 有 %d 位）" % len(str(N[120])))
print("=" * 74)
print("   J       lam            lam(J)-lam(J-10)")
for J in range(20, JMAX + 1, 10):
    print("  %3d   %.9f    %+.3e" % (J, math.log(N[J]) / J,
                                     math.log(N[J]) / J - math.log(N[J - 10]) / (J - 10)))
print()


def fit(pts, npar):
    n = len(pts)
    A = [[p[i] for i in range(npar)] for p in pts]
    b = [p[npar] for p in pts]
    M = [[sum(A[k][i] * A[k][j] for k in range(n)) for j in range(npar)] for i in range(npar)]
    v = [sum(A[k][i] * b[k] for k in range(n)) for i in range(npar)]
    for i in range(npar):
        p = max(range(i, npar), key=lambda r: abs(M[r][i]))
        M[i], M[p] = M[p], M[i]
        v[i], v[p] = v[p], v[i]
        for r in range(i + 1, npar):
            f = M[r][i] / M[i][i]
            for c in range(i, npar):
                M[r][c] -= f * M[i][c]
            v[r] -= f * v[i]
    x = [0.0] * npar
    for i in range(npar - 1, -1, -1):
        x[i] = (v[i] - sum(M[i][c] * x[c] for c in range(i + 1, npar))) / M[i][i]
    return x


print("=" * 74)
print("§2  Richardson 外推")
print("=" * 74)
for lo in (60, 80, 100):
    pts = [(1.0, 1.0 / J, 1.0 / J ** 2, math.log(N[J]) / J) for J in range(lo, JMAX + 1, 2)]
    c = fit(pts, 3)
    print("  J=%3d..120:  lam_inf = %.6f   (a=%+.3f, b=%+.3f)" % (lo, c[0], c[1], c[2]))
pts = [(1.0, 1.0 / J, 1.0 / J ** 2, 1.0 / J ** 3, math.log(N[J]) / J)
       for J in range(80, JMAX + 1, 2)]
c = fit(pts, 4)
print("  4 参拟合 J=80..120: lam_inf = %.6f  (a=%+.3f, b=%+.3f, d=%+.3f)" % (c[0], c[1], c[2], c[3]))
print()

print("=" * 74)
print("§3  [自批] BM 递推不可用于外推")
print("=" * 74)
print("  BM 在 120 项上给出阶 60 —— 恰为项数的一半，即插值型：")
print("  它必然能精确拟合已知项，但把它的主根当极限会给出 ln(rho)=3.054，")
print("  与直接延伸到 J=2000 的 2.4494 自相矛盾。故 J=2000 那个读数作废。")
print("  教训：BM 的阶必须 << 项数才可信；此处 n/2 已顶到上限。")
print()

print("=" * 74)
print("§4  解析线索（只是上界候选，不是结论）")
print("=" * 74)
ystar = 1.0 - 1.0 / math.sqrt(2.0)
rho = 1.0 / ystar ** 2
print("  theta->0 时 chi_c -> c+1，A(y,0)=1/(1-y)^2-1；A=1 给 y*=%.9f" % ystar)
print("  1/y* = 2+sqrt2 = %.9f，  1/y*^2 = 6+4sqrt2 = %.9f" % (1 / ystar, rho))
print("  候选 lam = 2*ln(2+sqrt2) = %.9f   系数 = %.9f" % (math.log(rho), math.log(rho) / (2 * math.pi)))
print()
print("  但测度 sin^2(theta/2) 在 theta=0 处为零，把该分支点抹平：")
print("  Z(y)=int theta^2/(q+c theta^2) dtheta 在 q->0 时给出 delta/c 的有限值，")
print("  无平方根奇性。故真正的（更强的）奇性在某个 theta>0 处、y*>0.29289，")
print("  即 lam_inf < %.6f。数值 2.3827(J=120)、外推约 2.45，与此相容。" % math.log(rho))
print()

print("=" * 74)
print("§5  判决（与 M6d-43 §3 相同，只是上界换成实测外推值）")
print("=" * 74)
lam_lo = math.log(4) / (2 * math.pi)
lam_hi = 2.45 / (2 * math.pi)
print("  系数区间 = [%.6f, %.6f]，区间宽 %.4f" % (lam_lo, lam_hi, lam_hi - lam_lo))
print("  0.25 在内：%s；距下界 %+.2f%%、距上界 %+.2f%%"
      % (lam_lo < 0.25 < lam_hi, 100 * (0.25 / lam_lo - 1), 100 * (0.25 / lam_hi - 1)))
print("  要凑 1/4 需 lam=2pi=%.4f，比实测外推高 %.2f 倍" % (2 * math.pi, 2 * math.pi / 2.45))
print("  => 判决不变：熵层分辨不出；但'框架从不精确给出 1/4'这一点更硬了")
print("     （最好的情形也是 0.39，偏大 56%；最粗的情形 0.22，偏小 13%）。")
