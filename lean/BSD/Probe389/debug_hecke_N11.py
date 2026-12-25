# -*- coding: utf-8 -*-
"""N=11 自检: 确定 weight-2 Hecke 的正确公式.
版本A: T_p.(c:d) = (pc:d) + p*sum_j (c: cj+dp)     [p 在平移项]
版本B: T_p.(c:d) = p*(pc:d) + sum_j (c: cj+dp)     [p 在 {pα,pβ} 项]
期望: T_2 在 H(N) (dim 2) 上特征值含 a_2(11a1) = -2.
"""
import json, time
from fractions import Fraction as F

def norm(c, d, N):
    c %= N; d %= N
    if d == 0:
        return (1, 0)
    return (c * pow(d % N, N - 2, N) % N, 1)

def build(N):
    def modinv(a, m):
        return pow(a % m, m - 2, m)
    reps = [(c, 1) for c in range(N)] + [(1, 0)]
    idx = {r: i for i, r in enumerate(reps)}
    n = len(reps)
    eqs = []
    seen = set()
    for i, (c, d) in enumerate(reps):
        if i in seen:
            continue
        j = idx[norm(-d, c, N)]
        if j != i:
            row = [F(0)] * n
            row[i] = F(1); row[j] = F(1)
            eqs.append(row); seen.add(i); seen.add(j)
        else:
            row = [F(0)] * n
            row[i] = F(1)
            eqs.append(row); seen.add(i)
    for i, (c, d) in enumerate(reps):
        t1 = norm(c + d, -c, N); t2 = norm(d, -c - d, N)
        row = [F(0)] * n
        row[i] = F(1); row[idx[t1]] = F(1); row[idx[t2]] = F(1)
        eqs.append(row)
    def delta_rep(i):
        c, d = reps[i]
        return (0 if c % N == 0 else 1, 0 if d % N == 0 else 1)
    for k in (0, 1):
        eqs.append([F(delta_rep(i)[k]) for i in range(n)])
    # 核
    def gaussian(A):
        rows = [[F(x) for x in row] for row in A]
        m = len(rows); n2 = len(rows[0])
        pivots = []; r = 0
        for c in range(n2):
            piv = None
            for i in range(r, m):
                if rows[i][c] != 0:
                    piv = i; break
            if piv is None:
                continue
            rows[r], rows[piv] = rows[piv], rows[r]
            pv = rows[r][c]
            rows[r] = [x / pv for x in rows[r]]
            for i in range(m):
                if i != r and rows[i][c] != 0:
                    f = rows[i][c]
                    rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
            pivots.append(c); r += 1
            if r == m:
                break
        return rows[:r], pivots
    ech, piv = gaussian(eqs)
    free = [c for c in range(n) if c not in set(piv)]
    ker = []
    for fv in free:
        v = [F(0)] * n
        v[fv] = F(1)
        for row in ech:
            p = None
            for c in range(n):
                if row[c] != 0:
                    p = c; break
            if p in free:
                continue
            s = sum(row[j] * v[j] for j in range(n))
            v[p] = -s / row[p]
        ker.append(v)
    return reps, idx, ker

def hecke_matrix(p, reps, idx, version, N):
    n = len(reps)
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(reps):
        col = [F(0)] * n
        if version == "A":
            for j in range(p):
                col[idx[norm(c, c * j + d * p, N)]] += F(p)
            col[idx[norm(p * c, d, N)]] += F(1)
        elif version == "B":
            for j in range(p):
                col[idx[norm(c, c * j + d * p, N)]] += F(1)
            col[idx[norm(p * c, d, N)]] += F(p)
        else:  # version "C": 无因子 (标准 weight-2, 因 T_p f = p*f(pz) + p^-1*Σ f((z+j)/p))
            for j in range(p):
                col[idx[norm(c, c * j + d * p, N)]] += F(1)
            col[idx[norm(p * c, d, N)]] += F(1)
        for k in range(n):
            M[k][i] = col[k]
    return M

def matmul(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]

def restrict(p, reps, idx, ker, version, N):
    d = len(ker); n = len(reps)
    kerT = [[ker[i][j] for i in range(d)] for j in range(n)]
    G = matmul(ker, kerT)
    aug = [[F(0)] * (2 * d) for _ in range(d)]
    for i in range(d):
        for j in range(d):
            aug[i][j] = G[i][j]
        aug[i][d + i] = F(1)
    rows = [[F(x) for x in row] for row in aug]
    r = 0
    for c in range(d):
        piv = None
        for i in range(r, d):
            if rows[i][c] != 0:
                piv = i; break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(d):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    Ginv = [[rows[i][d + j] for j in range(d)] for i in range(d)]
    Mp = hecke_matrix(p, reps, idx, version, N)
    BMBT = matmul(ker, matmul(Mp, kerT))
    return matmul(Ginv, BMBT)

def main():
    for N in (11, 389):
        reps, idx, ker = build(N)
        print("N =", N, " dim H =", len(ker))
        for ver in ("A", "B", "C"):
            T2 = restrict(2, reps, idx, ker, ver, N)
            # 特征值: 小维度直接解特征多项式? 简化: 检查 ker(T2 - a*I) for a = -2, -1, 1, 0, 3
            for a in (-2, -1, 0, 1, 3):
                d = len(ker)
                A = [[T2[i][j] - (F(a) if i == j else F(0)) for j in range(d)] for i in range(d)]
                # 行梯看秩
                rows = [[F(x) for x in row] for row in A]
                r = 0
                for c in range(d):
                    piv = None
                    for i in range(r, d):
                        if rows[i][c] != 0:
                            piv = i; break
                    if piv is None:
                        continue
                    rows[r], rows[piv] = rows[piv], rows[r]
                    pv = rows[r][c]
                    rows[r] = [x / pv for x in rows[r]]
                    for i in range(d):
                        if i != r and rows[i][c] != 0:
                            f = rows[i][c]
                            rows[i] = [a2 - f * b for a2, b in zip(rows[i], rows[r])]
                    r += 1
                if r < d:
                    print("   version %s: a = %d is eigenvalue (ker dim >= %d)" % (ver, a, d - r))
            tr = sum(T2[i][i] for i in range(len(ker)))
            print("   version %s: tr(T2|H) = %s" % (ver, tr))

if __name__ == "__main__":
    t0 = time.time()
    main()
    print("time %.1fs" % (time.time() - t0))
