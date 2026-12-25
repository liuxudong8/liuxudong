# -*- coding: utf-8 -*-
"""N=11: 打印 T_2 限制矩阵 (version C), 手算特征值."""
import time
from fractions import Fraction as F

N = 11

def norm(c, d, N):
    c %= N; d %= N
    if d == 0:
        return (1, 0)
    return (c * pow(d % N, N - 2, N) % N, 1)

def build(N):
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

import math

def roundf(x):
    """C roundf 语义: round half away from zero."""
    return int(math.copysign(math.floor(abs(x) + 0.5), x))

def heilbronn_cremona(p):
    """Sage HeilbronnCremona(p) 矩阵集 [a,b,c,d] = [[a,b],[c,d]], det = p."""
    if p == 2:
        return [[1, 0, 0, 2], [2, 0, 0, 1], [2, 1, 0, 1], [1, 0, 1, 2]]
    L = [[1, 0, 0, p]]
    # 注意 Sage 用 Python 的 -p//2 (向下取整), 与 C 不同 — 照抄 Sage
    for r in range(-(p // 2), p // 2 + 1):
        x1, x2, y1, y2 = p, -r, 0, 1
        a, b = -p, r
        L.append([x1, x2, y1, y2])
        while b:
            q = roundf(a / b)
            c = a - b * q
            a, b = -b, c
            x3 = q * x2 - x1
            x1, x2 = x2, x3
            y3 = q * y2 - y1
            y1, y2 = y2, y3
            L.append([x1, x2, y1, y2])
    return L

def hecke_matrix(p, reps, idx, N):
    n = len(reps)
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(reps):
        col = [F(0)] * n
        for h in heilbronn_cremona(p):
            a, b, cc, dd = h
            # (c,d) 行向量右乘 [[a,b],[cc,dd]] = (c*a+d*cc, c*b+d*dd)
            u = c * a + d * cc
            v = c * b + d * dd
            col[idx[norm(u, v, N)]] += F(1)
        for k in range(n):
            M[k][i] = col[k]
    return M

def matmul(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]

def main():
    reps, idx, ker = build(N)
    d = len(ker); n = len(reps)
    print("reps:", n, " dim H:", d)
    for i, (c, d0) in enumerate(reps):
        pass
    # 打印核基 (非零分量)
    for j in range(d):
        nz = [(i, ker[j][i]) for i in range(n) if ker[j][i] != 0]
        print("B[%d]:" % j, nz)

    kerT = [[ker[i][j] for i in range(d)] for j in range(n)]
    G = matmul(ker, kerT)
    print("G =", G)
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
    print("Ginv =", Ginv)
    print("G*Ginv =", matmul(G, Ginv))

    for p in (2, 3):
        Mp = hecke_matrix(p, reps, idx, N)
        BMBT = matmul(ker, matmul(Mp, kerT))
        Tk = matmul(Ginv, BMBT)
        print("T_%d|H =" % p, Tk)
        tr = Tk[0][0] + Tk[1][1]
        det = Tk[0][0] * Tk[1][1] - Tk[0][1] * Tk[1][0]
        print("   char poly: x^2 - (%s) x + (%s)" % (tr, det))

if __name__ == "__main__":
    t0 = time.time()
    main()
    print("time %.1fs" % (time.time() - t0))
