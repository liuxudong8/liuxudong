# -*- coding: utf-8 -*-
"""调试: T_p 是否保持核; Ginv 是否正确; 直接检查 T_2 的小性质."""
import json, time
from fractions import Fraction as F

N = 389

def modinv(a, m):
    return pow(a % m, m - 2, m)

def norm(c, d):
    c %= N; d %= N
    if d == 0:
        return (1, 0)
    return (c * modinv(d, N) % N, 1)

def load_ker():
    with open(r"C:\proj2\BSD\Probe389\msymbols_ker.json", "r", encoding="utf-8") as f:
        data = json.load(f)
    reps = [tuple(x) for x in data["reps"]]
    ker = [[F(x) for x in row] for row in data["ker"]]
    return reps, ker

def build_idx(reps):
    idx = {}
    for i, (c, d) in enumerate(reps):
        idx[(c, d)] = i
    return idx

def hecke_matrix(p, reps, idx):
    n = len(reps)
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(reps):
        col = [F(0)] * n
        for j in range(p):
            t = norm(c, c * j + d * p)
            col[idx[t]] += F(p)
        t2 = norm(p * c, d)
        col[idx[t2]] += F(1)
        for k in range(n):
            M[k][i] = col[k]
    return M

def matmul(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]

def gaussian(A):
    rows = [[F(x) for x in row] for row in A]
    m = len(rows); n = len(rows[0])
    pivots = []
    r = 0
    for c in range(n):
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
        pivots.append(c)
        r += 1
        if r == m:
            break
    return rows[:r], pivots

def main():
    reps, ker = load_ker()
    idx = build_idx(reps)
    n = len(reps); d = len(ker)
    print("n =", n, " d =", d)

    # G = B B^T, 验证 G 满秩且 Ginv 正确
    kerT = [[ker[i][j] for i in range(d)] for j in range(n)]
    G = matmul(ker, kerT)
    aug = [[F(0)] * (2 * d) for _ in range(d)]
    for i in range(d):
        for j in range(d):
            aug[i][j] = G[i][j]
        aug[i][d + i] = F(1)
    ech, _ = gaussian(aug)
    Ginv = [[ech[i][d + j] for j in range(d)] for i in range(d)]
    check = matmul(G, Ginv)
    maxerr = max(abs(check[i][j] - (F(1) if i == j else F(0))) for i in range(d) for j in range(d))
    print("max |G*Ginv - I| =", maxerr)

    # T_p 保持核? 检查 Mp * B[j] 与关系+delta 方程的内积
    # 重建关系方程: 2-term, 3-term, delta (与 l11_msymbols.py 一致)
    eqs = []
    seen = set()
    for i, (c, d) in enumerate(reps):
        if i in seen:
            continue
        t = norm(-d, c)
        j = idx[t]
        if j != i:
            row = [F(0)] * n
            row[i] = F(1); row[j] = F(1)
            eqs.append(row); seen.add(i); seen.add(j)
        else:
            row = [F(0)] * n
            row[i] = F(1)
            eqs.append(row); seen.add(i)
    for i, (c, d) in enumerate(reps):
        t1 = norm(c + d, -c); t2 = norm(d, -c - d)
        row = [F(0)] * n
        row[i] = F(1); row[idx[t1]] = F(1); row[idx[t2]] = F(1)
        eqs.append(row)
    # delta 分量
    def delta_rep(i):
        c, d = reps[i]
        return (0 if c % N == 0 else 1, 0 if d % N == 0 else 1)
    for k in (0, 1):
        eqs.append([F(delta_rep(i)[k]) for i in range(n)])

    for p in (2, 3, 5, 7, 11):
        Mp = hecke_matrix(p, reps, idx)
        bad = 0
        for j in range(d):
            v = [sum(Mp[k][l] * ker[j][l] for l in range(n)) for k in range(n)]
            for row in eqs:
                s = sum(row[k] * v[k] for k in range(n))
                if s != 0:
                    bad += 1
        print("p =", p, " kernel-preservation violations:", bad)
        # T_p 的 trace 在 H(N) 上
        BMBT = matmul(ker, matmul(Mp, kerT))
        Tk = matmul(Ginv, BMBT)
        tr = sum(Tk[i][i] for i in range(d))
        print("   tr(T_%d | H) = %s" % (p, tr))

if __name__ == "__main__":
    t0 = time.time()
    main()
    print("time %.1fs" % (time.time() - t0))
