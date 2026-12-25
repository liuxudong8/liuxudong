# -*- coding: utf-8 -*-
"""
Hecke 算子与 389a1 特征向量 (weight 2, Gamma_0(389)).

T_p 作用 (weight 2, p 不整除 N):
    T_p . (c:d) = sum_{j=0}^{p-1} norm(c, c*j + d*p)  +  norm(p*c, d)

在核空间 H(N) (dim 64) 上限制, 找公共特征向量:
    T_2 = -2, T_3 = -2, T_5 = -3  (389a1)
自检: T_7 = -5, T_11 = -4, T_13 = -3, T_17 = -6, T_19 = 5.
输出: 核基 B 上的特征向量 w (64 坐标) -> v = B^T w (390 坐标, 保存在 json).
"""
import json, time, math
from fractions import Fraction as F

N = 389
A_P = {2: -2, 3: -2, 5: -3, 7: -5, 11: -4, 13: -3, 17: -6, 19: 5}  # 389a1 已知

def roundf(x):
    return int(math.copysign(math.floor(abs(x) + 0.5), x))

def heilbronn_cremona(p):
    """Sage HeilbronnCremona(p) 矩阵集 [a,b,c,d] = [[a,b],[c,d]], det = p."""
    if p == 2:
        return [[1, 0, 0, 2], [2, 0, 0, 1], [2, 1, 0, 1], [1, 0, 1, 2]]
    L = [[1, 0, 0, p]]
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
    """T_p 在 390 基上的矩阵 (列 = T_p . rep_i 的展开).
    T_p . (c:d) = Σ_{M ∈ HeilbronnCremona(p)} norm((c,d)·M), 无 p 因子."""
    n = len(reps)
    M = [[F(0)] * n for _ in range(n)]
    for i, (c, d) in enumerate(reps):
        col = [F(0)] * n
        for h in heilbronn_cremona(p):
            a, b, cc, dd = h
            u = c * a + d * cc
            v = c * b + d * dd
            col[idx[norm(u, v)]] += F(1)
        for k in range(n):
            M[k][i] = col[k]
    return M

def matvec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

def matmul(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]

def kernel_basis(rows_echelon, ncols):
    pivots = []
    for row in rows_echelon:
        for c in range(ncols):
            if row[c] != 0:
                pivots.append(c); break
    free = [c for c in range(ncols) if c not in set(pivots)]
    basis = []
    for fv in free:
        v = [F(0)] * ncols
        v[fv] = F(1)
        for row in rows_echelon:
            p = None
            for c in range(ncols):
                if row[c] != 0:
                    p = c; break
            if p in free:
                continue
            s = sum(row[j] * v[j] for j in range(ncols))
            v[p] = -s / row[p]
        basis.append(v)
    return basis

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
    n = len(reps); d = len(ker)  # 64
    print("reps:", n, " ker dim:", d)

    # 度量矩阵 G = B B^T (64x64)
    G = matmul(ker, [[ker[i][j] for i in range(d)] for j in range(n)])
    kerT = [[ker[i][j] for i in range(d)] for j in range(n)]   # n x d
    # 限制 T_p 到核: T_ker = G^{-1} B M_p B^T
    Ginv_rows, _ = gaussian([[G[i][j] for j in range(d)] for i in range(d)])
    # 从行梯求逆: 增广法
    aug = [[F(0)] * (2 * d) for _ in range(d)]
    for i in range(d):
        for j in range(d):
            aug[i][j] = G[i][j]
        aug[i][d + i] = F(1)
    ech, _ = gaussian(aug)
    Ginv = [[ech[i][d + j] for j in range(d)] for i in range(d)]

    def restrict(p):
        Mp = hecke_matrix(p, reps, idx)
        BMBT = matmul(ker, matmul(Mp, [[ker[i][j] for i in range(d)] for j in range(n)]))
        return matmul(Ginv, BMBT)

    T = {p: restrict(p) for p in sorted(A_P)}
    for p in sorted(A_P):
        print("T_%d restricted ok" % p)

    # 公共特征向量: (T_2 + 2I)x = 0
    def add_scaled(Tp, s):
        return [[Tp[i][j] + (F(s) if i == j else F(0)) for j in range(d)] for i in range(d)]

    # 找 (T2+2I) 核
    ech2, piv2 = gaussian(add_scaled(T[2], 2))
    ker2 = kernel_basis(ech2, d)
    print("dim ker(T2+2I):", len(ker2))
    # 限制 T3-(-2)I, T5-(-3)I 于 ker2, 找公共零空间
    def restrict_to(basis, Tp):
        r = len(basis)
        M = [[F(0)] * r for _ in range(r)]
        for i in range(r):
            col = matvec(Tp, basis[i])
            # 投影回 basis: 用 Gram 度量
            pass
        return M
    # 直接: 在 ker2 上检查 T3, T5 是否 = -2, -3 倍(即 ker2 是否 1 维)
    if len(ker2) == 1:
        v2 = ker2[0]
        for p in (3, 5, 7, 11, 13, 17, 19):
            t = matvec(T[p], v2)
            # t 应 = a_p * v2
            ratio = t[0] / v2[0] if v2[0] != 0 else None
            ok = all(t[i] == A_P[p] * v2[i] for i in range(d))
            print("check T_%d: ratio=%s ok=%s" % (p, ratio, ok))
        # v2 即核坐标特征向量
        v = matvec([[ker[i][j] for i in range(d)] for j in range(n)], v2)
        # 保存
        with open(r"C:\proj2\BSD\Probe389\hecke_eig.json", "w", encoding="utf-8") as f:
            json.dump({"w": [str(x) for x in v2], "v": [str(x) for x in v]}, f, ensure_ascii=False)
        print("saved hecke_eig.json (w in ker-coords, v in 390-coords)")
        # 也输出 v 的非零个数与第一非零
        nz = [(i, v[i]) for i in range(n) if v[i] != 0]
        print("v nonzero entries:", len(nz), " first:", nz[0][:1])
    else:
        # 堆叠方程: (T2+2I)x=0, (T3+2I)x=0, (T5+3I)x=0 在 64 核坐标下
        rows = []
        for p, s in [(2, 2), (3, 2), (5, 3)]:
            M = add_scaled(T[p], s)
            for i in range(d):
                rows.append(M[i][:])
        ech_comb, piv_comb = gaussian(rows)
        comb_ker = kernel_basis(ech_comb, d)
        print("dim common kernel (T2+2I,T3+2I,T5+3I):", len(comb_ker))
        if len(comb_ker) == 1:
            w64 = comb_ker[0]
            v390 = matvec(kerT, w64)
            all_ok = True
            for p, a in A_P.items():
                t = matvec(T[p], w64)
                ok = all(t[i] == a * w64[i] for i in range(d))
                all_ok = all_ok and ok
                print("  check T_%d == %d * w: %s" % (p, a, ok))
            with open(r"C:\proj2\BSD\Probe389\hecke_eig.json", "w", encoding="utf-8") as f:
                json.dump({"w": [str(x) for x in w64], "v": [str(x) for x in v390],
                           "all_ok": all_ok}, f, ensure_ascii=False)
            nz = [(i, v390[i]) for i in range(n) if v390[i] != 0]
            print("saved hecke_eig.json  v nonzero:", len(nz), " all_ok:", all_ok)
        else:
            # 在公共核上打印全部 T_p 特征值
            dk = len(comb_ker)
            comb_kerT = [[comb_ker[i][j] for i in range(dk)] for j in range(d)]
            Gk = matmul(comb_ker, matmul(G, comb_kerT))
            augk = [[F(0)] * (2 * dk) for _ in range(dk)]
            for i in range(dk):
                for j in range(dk):
                    augk[i][j] = Gk[i][j]
                augk[i][dk + i] = F(1)
            eck, _ = gaussian(augk)
            Gkinv = [[eck[i][dk + j] for j in range(dk)] for i in range(dk)]
            for p in sorted(A_P):
                Mk = matmul(Gkinv, matmul(comb_ker, matmul(G, matmul(T[p], comb_kerT))))
                print("  T_%d on common kernel:" % p, Mk)
            print("公共特征向量仍不唯一, 需确认是否两个 newform 共享特征值")

if __name__ == "__main__":
    t0 = time.time()
    main()
    print("time %.1fs" % (time.time() - t0))
