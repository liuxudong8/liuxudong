# -*- coding: utf-8 -*-
"""
M7c-38  增长率 s 的第一段：n=1（2 个四面体）与 n=2（4 个四面体）

M0-9 的口径：
    W_n = 长度 n 的【可容许】组装数，s = lim (1/n) ln W_n
    "一块" = 2 个四面体，故 n=1 <-> T=2，n=2 <-> T=4。
    可容许 = V=1 + 每条棱价数 6 + 每个切点类大小 6 + 链接是流形
             = "正则理想三角剖分"（四形状皆正则，边、角各凑满 2*pi）

为什么"组合"只能是"加四面体"：这些复形全胶合（cusp 是截断边界，不是自由面），
没有自由面可拼两块。所以唯一无参数读法是"四面体数翻倍"。

枚举：最小未胶合面优先，四面体编号 = 生成顺序 => 每个带编号剖分恰好生成一次。
剪枝（类只增不减，故剪枝安全；两条流形判据已在 m003/m004 上验过）：
    (a) 棱类 > 6、切点类 > 6 -> 回退
    (b) 链接边类 > 2 -> 回退（每条链接边恰被 2 个链接三角形共享）
    (c) 同一链接三角形的 3 条边必须异类
    (d) 层数必须 = T

执行：
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-38_growth.py 2
    & "C:\\Program Files\\Python310\\python.exe" -u M7c-38_growth.py 4
"""
import os, sys, time
from itertools import permutations
from collections import Counter

OUT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "output", "M7c-38_growth.txt")
_buf = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); _buf.append(s)

FACES = [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]
EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
EIDX = {e: i for i, e in enumerate(EDGES)}


def parity(p):
    s, seen = 1, [False] * len(p)
    for i in range(len(p)):
        if seen[i]:
            continue
        j, L = i, 0
        while not seen[j]:
            seen[j] = True
            j = p[j]
            L += 1
        if L % 2 == 0:
            s = -s
    return s


EVEN3 = [p for p in permutations(range(3)) if parity(p) > 0]
ROOTMODE = os.environ.get("ROOTMODE", "both")

# ---- 槽位偏移（每 12 个槽属一个四面体） ----
CS = [[None] * 4 for _ in range(4)]      # 切点：CS[i][j]
LS = {}                                   # 链接边：LS[(i,a,b)]
for i in range(4):
    rest = [x for x in range(4) if x != i]
    for k, j in enumerate(rest):
        CS[i][j] = i * 3 + k
    k = 0
    for u in range(3):
        for w in range(u + 1, 3):
            LS[(i, rest[u], rest[w])] = i * 3 + k
            k += 1

LTRIS = []                                # LTRIS[t*4+i] -> 3 个槽偏移
for i in range(4):
    rest = [x for x in range(4) if x != i]
    LTRIS.append([LS[(i, rest[0], rest[1])], LS[(i, rest[0], rest[2])],
                  LS[(i, rest[1], rest[2])]])

# ---- 预计算每个 (f, f2, p) 的槽位对 ----
PAIR = {}
for f in range(4):
    A = FACES[f]
    for f2 in range(4):
        B = FACES[f2]
        for p in EVEN3:
            img = {A[u]: B[p[u]] for u in range(3)}
            vp = [(a, img[a]) for a in A]
            ep = []
            for u in range(3):
                for w in range(u + 1, 3):
                    a, b = A[u], A[w]
                    ia, ib = img[a], img[b]
                    ep.append((EIDX[(a, b)], EIDX[(min(ia, ib), max(ia, ib))]))
            cp = []
            for i in A:
                for j in A:
                    if i != j:
                        cp.append((CS[i][j], CS[img[i]][img[j]]))
            lp = []
            for i in A:
                rest = [x for x in A if x != i]
                a, b = rest[0], rest[1]
                ia, ib = img[a], img[b]
                lp.append((LS[(i, a, b)], LS[(img[i], min(ia, ib), max(ia, ib))]))
            PAIR[(f, f2, p)] = (vp, ep, cp, lp, tuple(A),
                                tuple(FACES[f2]), img)


class UF2:
    __slots__ = ("p", "mem", "hist")

    def __init__(self, n):
        self.p = list(range(n))
        self.mem = [[i] for i in range(n)]
        self.hist = []

    def f(self, x):
        while self.p[x] != x:
            x = self.p[x]
        return x

    def u(self, a, b):
        ra, rb = self.f(a), self.f(b)
        if ra == rb:
            self.hist.append(None)
            return
        if len(self.mem[ra]) < len(self.mem[rb]):
            ra, rb = rb, ra
        nrb = len(self.mem[rb])
        self.p[rb] = ra
        self.mem[ra].extend(self.mem[rb])
        self.mem[rb] = []
        self.hist.append((rb, ra, nrb))

    def undo(self):
        h = self.hist.pop()
        if h is None:
            return
        rb, ra, nrb = h
        self.mem[rb] = self.mem[ra][-nrb:]
        del self.mem[ra][-nrb:]
        self.p[rb] = rb


class Enum:
    def __init__(self, T, cap=0):
        self.T = T
        self.nV, self.nE, self.nC, self.nL = 4 * T, 6 * T, 12 * T, 12 * T
        self.nodes = 0
        self.found = []
        self.cap = cap
        self.t0 = time.time()
        self.hit_cap = False

    def run(self):
        self.dfs({}, 1, UF2(self.nV), UF2(self.nE), UF2(self.nC), UF2(self.nL), 0)

    def dfs(self, fm, n, vuf, euf, cuf, luf, idx):
        self.nodes += 1
        if self.nodes % 3000000 == 0:
            P("    ... 节点 %d，已过 %.0f s，可容许 %d"
              % (self.nodes, time.time() - self.t0, len(self.found)))
        if self.cap and self.nodes > self.cap:
            self.hit_cap = True
            return
        if idx == 0 and ROOTMODE != "none":
            # 根对称性（不损一般性）：面 (0,0) 的对面只有两类
            #   (i) 自胶合到本四面体的另一面 —— 用 S4 重标号把那一面搬到面 1
            #   (ii) 新建一个四面体 —— 用其顶点点重标号把被胶面搬到面 0、旋转取恒等
            if ROOTMODE in ("both", "self1"):
                for p in EVEN3:
                    self.try_glue(fm, n, vuf, euf, cuf, luf, 0, 0, 0, 0, 1,
                                  PAIR[(0, 1, p)], False)
            else:
                for p in EVEN3:
                    self.try_glue(fm, n, vuf, euf, cuf, luf, 0, 0, 0, 0, 1,
                                  PAIR[(0, 1, p)], False)
                for ff in (2, 3):
                    for p in EVEN3:
                        self.try_glue(fm, n, vuf, euf, cuf, luf, 0, 0, 0, 0, ff,
                                      PAIR[(0, ff, p)], False)
            if n < self.T:
                if ROOTMODE in ("both", "newid"):
                    self.try_glue(fm, n, vuf, euf, cuf, luf, 0, 0, 0, 1, 0,
                                  PAIR[(0, 0, EVEN3[0])], True)
                else:
                    for ff in range(4):
                        for p in EVEN3:
                            self.try_glue(fm, n, vuf, euf, cuf, luf, 0, 0, 0, 1, ff,
                                          PAIR[(0, ff, p)], True)
            return
        lim = 4 * n
        while idx < lim and (idx >> 2, idx & 3) in fm:
            idx += 1
        if idx >= lim:
            self.check(fm, n, vuf, euf, cuf, luf)
            return
        t, f = idx >> 2, idx & 3
        for tt in range(n):
            base = tt << 2
            for ff in range(4):
                if (tt, ff) in fm or (tt == t and ff == f):
                    continue
                for p in EVEN3:
                    self.try_glue(fm, n, vuf, euf, cuf, luf, idx, t, f, tt, ff,
                                  PAIR[(f, ff, p)], False)
        if n < self.T:
            for ff in range(4):
                for p in EVEN3:
                    self.try_glue(fm, n, vuf, euf, cuf, luf, idx, t, f, n, ff,
                                  PAIR[(f, ff, p)], True)

    def try_glue(self, fm, n, vuf, euf, cuf, luf, idx, t, f, t2, f2, pre, new):
        vp, ep, cp, lp, A, B, img = pre
        fm[(t, f)] = (t2, f2, img)
        fm[(t2, f2)] = (t, f, {v: k for k, v in img.items()})
        o1, o2 = 12 * t, 12 * t2
        b1 = t << 2
        b2 = t2 << 2
        ok = True
        nv = ne = nc = nl = 0
        for a, ia in vp:
            vuf.u(b1 + a, b2 + ia); nv += 1
        for e1, e2 in ep:
            euf.u(6 * t + e1, 6 * t2 + e2); ne += 1
            if len(euf.mem[euf.f(6 * t + e1)]) > 6:
                ok = False
        if ok:
            for k1, k2 in cp:
                cuf.u(o1 + k1, o2 + k2); nc += 1
            for r in {cuf.f(o1 + k1) for k1, _ in cp}:
                if len(cuf.mem[r]) > 6:
                    ok = False
                    break
        if ok:
            for k1, k2 in lp:
                luf.u(o1 + k1, o2 + k2); nl += 1
                if len(luf.mem[luf.f(o1 + k1)]) > 2:
                    ok = False
                    break
        if ok:
            for k1, k2 in lp:
                if len({luf.f(o1 + x) for x in LTRIS[k1 // 3]}) != 3:
                    ok = False
                    break
                if len({luf.f(o2 + x) for x in LTRIS[k2 // 3]}) != 3:
                    ok = False
                    break
        if ok:
            self.dfs(fm, n + (1 if new else 0), vuf, euf, cuf, luf, idx + 1)
        for _ in range(nl):
            luf.undo()
        for _ in range(nc):
            cuf.undo()
        for _ in range(ne):
            euf.undo()
        for _ in range(nv):
            vuf.undo()
        del fm[(t, f)]
        del fm[(t2, f2)]

    def check(self, fm, n, vuf, euf, cuf, luf):
        if n != self.T:
            return
        if len({vuf.f(x) for x in range(4 * n)}) != 1:
            return
        if any(len(cuf.mem[cuf.f(x)]) != 6 for x in range(12 * n)):
            return
        if any(len(euf.mem[euf.f(x)]) != 6 for x in range(6 * n)):
            return
        if any(len(luf.mem[luf.f(x)]) != 2 for x in range(12 * n)):
            return
        if not link_ok(fm, n):
            return
        self.found.append(dict(fm))


def link_ok(fm, T):
    """顶点链接的欧拉数判据（36n 口径）：chi = 0"""
    tris = [(t, i) for t in range(T) for i in range(4)]
    sides = [(t, i, j) for (t, i) in tris for j in range(4) if j != i]

    def partner(s):
        t, i, j = s
        if (t, j) not in fm:
            return None
        t2, j2, img = fm[(t, j)]
        if i not in img:
            return None
        return (t2, img[i], j2)

    seen, ne = set(), 0
    for s in sides:
        if s in seen:
            continue
        p = partner(s)
        if p is None or p == s or partner(p) != s:
            return False
        seen.add(s)
        seen.add(p)
        ne += 1
    uf = UF2(4 * T * 4)

    def cid(t, i, a):
        return (4 * t + i) * 4 + a

    for (t, f), (t2, f2, img) in fm.items():
        if t > t2 or (t == t2 and f > f2):
            continue
        A = FACES[f]
        for i in A:
            for a in A:
                if i != a:
                    uf.u(cid(t, i, a), cid(t2, img[i], img[a]))
    used = set()
    for (t, i, j) in sides:
        for a in range(4):
            if a != i and a != j:
                used.add(uf.f(cid(t, i, a)))
    return len(used) - ne + len(tris) == 0


def isomorphic(fm1, fm2, T):
    if len(fm1) != len(fm2):
        return False
    for t0 in range(T):
        for v0 in permutations(range(4)):
            lab = {0: (t0, v0)}
            ok = True
            stack = [0]
            while stack and ok:
                t = stack.pop()
                t2_, vs = lab[t]
                for f in range(4):
                    if (t, f) not in fm1 or (t2_, vs[f]) not in fm2:
                        ok = False
                        break
                    a2, b2, img1 = fm1[(t, f)]
                    c2, d2, img2 = fm2[(t2_, vs[f])]
                    inv1 = {v: k for k, v in img1.items()}
                    cand = {}
                    for v in FACES[b2]:
                        cand[v] = img2[vs[inv1[v]]]
                    if len(set(cand.values())) != 3:
                        ok = False
                        break
                    arr = [None] * 4
                    for k, v in cand.items():
                        arr[k] = v
                    li = [x for x in range(4) if arr[x] is None]
                    lo = [x for x in range(4) if x not in set(cand.values())]
                    if len(li) != 1 or len(lo) != 1:
                        ok = False
                        break
                    arr[li[0]] = lo[0]
                    vperm = tuple(arr)
                    if sorted(vperm[x] for x in FACES[b2]) != sorted(FACES[d2]):
                        ok = False
                        break
                    if a2 in lab:
                        if lab[a2] != (c2, vperm):
                            ok = False
                            break
                    else:
                        lab[a2] = (c2, vperm)
                        stack.append(a2)
            if ok and len(lab) == T:
                return True
    return False


def tetgraph_sig(fm, T):
    E = [(t, t2) for (t, f), (t2, f2, img) in fm.items() if t <= t2]
    best = None
    for sg in permutations(range(T)):
        s = tuple(sorted((min(sg[a], sg[b]), max(sg[a], sg[b])) for a, b in E))
        if best is None or s < best:
            best = s
    return best


def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    P("=" * 78)
    P("M7c-38 增长率 s 的第一段   T = %d 个四面体（n = %d 块）" % (T, T // 2))
    P("=" * 78)
    t0 = time.time()
    E = Enum(T, cap)
    E.run()
    dt = time.time() - t0
    P("")
    P("[A] 枚举")
    P("    根口径(ROOTMODE): %s" % ROOTMODE)
    P("    生成节点数 : %d%s" % (E.nodes, "  （触顶，未穷尽）" if E.hit_cap else ""))
    P("    可容许原始数: %d" % len(E.found))
    P("    用时       : %.1f s" % dt)
    P("")
    if not E.found:
        P("    => 本层可容许组装为 0，W = 0。")
        return
    buckets = {}
    for fm in E.found:
        buckets.setdefault(tetgraph_sig(fm, T), []).append(fm)
    reps = []
    for sig, lst in sorted(buckets.items()):
        loc = []
        for fm in lst:
            if not any(isomorphic(fm, r, T) for r in loc):
                loc.append(fm)
        reps.extend(loc)
    P("[B] 同构类")
    P("    四面体图分桶数 = %d" % len(buckets))
    P("    同构类数       = %d   （平均每类 %.2f 个原始描述）"
      % (len(reps), len(E.found) / len(reps)))
    P("")
    from mpmath import mp, log
    mp.dps = 20
    if T == 2:
        P("[C] 校准（36n：48 个原始 / 2 类）")
        P("    W_1 = %d   S_1 = ln W_1 = %.6f" % (len(reps), log(len(reps))))
        P("    判定：%s" % ("一致 ✓" if len(reps) == 2 and len(E.found) == 48 else "不一致 ✗"))
    else:
        W1, W2 = 2, len(reps)
        P("[C] 增长率")
        P("    W_1 (n=1) = %d      S_1 = %.6f    s_1 = %.6f" % (W1, log(W1), log(W1)))
        P("    W_2 (n=2) = %d      S_2 = %.6f    s_2 = %.6f"
          % (W2, log(W2), log(W2) / 2))
        P("    第一段斜率 S_2 - S_1 = %.6f" % (log(W2) - log(W1)))
        P("    s 的二点估计 = %.6f" % (log(W2) / 2))


if __name__ == "__main__":
    main()
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    if len(_buf) > 3:
        open(OUT, "a", encoding="utf-8").write("\n".join(_buf) + "\n")
