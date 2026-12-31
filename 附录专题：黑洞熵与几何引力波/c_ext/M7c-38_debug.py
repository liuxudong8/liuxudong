# -*- coding: utf-8 -*-
"""M7c-38_debug  校准 T=2：三种同构口径对撞，找出哪一个与 36n 的 48/2 一致"""
import os, sys
from itertools import permutations
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util as _il
_spec = _il.spec_from_file_location(
    "g38", os.path.join(os.path.dirname(os.path.abspath(__file__)), "M7c-38_growth.py"))
G = _il.module_from_spec(_spec)
_spec.loader.exec_module(G)

T = 2
FACES = G.FACES


def key(fm):
    return tuple(sorted((k, v[0], v[1], tuple(sorted(v[2].items()))) for k, v in fm.items()))


def relabel(fm, sigma, vs):
    out = {}
    for (t, f), (t2, f2, img) in fm.items():
        nf = vs[t][f]
        nf2 = vs[t2][f2]
        out[(sigma[t], nf)] = (sigma[t2], nf2,
                               {vs[t][a]: vs[t2][img[a]] for a in FACES[f]})
    return out


def canon_bruteforce(fm):
    sigs = list(permutations(range(T)))
    vps = list(permutations(range(4)))
    best = None
    for sg in sigs:
        for combo in __import__("itertools").product(vps, repeat=T):
            k = key(relabel(fm, sg, {t: combo[t] for t in range(T)}))
            if best is None or k < best:
                best = k
    return best


def link_ok(fm, vslot):
    """36n 的顶点链接欧拉数判据（chi = 0，环面）"""
    tris = [(t, i) for t in range(T) for i in range(4) if 4 * t + i in vslot]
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
    cuf = G.UF(4 * T * 4)

    def cid(t, i, a):
        return (4 * t + i) * 4 + a
    for t in range(T):
        for f in range(4):
            if (t, f) not in fm:
                continue
            t2, f2, img = fm[(t, f)]
            A = FACES[f]
            for i in A:
                for a in A:
                    if i != a:
                        cuf.u(cid(t, i, a), cid(t2, img[i], img[a]), None)
    used = set()
    for (t, i, j) in sides:
        for a in range(4):
            if a != i and a != j:
                used.add(cuf.f(cid(t, i, a)))
    return len(used) - ne + len(tris) == 0


E = G.Enum(T)
E.run()
print("原始（根化）描述数:", len(E.found))
print()

# 顶点类只有 1 个时，vslot = 全部
vslot = set(range(4 * T))
ok_l = [fm for fm in E.found if link_ok(fm, vslot)]
print("加 link_ok 后:", len(ok_l))
print()

for name, lst in (("未过滤", E.found), ("link_ok", ok_l)):
    # 口径 A：我的传播同构
    reps = []
    for fm in lst:
        if not any(G.isomorphic(fm, r, T) for r in reps):
            reps.append(fm)
    # 口径 B：暴力最小 key
    groups = defaultdict(list)
    for fm in lst:
        groups[canon_bruteforce(fm)].append(fm)
    print("%-8s 类数: 传播法 = %d   暴力法 = %d" % (name, len(reps), len(groups)))
    print("         暴力法各类大小:", sorted((len(v) for v in groups.values()), reverse=True))
    # 传播法是否与暴力法一致（把暴力类当作真值）
    truth = {}
    for gi, (k, v) in enumerate(groups.items()):
        for fm in v:
            truth[id(fm)] = gi
    bad = 0
    for a in range(len(lst)):
        for b in range(a + 1, len(lst)):
            same_t = truth[id(lst[a])] == truth[id(lst[b])]
            same_m = G.isomorphic(lst[a], lst[b], T)
            if same_t != same_m:
                bad += 1
    print("         传播法与暴力法判定不一致的对数:", bad, "/", len(lst) * (len(lst) - 1) // 2)
    print()
