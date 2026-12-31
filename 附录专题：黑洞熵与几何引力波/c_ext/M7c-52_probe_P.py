# -*- coding: utf-8 -*-
"""M7c-52 探针 3：枚举器的"不许跳号"约束 —— P_T 到底是多少？

DFS 总是胶"最小未胶槽"，四面体按生成顺序编号，所以一张表的编号必须满足：
按 (lab,f) 字典序走，槽 (lab,f) 的伙伴若是尚未创建的体，它的号必须正好 = 已创建数，
即"不许跳号"。满足这条的编号个数记作 P_T。m = P_T * 4^T * C / |Aut|。
"""
import itertools
import snappy, tkinter
tkinter.Tk = None

def tab_of(name):
    M = snappy.Manifold(name)
    gd = M._get_tetrahedra_gluing_data()
    T = len(gd)
    tab = {}
    for t in range(T):
        adj, perms = gd[t]
        for f in range(4):
            tab[(t, f)] = (adj[f], perms[f][f])
    return T, tab

def count_P(T, tab):
    """数满足'不许跳号'的编号 σ；σ 是 号->抽象体 的双射"""
    tot = 0
    for sig in itertools.permutations(range(T)):
        # sig[lab] = abstract tet
        created = {sig[0]}
        ok = True
        for lab in range(T):
            for f in range(4):
                a = sig[lab]
                a2 = tab[(a, f)][0]
                if a2 in created:
                    continue
                if a2 == sig[len(created)]:
                    created.add(a2)
                else:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            tot += 1
    return tot

for name in ('m003', 'm004', 'm206', 'm207', 's955', 's956', 's957', 's958', 's960', 's961'):
    T, tab = tab_of(name)
    print("%-6s T=%d  P_T=%d" % (name, T, count_P(T, tab)))
