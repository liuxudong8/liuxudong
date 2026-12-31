# -*- coding: utf-8 -*-
"""M7c-48 probe2  打印 8 个决定性面配对的槽结构（脱离枚举序号也能复现）"""
import os, sys

def matchings(items):
    if not items: yield []; return
    a = items[0]
    for i in range(1, len(items)):
        b = items[i]; rest = items[1:i] + items[i+1:]
        for m in matchings(rest): yield [(a, b)] + m

T = 2
M = list(matchings([(t, f) for t in range(T) for f in range(4)]))
print(f"共 {len(M)} 种面配对\n")
labeled = {52: "m003", 71: "m003", 88: "m003", 97: "m003",
           59: "m004", 68: "m004", 85: "m004", 104: "m004"}
for i in sorted(labeled):
    pairs = ", ".join(f"t{a[0]}f{a[1]}~t{b[0]}f{b[1]}" for a, b in M[i])
    print(f"mi={i:3d} → {labeled[i]} : {pairs}")
