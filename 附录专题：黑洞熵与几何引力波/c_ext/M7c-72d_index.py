# -*- coding: utf-8 -*-
"""M7c-72d　确认 census 的 index 顺序与前缀边界，并精确扫 ntet=5（走 census，不简化）。"""

import snappy

c = snappy.OrientableCuspedCensus
print("total = %d" % len(c))

print("== index 顺序抽查 ==")
for i in (0, 1, 100, 300, 410, 414, 415, 420, 500, 600, 1000, 1366, 1367, 1400, 2000):
    M = c[i]
    print("  i=%-6d %-10s ntet=%-2d cusps=%d"
          % (i, M.name(), M.num_tetrahedra(), M.num_cusps()))

print("")
print("== 精确扫 index 0..600 的 ntet 分布（不简化） ==")
cnt = {}
for i in range(0, 600):
    M = c[i]
    nt = M.num_tetrahedra()
    cnt[nt] = cnt.get(nt, 0) + 1
    if i % 150 == 0:
        print("  ... i=%d  %s" % (i, dict(sorted(cnt.items()))), flush=True)
print("  ntet 分布：" + str(dict(sorted(cnt.items()))))
