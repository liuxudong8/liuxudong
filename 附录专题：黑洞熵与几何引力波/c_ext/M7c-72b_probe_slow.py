# -*- coding: utf-8 -*-
"""M7c-72b　定位 ntet=7（v 系列）里 symmetry_group/homology 的耗时分布。"""

import time

import snappy


def probe(prefix, lo, hi, fmt, label):
    print("== %s ==" % label, flush=True)
    slow = []
    tot = 0
    t_all = time.time()
    for k in range(lo, hi):
        nm = fmt % k
        t0 = time.time()
        try:
            M = snappy.Manifold(nm)
        except Exception:
            continue
        nt = M.num_tetrahedra()
        if nt == 0:
            continue
        tot += 1
        t1 = time.time()
        if M.num_cusps() != 1:
            dt = time.time() - t0
            if dt > 0.5:
                slow.append((nm, nt, dt, "cusp>1"))
            continue
        au = M.symmetry_group().order()
        t2 = time.time()
        if au == 2:
            M.homology()
        t3 = time.time()
        dt = t3 - t0
        if dt > 0.5:
            slow.append((nm, nt, dt, "aut=%d aut_t=%.2f hom_t=%.2f" % (au, t2 - t1, t3 - t2)))
        if k % 200 == 0:
            print("  ... %s  n=%d  elapsed=%.1fs" % (nm, tot, time.time() - t_all), flush=True)
    print("  %s 完成：%d 个，%.1f s" % (label, tot, time.time() - t_all), flush=True)
    print("  慢成员（>0.5s）共 %d 个：" % len(slow), flush=True)
    for s in slow[:30]:
        print("    %-8s ntet=%-2d %.2fs  %s" % s, flush=True)


if __name__ == "__main__":
    probe("v", 1, 600, "v%04d", "v0001-v0599（ntet=7 前段）")
