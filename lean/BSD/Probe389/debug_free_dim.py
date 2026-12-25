"""确认 N=389 关系商(无边界)维数与 free 基大小."""
import sys
sys.path.insert(0, r"C:\proj2\BSD\Probe389")
from l11_lambda import F, build_space, gaussian, kernel_basis

for Nv in (11, 389):
    reps, idx, rel_rows = build_space(Nv, include_boundary=False)
    n = len(reps)
    ech = gaussian(rel_rows)
    _, free = kernel_basis(ech, n)
    print("N=%d: reps=%d, 关系矩阵行数=%d, free(关系商)维=%d" % (Nv, n, len(rel_rows), len(free)))
    if Nv == 11:
        print("  free 索引(前 12):", free)
