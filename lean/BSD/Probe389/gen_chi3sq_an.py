# 读 (c0,c1,c2) 三元组 → PARI an 向量（复数：c0*1 + c1*zeta3 + c2*zeta3^2）
import io

SRC = r"C:\proj2\BSD\Probe389\l_ek_chi3sq_coeffs.txt"
OUT = r"C:\proj2\BSD\Probe389\l_ek_chi3sq_an.gp"

trips = []
with io.open(SRC, "r", encoding="utf-8") as f:
    for line in f:
        line = line.strip()
        if not line:
            continue
        c0, c1, c2 = map(int, line.split())
        trips.append((c0, c1, c2))
N = len(trips)
print("triples:", N)

parts = []
for c0, c1, c2 in trips:
    re2 = 2*c0 - c1 - c2          # 实部分子（/2）
    im = c1 - c2                  # 虚部系数（* sqrt(3)/2）
    parts.append("(%d/2) + (%d)*sqrt(3)/2*I" % (re2, im))

# PARI 字面量向量不能跨行 → 分块单行赋值 + concat 拼接
BLK = 1000
blocks = [parts[i:i+BLK] for i in range(0, N, BLK)]
nb = len(blocks)
lines = []
for bi, blk in enumerate(blocks, 1):
    lines.append("an%d = [%s];" % (bi, ", ".join(blk)))
expr = "an1"
for bi in range(2, nb+1):
    expr = "concat(%s,an%d)" % (expr, bi)
lines.append("an = %s;" % expr)

with io.open(OUT, "w", encoding="utf-8", newline="\n") as f:
    f.write("\n".join(lines) + "\n")
print("blocks:", nb, "wrote", OUT)
