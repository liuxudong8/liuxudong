# 把 Rankin-Selberg 系数转成 PARI 可读的 gp 文件（单行）
with open("C:/proj2/BSD/Probe389/l_ek_chi2_coeffs.txt") as f:
    nums = f.read().split()
an = [int(x) for x in nums]
n = len(an)
assert n == 50000, n
with open("C:/proj2/BSD/Probe389/l_ek_chi2_an.gp", "w") as f:
    f.write("an = [" + ",".join(str(x) for x in an) + "];\n")
print("written", n, "coeffs, size:", len(open("C:/proj2/BSD/Probe389/l_ek_chi2_an.gp").read()))
