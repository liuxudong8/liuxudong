# 验证 PARI 向量字面量跨行问题: A=单行 B=多行 C=vector构造
import subprocess

base_w = r"C:\proj2\BSD\Probe389"
base = "/mnt/c/proj2/BSD/Probe389/"

A = "an = [(2/2) + (0)*sqrt(3)/2*I, (2/2) + (1)*sqrt(3)/2*I];\nprint(#an);\n"
B = "an = [\n(2/2) + (0)*sqrt(3)/2*I, (2/2) + (1)*sqrt(3)/2*I\n];\nprint(#an);\n"
C = "an = vector(2, i, (i+1)/2 + (i-1)*sqrt(3)/2*I);\nprint(#an);\n"

for name, body in [("A", A), ("B", B), ("C", C)]:
    with open(base_w + r"\_t_%s.gp" % name, "w", newline="\n") as f:
        f.write(body)

def wsl_one(script):
    r = subprocess.run(["wsl", "-d", "Ubuntu-22.04", "--", "sh", "-c", script],
                       capture_output=True, text=True, timeout=90)
    return r.returncode, r.stdout, r.stderr

for name in ["A", "B", "C"]:
    code, out, err = wsl_one("cd %s && timeout 60 gp -q -f _t_%s.gp" % (base, name))
    print("===", name, "rc", code)
    print(out.strip())
    if err.strip():
        print("ERR:", err.strip()[-200:])
