# 在 WSL 内生成 LF / CRLF 测试 gp 文件并跑 gp，验证换行影响
import subprocess, os

base_w = r"C:\proj2\BSD\Probe389"     # Windows 视角
base = "/mnt/c/proj2/BSD/Probe389/"   # WSL 视角
body = "an = [\n(1/2) + (0)*sqrt(3)/2*I, (2/2) + (1)*sqrt(3)/2*I\n];\nprint(#an);\n"

def wsl(args):
    r = subprocess.run(["wsl", "-d", "Ubuntu-22.04", "--", *args],
                       capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout, r.stderr

# LF 文件
with open(base_w + r"\_t_lf.gp", "w", newline="\n") as f:
    f.write(body)
# CRLF 文件
with open(base_w + r"\_t_crlf.gp", "w", newline="\r\n") as f:
    f.write(body)

code, out, err = wsl(["sh", "-c", "cd " + base + " && echo ---LF--- && gp -q -f _t_lf.gp; echo ---CRLF---; gp -q -f _t_crlf.gp"])
print("rc:", code)
print(out)
print("ERR:", err)
