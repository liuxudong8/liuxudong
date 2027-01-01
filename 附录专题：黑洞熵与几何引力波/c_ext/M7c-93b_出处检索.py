"""
M7c-93b：检索 0.309017 一族在仓库里的出处
判据：若这个数在框架早先某处已独立出现 -> 有出处；若只在今天新出现 -> 凑。
同时核 Omega_m = sqrt5/(5+sqrt5) 与 G 因子的那个恒等式。
"""
import os, re, math

root = r"H:\lean\work\gh_liuxudong"
s5 = math.sqrt(5)
phi = (1+s5)/2

# ---------- 一、恒等式核对 ----------
print("=" * 100)
print("一、恒等式核对")
print("=" * 100)
lhs = (5+s5)*(s5-1)/4
print(f"  (5+sqrt5)*(sqrt5-1)/4 = {lhs:.15f}   sqrt5 = {s5:.15f}   差 = {abs(lhs-s5):.2e}")
Om = s5/(5+s5)
print(f"  sqrt5/(5+sqrt5)       = {Om:.15f}")
print(f"  (sqrt5-1)/4           = {(s5-1)/4:.15f}   差 = {abs(Om-(s5-1)/4):.2e}")
print()
print("  因式分解：5+sqrt5 = sqrt5*(1+sqrt5) ?")
print(f"    sqrt5*(1+sqrt5) = {s5*(1+s5):.15f}   vs 5+sqrt5 = {5+s5:.15f}   差 = {abs(s5*(1+s5)-(5+s5)):.2e}")
print("  => 5+sqrt5 = sqrt5*(1+sqrt5)，所以 sqrt5/(5+sqrt5) = 1/(1+sqrt5) 是同一件事")
print()
print("  与 G 因子的作用：G_geo = (5+sqrt5)*J^2/100")
print(f"    G_geo * Omega_m = (5+sqrt5)*J^2/100 * sqrt5/(5+sqrt5) = sqrt5*J^2/100")
print(f"    => 5+sqrt5 被约掉，留下 sqrt5*J^2/100")
print()

# ---------- 二、检索仓库 ----------
print("=" * 100)
print("二、检索这些数/串在仓库里的出处")
print("=" * 100)

pats_num = {
    "0.309017":  re.compile(r"0\.3090"),
    "0.3090xx":  re.compile(r"0\.309\d"),
    "0.69098":   re.compile(r"0\.6909|0\.691\d"),
    "0.6889":    re.compile(r"0\.6889"),
    "1/(2phi)=0.309": re.compile(r"1\s*/\s*\(?\s*2\s*\*?\s*phi"),
    "sin18":     re.compile(r"sin\s*18|sin18", re.I),
    "cos72":     re.compile(r"cos\s*72|cos72", re.I),
    "18度":       re.compile(r"18\s*°|18\s*度"),
    "72度":       re.compile(r"72\s*°|72\s*度"),
    "sqrt5/(5+sqrt5)": re.compile(r"sqrt5?\s*/\s*\(?\s*5\s*\+"),
    "(sqrt5-1)/4": re.compile(r"sqrt\s*\(?\s*5\s*\)?\s*-\s*1\s*\)?\s*/\s*4"),
    "5+sqrt5":   re.compile(r"5\s*\+\s*sqrt"),
}
pats_txt = {
    "Omega_L 8pi/36": re.compile(r"8\s*\*?\s*pi\s*/\s*36|8pi/36"),
    "1/12":      re.compile(r"M_P\^?2\s*H\^?2\s*/\s*12|H\^2/12"),
    "sin18 中文":  re.compile(r"sin\s*18\s*度|十八度"),
}

hits_num = {k: [] for k in pats_num}
hits_txt = {k: [] for k in pats_txt}
files = []
for dp, dn, fn in os.walk(root):
    if "\\.git" in dp or "\\ref" in dp:
        continue
    for f in fn:
        if f.lower().endswith((".md", ".py", ".txt")):
            files.append(os.path.join(dp, f))
print(f"  扫描文件数：{len(files)}")

for p in files:
    try:
        with open(p, "r", encoding="utf-8", errors="ignore") as fh:
            lines = fh.readlines()
    except Exception:
        continue
    rel = os.path.relpath(p, root)
    for i, ln in enumerate(lines, 1):
        for k, pat in pats_num.items():
            if pat.search(ln):
                hits_num[k].append((rel, i, ln.strip()[:150]))
        for k, pat in pats_txt.items():
            if pat.search(ln):
                hits_txt[k].append((rel, i, ln.strip()[:150]))

for k in pats_num:
    h = hits_num[k]
    print(f"\n  [{k}]  命中 {len(h)} 处")
    for rel, i, ln in h[:6]:
        print(f"      {rel}:{i}  {ln}")
    if len(h) > 6:
        print(f"      ... 共 {len(h)} 处")

for k in pats_txt:
    h = hits_txt[k]
    print(f"\n  [{k}]  命中 {len(h)} 处")
    for rel, i, ln in h[:5]:
        print(f"      {rel}:{i}  {ln}")

# ---------- 三、除本关自身外，是否有独立出处 ----------
print("\n" + "=" * 100)
print("三、判决：除本关（M7c-91/92/93）自身以外，这个数有没有独立出处")
print("=" * 100)
self_files = ("M7c-91", "M7c-92", "M7c-93")
indep_num = [x for x in hits_num["0.3090xx"] if not any(s in x[0] for s in self_files)]
indep_690 = [x for x in hits_num["0.69098"] if not any(s in x[0] for s in self_files)]
indep_sin = [x for x in hits_num["sin18"] if not any(s in x[0] for s in self_files)]
print(f"  0.309xxx 的独立命中：{len(indep_num)} 处")
for rel, i, ln in indep_num[:8]:
    print(f"      {rel}:{i}  {ln}")
print(f"  0.6909x 的独立命中：{len(indep_690)} 处")
for rel, i, ln in indep_690[:8]:
    print(f"      {rel}:{i}  {ln}")
print(f"  sin18 的独立命中：{len(indep_sin)} 处")
for rel, i, ln in indep_sin[:8]:
    print(f"      {rel}:{i}  {ln}")
