import snappy
def get_sig(M):
    for attr in ("isosig","triangulation_isosig","_isosig"):
        try:
            a=getattr(M,attr); return a() if callable(a) else a
        except Exception: pass
    try: return M.triangulation().isosig()
    except Exception: return None

print("[对照实验] isosig 比对法是否有效？")
print("  取已知链环 L6a2 (=6^2_2) 的 isosig，与 m203 比")
try:
    L = snappy.Link("L6a2")
    E = L.exterior()
    sL = get_sig(E)
    print(f"  L6a2.exterior().isosig() = {sL}")
except Exception as e:
    print(f"  Link 构造失败: {type(e).__name__}: {e}"); sL=None

m203 = snappy.Manifold("m203")
sM = get_sig(m203)
print(f"  m203.isosig()             = {sM}")
print(f"  相等? {sL == sM}")
if sL != sM:
    print("  -> isosig 不同（剖分不同），但流形可能同构。用 is_isometric_to 复核：")
    try:
        print(f"     m203.is_isometric_to(L6a2.exterior()) = {m203.is_isometric_to(E)}")
    except Exception as e:
        print(f"     失败: {e}")

print()
print("[再验] 用 HT census 里取一个 2 分量链环，看能否在表里命中它自己")
# 取 crossings=6 第 3 个
cnt=0; sample=None
for M in snappy.HTLinkExteriors(crossings=6):
    cnt+=1
    if cnt==3: sample=(M.name(), get_sig(M))
print(f"  样本 {sample[0]} isosig={sample[1]}")
# 重新遍历，看能否命中
for M in snappy.HTLinkExteriors(crossings=6):
    if M.name()==sample[0]:
        print(f"  重新取同名字 {M.name()} isosig={get_sig(M)}  相等? {get_sig(M)==sample[1]}")
        break

print()
print("[关键复核] 6 个未命中者，是否与 HT 表里同体积的成员同构？")
targets=["m202","t12836","t12840","t12842","t12844","t12845"]
tv={}
for nm in targets:
    M=snappy.Manifold(nm); tv[nm]=float(M.volume())
# 收 HT 表里体积接近的候选
byname={}
for n in range(6,15):
    for M in snappy.HTLinkExteriors(crossings=n):
        v=float(M.volume())
        byname.setdefault(round(v,6), []).append(M)
for nm in targets:
    v=tv[nm]; key=round(v,6)
    cands=byname.get(key, [])
    M=snappy.Manifold(nm)
    found=[]
    for C in cands:
        try:
            if M.is_isometric_to(C):
                found.append(C.name()); break
        except Exception:
            pass
    print(f"  {nm:>9s} V={v:.6f}  同体积候选 {len(cands)} 个  -> {'命中 '+found[0] if found else '无同构'}")
