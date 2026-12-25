# G2b 探针: 本机 Sage 9.5 是否有 11-Selmer / 任意 p-descent 能力
from sage.all import *
E = EllipticCurve('389a1')
sel = [m for m in dir(E) if any(s in m.lower() for s in ['selmer','descent','covering','cover']) ]
print("EllipticCurve 相关方法:", sel)
import inspect
for m in ['selmer_rank','simon_two_descent','gens_certain','rank_bound']:
    try:
        f = getattr(E, m)
        doc = (f.__doc__ or '')[:120].replace('\n',' ')
        print(f"  {m}: {doc}")
    except Exception as ex:
        print(f"  {m}: ERR {ex}")
# 试直接调用（可能不存在）
for trial in ['selmer_group','primary_selmer','selmer11','p_selmer']:
    print(f"  has {trial}? ", hasattr(E, trial))
