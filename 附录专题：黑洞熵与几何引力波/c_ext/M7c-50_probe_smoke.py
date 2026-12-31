# -*- coding: utf-8 -*-
"""M7c-50 探针：只做 [A] 约定自洽 + [B] 正控 m003/m004，验证解方程器"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "M7c-50_shape_solve.py"), encoding="utf-8").read()
exec(src.split("# ---------------- [C]")[0])
