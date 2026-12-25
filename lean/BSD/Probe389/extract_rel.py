# -*- coding: utf-8 -*-
"""提取 chapter2.pdf 中 3-term 关系原文 (§2.1.x)."""
import fitz
doc = fitz.open(r"C:\proj2\BSD\Probe389\chapter2.pdf")
hits = []
for pno in range(len(doc)):
    t = doc[pno].get_text()
    if "three-term" in t or "3-term" in t or "two-term" in t or "2-term" in t or "relations" in t:
        hits.append((pno, t))
for pno, t in hits[:6]:
    print("===== page", pno + 1, " =====")
    print(t[:3000])
    print()
