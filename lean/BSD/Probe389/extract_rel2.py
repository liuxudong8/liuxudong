# -*- coding: utf-8 -*-
"""提取 chapter2.pdf page 8 的 (2.1.8) 完整公式."""
import fitz
doc = fitz.open(r"C:\proj2\BSD\Probe389\chapter2.pdf")
t = doc[7].get_text()  # page 8 (0-index 7)
print(t)
