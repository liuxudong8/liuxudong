# -*- coding: utf-8 -*-
import fitz
doc = fitz.open(r"C:\proj2\BSD\Probe389\chapter2.pdf")
t = doc[8].get_text()  # page 9 (0-index 8)
print(t)
