# -*- coding: utf-8 -*-
import fitz
doc = fitz.open(r"C:\proj2\BSD\Probe389\chapter2.pdf")
for pg in (9, 10, 11):  # page 10, 11, 12
    print("=" * 20, "PAGE", pg + 1, "=" * 20)
    print(doc[pg].get_text())
