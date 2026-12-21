# 高维拓扑几何理论及应用
Theory and Applications of High-Dimensional Topological Geometry
## 专著 · 分步开源项目
Monographs · Step-by-Step Open-Source Projects

### 📖 理论简介
本著作基于三维凸多面体拓扑结结构、H₃群几何投影框架，系统性构建粒子物理、量子引力、宇宙演化统一理论体系。
完整覆盖精细结构常数起源、电荷量子化、轻子/夸克味混合、CP破坏机制、新物理共振态预测、煤矿液压等工业场景落地应用。
Based on the topological knot structures of three-dimensional convex polyhedra and the geometric projection framework of the H₃ group, this work systematically constructs a unified theoretical framework encompassing particle physics, quantum gravity, and cosmic evolution.
It comprehensively addresses the origin of the fine-structure constant, charge quantization, lepton/quark flavor mixing, mechanisms of CP violation, predictions of new physics resonances, and practical applications in industrial settings such as coal mine hydraulic systems.

Translated with DeepL.com (free version)

---

### 📚 当前已开源章节(Currently Open-Source Chapters)
- ✅ 序言(Foreword)
- ✅ 全书总目录(Table of Contents)
- ✅ 第一章：基础公理与数学框架(Chapter 1: Fundamental Axioms and Mathematical Framework)
- ✅ 第二章：规范群与手征性的几何起源(Chapter 2: Geometric Origins of Group Theories and Chirality)
- ✅ 第三章：电荷量子化(Chapter 3: Quantization of Charge)
- ✅ 第四章：轻子混合的理论(Chapter 4: The Theory of Lepton Mixing)
- ✅ 第五章：夸克混合与 CP 破坏的几何起源(Chapter 5: The Geometric Origin of Quark Mixing and CP Violation)
- ✅ 第六章：数值实现与实验验证(Chapter 6: Numerical Implementation and Experimental Validation)
- ✅ 第七章：图景与未来展望(Chapter 7: The Current Landscape and Future Outlook)
- ✅ 第八章：现实的概况与标准模型嵌入(Chapter 8: An Overview of Reality and the Standard Model Embedding)
- ✅ 第九章：工业应用(Chapter 9: Industrial Applications)
- 
### ⏳ 待后续更新章节（专利确权后分批上线）(Stay tuned for future updates (to be released in batches once the patent is granted))

- 第九章：工业工程应用全套方案、配套专利关联技术、落地程序源码(Chapter 9: Comprehensive Industrial Engineering Solutions, Related Patented Technologies, and Implementation Source Code)

> 第九章工业应用相关技术已同步申请发明专利，**在专利完全确权公开前，暂不对外开源**，严格保护知识产权与技术新颖性。(Chapter 9: The technologies related to industrial applications have been filed for invention patents. **Until the patents are fully granted and published, they will not be made open source**, in order to strictly protect intellectual property rights and technological novelty.)

---

### 📈 阶段进展总结 (Progress Summary)
工程基建、学术内容回填与通用流体润滑数值模型的可公开进展，见 **[PROGRESS.md](PROGRESS.md)**。
Engineering infrastructure, academic content backfill, and the open-source fluid-lubrication model are summarized in **[PROGRESS.md](PROGRESS.md)**.

---

### 🔧 勘误与代码修正 (Errata & Code Fixes)

正文 PDF 保持出版时的原貌，已确认的计算偏差统一登记在 **[ERRATA.md](ERRATA.md)**，不直接改动正文，使仓库中的文本始终对应确定的印次。重印时按该表并入。

当前已登记 4 条：

| 条目 | 位置 | 问题 |
|---|---|---|
| E-01 | 第五章附录 A.2.1 | `0.2238/0.97427` 标为 0.2316，实际为 0.22971 |
| E-02 | 第一章 8.1.2 | `ϕ⁸` 标为 6.26×10⁶，实际为 46.98；6.26×10⁶ 属 ϕ^34.19 量级 |
| E-03 | 第一章 8.3.1 | n=5 标为 11.5 GeV，实际为 2.534 MeV |
| E-04 | 第六章第 3 页 | 夸克角标注 `j₂(2.6)/j₃(5.2)/j₃(7.8)`，实算与所标数值不符 |

对应代码已修正：

- `第六章：数值实现与实验验证/程序/pmns_mixing_angles.py` — 夸克侧改为球贝塞尔 j₂ 三分量方案，输出 13.04° / 2.37° / 0.208°（实验 13.04° / 2.37° / 0.201°）
- `第六章：数值实现与实验验证/程序/knotsim_main.py` — 网络生成固定 `seed=42`，结果可完全复现
- `第一章：基础公理与数学框架/程序/particle_info.py` — 质量谱按各斐波那契阶重新核算

复现环境：Python 3.12 + numpy / scipy / networkx / matplotlib / sympy。

---

### 📜 开源版权协议
本专著**学术理论正文内容**采用 **CC BY-SA 4.0 知识共享国际开源协议**
- 允许全球学者免费阅读、学术引用、非商用学术传播、理论研究延展
- 所有引用必须标注原作者与本仓库出处，禁止商用侵权盗用
- 学术先行公开不影响国内发明专利优先权与新颖性判定
- Open Source Copyright License
The **academic theoretical content** of this monograph is licensed under the **CC BY-SA 4.0 Creative Commons International Open Source License**
- Scholars worldwide are permitted to read, cite, and distribute the content for non-commercial academic purposes, as well as to expand upon the theoretical research, free of charge
- All citations must credit the original author and this repository; commercial infringement and unauthorized use are prohibited
- Prior academic publication does not affect the determination of priority or novelty for domestic invention patents

### ⚠️ 专利合规声明
1.  本项目所有工业落地、工程装置、算法方法均已提交国家发明专利申请
2.  专利相关技术、核心仿真源码、工业控制程序暂不公开，待专利公告授权后同步开源
3.  禁止将本开源学术内容，未经授权用于商业专利申报、侵权抢注行为
4.  理论物理内容与专利技术边界严格隔离，互不冲突、双向合规保护
Patent Compliance Statement
1. All industrial implementations, engineering installations, and algorithmic methods related to this project have been filed for national invention patents.
2. Patent-related technologies, core simulation source code, and industrial control programs will not be made public at this time; they will be open-sourced simultaneously upon the publication and grant of the patents.
3. It is prohibited to use this open-source academic content for commercial patent applications or to engage in patent infringement or squatting without authorization.
4. Theoretical physics content is strictly separated from patented technologies; there is no conflict between them, and both are protected in a mutually compliant manner.
---

### 📮 学术交流
欢迎拓扑物理、量子引力、粒子物理、工业控制领域研究者交流探讨
版本持续迭代更新，后续陆续补充公式推导、仿真复现Python源码、实验验证数据
Academic Exchange
We welcome researchers in the fields of topological physics, quantum gravity, particle physics, and industrial control to engage in discussion and exchange ideas.
This version is continuously being updated; we will gradually add formula derivations, Python source code for simulation reproduction, and experimental validation data.
