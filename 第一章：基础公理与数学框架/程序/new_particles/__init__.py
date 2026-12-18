# -*- coding: utf-8 -*-
"""
new_particles 包

原开发环境（KNOTSIM_4）中的粒子模型包。本仓库（专著《高维拓扑几何理论及应用》）
公开发布的 KnotUni_high_D1/D3 程序里，这两个类只出现在 import 语句中、正文未使用，
因此这里提供最小可导入的占位实现，用于恢复程序可运行性（PyInstaller 打包亦需要）。

若要恢复完整粒子谱行为，请按 particle_info.CAS_NEW_PARTICLE_INFO 中描述的
质量公式 m_x = m_e * phi^n / sqrt(5) 填充 fields 与 methods。
"""
