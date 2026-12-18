# -*- coding: utf-8 -*-
"""
new_particles.particle

`NewParticle` —— 原开发环境中的新粒子模型类。

现状：专著公开发布的 KnotUni_high_D1.py / KnotUni_high_D3.py 中，本类只被 import，
没有任何实例化或方法调用（原代码注释："保留原有导入（即使未使用也保持兼容）"）。
因此这里给出最小占位实现，保证 import 成功、程序可启动。

占位实现保留了两个对理论有意义的能力，便于日后真正启用：
  * mass_from_golden(n)  —— 黄金分割质量谱 m = m_e * phi^n / sqrt(5)（particle_info.py 8.1.2 节）
  * predicted_decay_ratio() —— Br(X→Zγ)/Br(X→γγ) = phi^-1 ≈ 0.618（8.3.1 节预言）
"""
from __future__ import annotations

import math
from typing import Any, Dict, Optional

# 电子静止质量（MeV）
M_E = 0.51099895
# 黄金分割比
PHI = (1.0 + math.sqrt(5.0)) / 2.0


class NewParticle:
    """新粒子占位模型。

    属性
    ----
    name : str
        粒子名，如 "X(3200)"。
    n : Optional[int]
        黄金激发阶数（斐波那契数列 3,5,8,... 之一）。
    mass : float
        质量（MeV）。未显式给出时按黄金公式由 n 计算。
    """

    def __init__(
        self,
        name: str = "X",
        n: Optional[int] = None,
        mass: Optional[float] = None,
        **extra: Any,
    ) -> None:
        self.name = name
        self.n = n
        self.extra: Dict[str, Any] = dict(extra)
        if mass is not None:
            self.mass = float(mass)
        elif n is not None:
            self.mass = self.mass_from_golden(n)
        else:
            self.mass = float("nan")

    @staticmethod
    def mass_from_golden(n: int) -> float:
        """黄金分割质量谱：m = m_e * phi^n / sqrt(5)，返回 MeV。"""
        return M_E * PHI ** n / math.sqrt(5.0)

    @staticmethod
    def predicted_decay_ratio() -> float:
        """Br(X→Zγ) / Br(X→γγ) = phi^-1 ≈ 0.618（黄金比例实验指纹）。"""
        return 1.0 / PHI

    def mass_gev(self) -> float:
        """质量换算为 GeV。"""
        return self.mass / 1000.0

    def __repr__(self) -> str:  # pragma: no cover - 便于调试
        return f"NewParticle(name={self.name!r}, n={self.n!r}, mass={self.mass:.6g} MeV)"
