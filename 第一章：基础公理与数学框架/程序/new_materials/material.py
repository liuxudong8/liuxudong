# -*- coding: utf-8 -*-
"""
new_materials.material

`Material` —— 原开发环境中的材料/介质模型类，用于第九章工业应用（煤矿液压场景）
和第一章的介质参数设定。

现状：专著公开发布的 KnotUni_high_D1.py / KnotUni_high_D3.py 中，本类只被 import，
没有任何实例化或方法调用。因此这里给出最小占位实现，保证 import 成功。

占位实现保留了「拓扑介质」的基本语义（密度、弹性模量、编织强度），
便于第九章专利期满后把真实材料参数接回来。
"""
from __future__ import annotations

from typing import Any, Dict, Optional


class Material:
    """材料/介质占位模型。

    属性
    ----
    name : str
        材料名，如 "液压油"、"Q345钢"。
    density : float
        密度，kg/m³。
    modulus : float
        弹性模量，Pa。
    weaving : float
        编织强度 Ψ（本项目自定义量，0~1）。
    """

    def __init__(
        self,
        name: str = "default",
        density: Optional[float] = None,
        modulus: Optional[float] = None,
        weaving: Optional[float] = None,
        **extra: Any,
    ) -> None:
        self.name = name
        self.density = density
        self.modulus = modulus
        self.weaving = weaving
        self.extra: Dict[str, Any] = dict(extra)

    def as_dict(self) -> Dict[str, Any]:
        """导出为字典，便于写进仿真日志或 JSON。"""
        return {
            "name": self.name,
            "density": self.density,
            "modulus": self.modulus,
            "weaving": self.weaving,
            **self.extra,
        }

    def __repr__(self) -> str:  # pragma: no cover - 便于调试
        return f"Material(name={self.name!r}, weaving={self.weaving!r})"
