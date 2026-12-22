# -*- coding: utf-8 -*-
"""cffi + MSVC 编译精简 15j 扩展（j15core + wigxjpf 五源文件）。"""
import os
from cffi import FFI

HERE = os.path.dirname(os.path.abspath(__file__))


def find_wigxjpf():
    """定位 pywigxjpf 源码目录（sdist 解压）。

    优先级：环境变量 PYWIGXJPF_DIR > 常见本地候选路径。
    获取源码：pip download pywigxjpf --no-binary :all: 后解压 tar.gz。
    """
    env = os.environ.get("PYWIGXJPF_DIR")
    candidates = []
    if env:
        candidates.append(env)
    candidates += [
        os.path.join(HERE, "_vendor", "pywigxjpf-1.13.3"),
        os.path.join(os.path.dirname(HERE), "_vendor", "pywigxjpf-1.13.3"),
    ]
    for c in candidates:
        if os.path.isfile(os.path.join(c, "src", "calc.c")):
            return c
    raise SystemExit(
        "未找到 pywigxjpf 源码。请设置环境变量 PYWIGXJPF_DIR 指向解压目录，"
        "或执行：pip download pywigxjpf --no-binary :all: 后解压到 c_ext/_vendor。")


WIG = find_wigxjpf()

ffi = FFI()
ffi.cdef("""
void wig_table_init(int max_two_j, int wigner_type);
void wig_temp_init(int max_two_j);
void wig_temp_free(void);
void wig_table_free(void);
double j15_irreducible(const int *edges, const int *ks);
double j15_reducible(const int *edges, const int *ks);
double j15_reducible_fast(const int *edges, const int *ks);
void coherent_vertex_c(int two_face, int nlab,
                       const double *cre, const double *cim,
                       double *ore, double *oim);
void coherent_vertex_reducible_c(int two_face, int nlab,
                                 const double *cre, const double *cim,
                                 double *ore, double *oim);
""")

sources = [
    os.path.join(HERE, "j15core.c"),
    os.path.join(WIG, "src", "c_wrap.c"),
    os.path.join(WIG, "src", "calc.c"),
    os.path.join(WIG, "src", "prime_factor.c"),
    os.path.join(WIG, "src", "trivial_zero.c"),
    os.path.join(WIG, "src", "wigxjpf_error.c"),
]
include_dirs = [
    os.path.join(WIG, "inc"),
    os.path.join(WIG, "cfg"),
    os.path.join(WIG, "src"),
    os.path.join(WIG, "pywigxjpf", "pregen"),
]
ffi.set_source(
    "j15core_ext",
    '#include "wigxjpf.h"\n'
    'double j15_irreducible(const int*,const int*);\n'
    'double j15_reducible(const int*,const int*);\n'
    'double j15_reducible_fast(const int*,const int*);\n'
    'void coherent_vertex_c(int,int,const double*,const double*,double*,double*);\n'
    'void coherent_vertex_reducible_c(int,int,const double*,const double*,double*,double*);\n',
    sources=sources,
    include_dirs=include_dirs,
    extra_compile_args=["/O2"],
)

if __name__ == "__main__":
    ffi.compile(verbose=True)
    print("编译完成")
