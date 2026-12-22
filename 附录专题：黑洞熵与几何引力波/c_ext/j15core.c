/* 精简 15j 核心：严格复刻 sl2cfoam jsymbols.c 的可约/不可约分支。
 * 只依赖 wigxjpf（wig6jj），不依赖 gsl/mpfr/khash。
 * 入参全部为 2j 整数口径。edges[10]=j1..j10，ks[5]=k1,k2,k3,i4,k5。 */
#include "wigxjpf.h"
#include <math.h>

#define JMAX(a, b) ((a) > (b) ? (a) : (b))
#define JMIN(a, b) ((a) < (b) ? (a) : (b))

static int negpow_half(int E)
{
    /* real_negpow(E): 入参 2j 口径，返回 (-1)^{E/2} */
    return ((E / 2) & 1) ? -1 : 1;
}

double j15_irreducible(const int *edges, const int *ks)
{
    int l1 = edges[0], l2 = edges[1], l3 = edges[2], l4 = edges[3];
    int j5 = edges[4], j6 = edges[5], l7 = edges[6], l8 = edges[7];
    int j9 = edges[8], j10 = edges[9];
    int k1 = ks[0], k2 = ks[1], k3 = ks[2], i4 = ks[3], k5 = ks[4];

    int limx1 = JMAX(abs(k1 - l7), abs(j5 - k5));
    limx1 = JMAX(limx1, abs(i4 - l8));
    limx1 = JMAX(limx1, abs(j10 - k3));
    limx1 = JMAX(limx1, abs(k2 - l3));
    int limx2 = JMIN(k1 + l7, j5 + k5);
    limx2 = JMIN(limx2, i4 + l8);
    limx2 = JMIN(limx2, j10 + k3);
    limx2 = JMIN(limx2, k2 + l3);

    double tot = 0.0;
    int x;
    for (x = limx1; x <= limx2; x += 2) {
        double a = wig6jj(k1, l7, x, k5, j5, l4);
        double b = wig6jj(j5, k5, x, l8, i4, j6);
        double c = wig6jj(i4, l8, x, k3, j10, j9);
        double d = wig6jj(j10, k3, x, l3, k2, l1);
        double e = wig6jj(k2, l3, x, k1, l7, l2);
        tot += (x + 1) * a * b * c * d * e;
    }
    int sign = negpow_half(l1 + l2 + l3 + l4 + j5 + j6 + l7 + l8
                           + j9 + j10 + k1 + k2 + k3 + i4 + k5);
    return sign * tot;
}

double j15_reducible(const int *edges, const int *ks)
{
    int l1 = edges[0], l2 = edges[1], l3 = edges[2], l4 = edges[3];
    int j5 = edges[4], j6 = edges[5], l7 = edges[6], l8 = edges[7];
    int j9 = edges[8], j10 = edges[9];
    int k1 = ks[0], k2 = ks[1], k3 = ks[2], i4 = ks[3], k5 = ks[4];

    double a6 = wig6jj(k1, k3, k2, l1, l2, l3);
    double b6 = wig6jj(k1, i4, k5, j6, l4, j5);

    int limx1 = JMAX(JMAX(abs(k2 - k5), abs(j10 - l8)), abs(k3 - i4));
    int limx2 = JMIN(JMIN(k2 + k5, j10 + l8), k3 + i4);

    double v9 = 0.0;
    int x;
    for (x = limx1; x <= limx2; x += 2) {
        double c = wig6jj(k2, j10, l7, l8, k5, x);
        double d = wig6jj(k3, j9, l8, j10, x, i4);
        double e = wig6jj(k1, i4, k5, x, k2, k3);
        v9 += negpow_half(2 * x) * (x + 1) * c * d * e;
    }
    int ph = negpow_half(2 * (l4 + l3 + k1)
                         - (k2 + k3 + i4 + k5));
    return ph * a6 * b6 * v9;
}

/* 快速可约：9j 直接调用 wig9jj，数学上 = j15_reducible。
 * 9j 矩阵 {k2,j10,l7; k3,j9,l8; k1,i4,k5}。 */
double j15_reducible_fast(const int *edges, const int *ks)
{
    int l1 = edges[0], l2 = edges[1], l3 = edges[2], l4 = edges[3];
    int j5 = edges[4], j6 = edges[5], l7 = edges[6], l8 = edges[7];
    int j9 = edges[8], j10 = edges[9];
    int k1 = ks[0], k2 = ks[1], k3 = ks[2], i4 = ks[3], k5 = ks[4];

    double a6 = wig6jj(k1, k3, k2, l1, l2, l3);
    double b6 = wig6jj(k1, i4, k5, j6, l4, j5);
    double v9 = wig9jj(k2, j10, l7, k3, j9, l8, k1, i4, k5);

    int ph = negpow_half(2 * (l4 + l3 + k1)
                         - (k2 + k3 + i4 + k5));
    return ph * a6 * b6 * v9;
}

/* 整个等边形相干顶点（五重循环下沉 C）。
 * two_face=2j；nlab=2j+1（每节点标签 0..2j）。
 * cre/cim 行主序 [5][nlab]：每节点各标签相干系数（实/虚）。
 * 结果实/虚部写入 ore/oim。严格复刻 dense：Σ (∏c)·F·√∏(2k+1)，
 * F = A4 × (-1)^(Σl+Σk)。 */
void coherent_vertex_c(int two_face, int nlab,
                       const double *cre, const double *cim,
                       double *ore, double *oim)
{
    int edges[10];
    int e;
    for (e = 0; e < 10; ++e)
        edges[e] = two_face;

    double re = 0.0, im = 0.0;
    int q0, q1, q2, q3, q4;
    for (q0 = 0; q0 < nlab; ++q0)
    for (q1 = 0; q1 < nlab; ++q1)
    for (q2 = 0; q2 < nlab; ++q2)
    for (q3 = 0; q3 < nlab; ++q3)
    for (q4 = 0; q4 < nlab; ++q4) {
        int qq[5];
        qq[0] = q0; qq[1] = q1; qq[2] = q2; qq[3] = q3; qq[4] = q4;
        int ks[5];
        double cr = 1.0, ci_ = 0.0;
        double dprod = 1.0;
        int sum_two = 10 * two_face;
        int a;
        for (a = 0; a < 5; ++a) {
            ks[a] = 2 * qq[a];
            sum_two += ks[a];
            dprod *= (2 * qq[a] + 1);
            double r2 = cre[a * nlab + qq[a]];
            double i2 = cim[a * nlab + qq[a]];
            double nr = cr * r2 - ci_ * i2;
            double ni = cr * i2 + ci_ * r2;
            cr = nr; ci_ = ni;
        }
        double A4 = j15_irreducible(edges, ks);
        int g = ((sum_two / 2) & 1) ? -1 : 1;
        double F = A4 * g;
        double amp = F * sqrt(dprod);
        re += cr * amp;
        im += ci_ * amp;
    }
    *ore = re;
    *oim = im;
}

/* 可约基整顶点：用 j15_reducible_fast（标准 6j 已归一，直接 wig9jj）。
 * 系数行主序 [5][nlab]，R 为实数。基变换不变性保证求和 = dense。 */
void coherent_vertex_reducible_c(int two_face, int nlab,
                                 const double *cre, const double *cim,
                                 double *ore, double *oim)
{
    int edges[10];
    int e;
    for (e = 0; e < 10; ++e)
        edges[e] = two_face;

    double re = 0.0, im = 0.0;
    int q0, q1, q2, q3, q4;
    for (q0 = 0; q0 < nlab; ++q0)
    for (q1 = 0; q1 < nlab; ++q1)
    for (q2 = 0; q2 < nlab; ++q2)
    for (q3 = 0; q3 < nlab; ++q3)
    for (q4 = 0; q4 < nlab; ++q4) {
        int qq[5];
        qq[0] = q0; qq[1] = q1; qq[2] = q2; qq[3] = q3; qq[4] = q4;
        int ks[5];
        double cr = 1.0, ci_ = 0.0;
        int a;
        for (a = 0; a < 5; ++a) {
            ks[a] = 2 * qq[a];
            double r2 = cre[a * nlab + qq[a]];
            double i2 = cim[a * nlab + qq[a]];
            double nr = cr * r2 - ci_ * i2;
            double ni = cr * i2 + ci_ * r2;
            cr = nr; ci_ = ni;
        }
        double R = j15_reducible_fast(edges, ks);
        re += cr * R;
        im += ci_ * R;
    }
    *ore = re;
    *oim = im;
}
