\\ 方案1: L(E/K, chi3^2, 1) 数值——阶3 ring class character 的平方
\\ an: c_n = sum_{d|n} aE(d)*b_{n/d}, b = theta(chi3^2) 系数 (Z[zeta3])
\\ 非自对偶: astar = conj(an)
default(parisizemax, 4G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));

\\ smoke: 5000 系数先验证 lfuncreate 接受向量 astar
an5 = vector(5000, i, an[i]);
an5c = vector(5000, i, conj(an5[i]));
L5 = lfuncreate([an5, an5c, VGA, 3, 77800, 1]);
print("SMOKE checkfeq(77800,eps=+1)=", lfuncheckfeq(L5));
print("SMOKE L1=", lfun(L5,1));

\\ 扫描 N 候选 × eps
Ncand = [77800, 311200, 700200, 1945000, 38900];
for(i=1,#Ncand,
  for(s=0,1,
    eps = 1-2*s;
    L = lfuncreate([an5, an5c, VGA, 3, Ncand[i], eps]);
    cf = lfuncheckfeq(L);
    print("N=", Ncand[i], " eps=", eps, " checkfeq=", cf);
  );
);
