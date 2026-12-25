\\ 对照: η 情形（已知 N=77800 eps=+1 正确）用 astar=conj 向量路径重验
\\ 目的: 确认 astar 向量约定对 checkfeq 无副作用
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi2_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));
L1 = lfuncreate([an, 1, VGA, 3, 77800, 1]);
print("eta astar=1  checkfeq=", lfuncheckfeq(L1));
L2 = lfuncreate([an, anconj, VGA, 3, 77800, 1]);
print("eta astar=conj checkfeq=", lfuncheckfeq(L2));
print("eta L1(1)=", lfun(L1,1));
print("eta L1(3/2)=", lfun(L1,3/2));
