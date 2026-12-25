\\ 方案1: 精算 N=700200 eps=+1（15000 系数扫描的独胜组合）
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));

L = lfuncreate([an, anconj, VGA, 3, 700200, 1]);
print("N=700200 eps=+1 checkfeq(50000)=", lfuncheckfeq(L));
print("L1(50000)=", lfun(L,1));
L5 = lfuncreate([vector(5000,i,an[i]), vector(5000,i,conj(an[i])), VGA, 3, 700200, 1]);
print("L1(5000)=", lfun(L5,1));
