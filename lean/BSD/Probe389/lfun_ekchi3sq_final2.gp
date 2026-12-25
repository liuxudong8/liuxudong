\\ 方案1终验: L(E/K, chi3^2, 1) = L_RS(1), N=700200 eps=+1（扫描独胜组合）
default(parisizemax, 4G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));

L = lfuncreate([an, anconj, VGA, 3, 700200, 1]);
print("checkfeq(120000)=", lfuncheckfeq(L));
print("L1(120000)=", lfun(L,1));
L60 = lfuncreate([vector(60000,i,an[i]), vector(60000,i,conj(an[i])), VGA, 3, 700200, 1]);
print("L1(60000)=", lfun(L60,1));
L5 = lfuncreate([vector(5000,i,an[i]), vector(5000,i,conj(an[i])), VGA, 3, 700200, 1]);
print("L1(5000)=", lfun(L5,1));
Lm = lfuncreate([an, anconj, VGA, 3, 700200, -1]);
print("checkfeq eps=-1=", lfuncheckfeq(Lm));
