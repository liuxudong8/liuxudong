\\ 方案1: 扩展 eps 扫描——非自对偶 L 根数可为复数（6次单位根）
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));
an15 = vector(15000, i, an[i]);
an15c = vector(15000, i, conj(an15[i]));

w6 = exp(2*Pi*I/6);
E1 = lfuncreate([an15, an15c, VGA, 3, 77800, 1]);     print("N=77800 eps=1     checkfeq=", lfuncheckfeq(E1));
E2 = lfuncreate([an15, an15c, VGA, 3, 77800, w6]);    print("N=77800 eps=w6    checkfeq=", lfuncheckfeq(E2));
E3 = lfuncreate([an15, an15c, VGA, 3, 77800, w6^2]);  print("N=77800 eps=w6^2  checkfeq=", lfuncheckfeq(E3));
E4 = lfuncreate([an15, an15c, VGA, 3, 77800, -1]);    print("N=77800 eps=-1    checkfeq=", lfuncheckfeq(E4));
E5 = lfuncreate([an15, an15c, VGA, 3, 77800, w6^4]);  print("N=77800 eps=w6^4  checkfeq=", lfuncheckfeq(E5));
E6 = lfuncreate([an15, an15c, VGA, 3, 77800, w6^5]);  print("N=77800 eps=w6^5  checkfeq=", lfuncheckfeq(E6));

\\ 候选胜者精算
L = lfuncreate([an, anconj, VGA, 3, 77800, w6^2]);
print("FINAL checkfeq(50000)=", lfuncheckfeq(L));
print("FINAL L1(50000)=", lfun(L,1));
L5 = lfuncreate([vector(5000,i,an[i]), vector(5000,i,conj(an[i])), VGA, 3, 77800, w6^2]);
print("FINAL L1(5000)=", lfun(L5,1));
