\\ 方案1: L(E/K, chi3^2, 1) 数值——逐条显式扫描 N x eps（PARI 脚本 for 不能跨行）
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));
an15 = vector(15000, i, an[i]);
an15c = vector(15000, i, conj(an15[i]));

L1a = lfuncreate([an15, an15c, VGA, 3, 77800, 1]);    print("S15 N=77800 eps=+1 checkfeq=", lfuncheckfeq(L1a));
L1b = lfuncreate([an15, an15c, VGA, 3, 77800, -1]);   print("S15 N=77800 eps=-1 checkfeq=", lfuncheckfeq(L1b));
L2a = lfuncreate([an15, an15c, VGA, 3, 311200, 1]);   print("S15 N=311200 eps=+1 checkfeq=", lfuncheckfeq(L2a));
L2b = lfuncreate([an15, an15c, VGA, 3, 311200, -1]);  print("S15 N=311200 eps=-1 checkfeq=", lfuncheckfeq(L2b));
L3a = lfuncreate([an15, an15c, VGA, 3, 700200, 1]);   print("S15 N=700200 eps=+1 checkfeq=", lfuncheckfeq(L3a));
L3b = lfuncreate([an15, an15c, VGA, 3, 700200, -1]);  print("S15 N=700200 eps=-1 checkfeq=", lfuncheckfeq(L3b));
L4a = lfuncreate([an15, an15c, VGA, 3, 1945000, 1]);  print("S15 N=1945000 eps=+1 checkfeq=", lfuncheckfeq(L4a));
L4b = lfuncreate([an15, an15c, VGA, 3, 1945000, -1]); print("S15 N=1945000 eps=-1 checkfeq=", lfuncheckfeq(L4b));
L5a = lfuncreate([an15, an15c, VGA, 3, 38900, 1]);    print("S15 N=38900 eps=+1 checkfeq=", lfuncheckfeq(L5a));
L5b = lfuncreate([an15, an15c, VGA, 3, 38900, -1]);   print("S15 N=38900 eps=-1 checkfeq=", lfuncheckfeq(L5b));

\\ 胜出组合精算 (50000 系数)
L = lfuncreate([an, anconj, VGA, 3, 77800, 1]);
print("checkfeq(50000)=", lfuncheckfeq(L));
print("L1(50000)=", lfun(L,1));
L5 = lfuncreate([vector(5000,i,an[i]), vector(5000,i,conj(an[i])), VGA, 3, 77800, 1]);
print("L1(5000)=", lfun(L5,1));
