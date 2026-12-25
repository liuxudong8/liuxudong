\\ 方案1: 120000 系数扫描——N候选 x eps=+1（主扫）
default(parisizemax, 4G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));

L1 = lfuncreate([an, anconj, VGA, 3, 77800, 1]);    print("N=77800  eps=+1 checkfeq=", lfuncheckfeq(L1));
L2 = lfuncreate([an, anconj, VGA, 3, 233400, 1]);   print("N=233400 eps=+1 checkfeq=", lfuncheckfeq(L2));
L3 = lfuncreate([an, anconj, VGA, 3, 311200, 1]);   print("N=311200 eps=+1 checkfeq=", lfuncheckfeq(L3));
L4 = lfuncreate([an, anconj, VGA, 3, 700200, 1]);   print("N=700200 eps=+1 checkfeq=", lfuncheckfeq(L4));
L5 = lfuncreate([an, anconj, VGA, 3, 1945000, 1]);  print("N=1945000 eps=+1 checkfeq=", lfuncheckfeq(L5));
L6 = lfuncreate([an, anconj, VGA, 3, 38900, 1]);    print("N=38900  eps=+1 checkfeq=", lfuncheckfeq(L6));
L7 = lfuncreate([an, anconj, VGA, 3, 15560, 1]);    print("N=15560  eps=+1 checkfeq=", lfuncheckfeq(L7));
