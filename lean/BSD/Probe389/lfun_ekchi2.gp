\\ 终验：L(E/K,χ²,1) ≠ 0——高精度 + 系数收敛
default(parisizemax, 4G);
default(realprecision, 38);
read("l_ek_chi2_an.gp");
VGA = [0,1/2,1,3/2];
L = lfuncreate([an, 1, VGA, 3, 77800, 1]);
print("checkfeq(50000)=", lfuncheckfeq(L));
print("L1(50000)=", lfun(L,1));
an5 = vector(5000, i, an[i]);
L5 = lfuncreate([an5, 1, VGA, 3, 77800, 1]);
print("L1(5000)=", lfun(L5,1));
