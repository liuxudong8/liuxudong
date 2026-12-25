\\ 冒烟 v2: 极小规模——先验证 lfuncreate 接受向量 astar
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
an100 = vector(100, i, an[i]);
an100c = vector(100, i, conj(an100[i]));
L = lfuncreate([an100, an100c, VGA, 3, 77800, 1]);
print("lfuncreate OK");
print("checkfeq(100)=", lfuncheckfeq(L));
print("L1(100)=", lfun(L,1));
