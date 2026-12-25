\\ 方案1: N=77800 @50000 系数, eps 扫 12 次单位根（覆盖 ±1, ±i, zeta3, zeta6 系）
default(parisizemax, 2G);
default(realprecision, 38);
read("l_ek_chi3sq_an.gp");
print("#an = ", #an);
VGA = [0,1/2,1,3/2];
anconj = vector(#an, i, conj(an[i]));

w12 = exp(2*Pi*I/12);
L0  = lfuncreate([an, anconj, VGA, 3, 77800, w12^0]);  print("eps=w12^0  checkfeq=", lfuncheckfeq(L0));
L1  = lfuncreate([an, anconj, VGA, 3, 77800, w12^1]);  print("eps=w12^1  checkfeq=", lfuncheckfeq(L1));
L2  = lfuncreate([an, anconj, VGA, 3, 77800, w12^2]);  print("eps=w12^2  checkfeq=", lfuncheckfeq(L2));
L3  = lfuncreate([an, anconj, VGA, 3, 77800, w12^3]);  print("eps=w12^3  checkfeq=", lfuncheckfeq(L3));
L4  = lfuncreate([an, anconj, VGA, 3, 77800, w12^4]);  print("eps=w12^4  checkfeq=", lfuncheckfeq(L4));
L5  = lfuncreate([an, anconj, VGA, 3, 77800, w12^5]);  print("eps=w12^5  checkfeq=", lfuncheckfeq(L5));
L6  = lfuncreate([an, anconj, VGA, 3, 77800, w12^6]);  print("eps=w12^6  checkfeq=", lfuncheckfeq(L6));
L7  = lfuncreate([an, anconj, VGA, 3, 77800, w12^7]);  print("eps=w12^7  checkfeq=", lfuncheckfeq(L7));
L8  = lfuncreate([an, anconj, VGA, 3, 77800, w12^8]);  print("eps=w12^8  checkfeq=", lfuncheckfeq(L8));
L9  = lfuncreate([an, anconj, VGA, 3, 77800, w12^9]);  print("eps=w12^9  checkfeq=", lfuncheckfeq(L9));
L10 = lfuncreate([an, anconj, VGA, 3, 77800, w12^10]); print("eps=w12^10 checkfeq=", lfuncheckfeq(L10));
L11 = lfuncreate([an, anconj, VGA, 3, 77800, w12^11]); print("eps=w12^11 checkfeq=", lfuncheckfeq(L11));
