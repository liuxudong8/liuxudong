\\ 校准 PARI lfuncreate：E=389a1（weight 2, level 389）
E = ellinit([0,1,1,-2,0]);
N0 = 100;
anE = ellan(E, N0);
L0 = lfuncreate(E);
print("基准 lfun(2) = ", lfun(L0, 2));
print("手工 [v]=[1] check = ", lfuncheck(lfuncreate([ [anE], 2, [1], 389, 1 ])));
print("手工 [v]=[1] lfun(2) = ", lfun(lfuncreate([ [anE], 2, [1], 389, 1 ]), 2));
print("手工 [v]=[0] check = ", lfuncheck(lfuncreate([ [anE], 2, [0], 389, 1 ])));
print("手工 [v]=[0] lfun(2) = ", lfun(lfuncreate([ [anE], 2, [0], 389, 1 ]), 2));
