import BSD.GrHChain389
open BSD.GrHChain389

-- L1 收口后的依赖面：目标 = 每条只剩一条 `hyp389`
#print axioms omega_reg_pos_389
#print axioms omega_reg_min_bound_389
#print axioms anchor_consistent_389
#print axioms mellin_tail_bound_389
#print axioms fine_bsd_389
-- 2026-12-15：`sha_square_389` 已删除（端点收紧后平方性不再是必要前提），
-- 改为核尖锐化后的新目标。
#print axioms sha_bound_one_from_chain
#print axioms sha_bound_three_from_chain
#print axioms sha_order_at_least_one_389
#print axioms sha11_one_of_grh_fine_bsd_389
