import BSDTrackA
/-! Run `lake env lean trackA/AxiomCheck.lean`. Every theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no extra axioms). -/
#check @BSDTrackA.mordellWeil_rat
#check @BSDTrackA.mordellWeil_numberField
#print axioms BSDTrackA.mordellWeil_rat
#print axioms BSDTrackA.mordellWeil_numberField
#print axioms BSDTrackA.NF.mordellWeil
#print axioms BSDTrackA.NF.finiteIndex_two
#print axioms BSDTrackA.NF.finite_sqClass
#print axioms BSDTrackA.mordellWeil
#print axioms BSDTrackA.finiteIndex_two
#print axioms BSDTrackA.ker_descentHom_le
#print axioms BSDTrackA.deltaPt_add
#print axioms BSDTrackA.index_two_eq
#print axioms BSDTrackA.card_ker_two
#print axioms BSDTrackA.ker_descentHom_eq
#print axioms BSDTrackA.two_pow_rank_add_two
#print axioms BSDTrackA.rank_le_of_range_subset
#print axioms BSDTrackA.CM32.thA_functional_equation
#print axioms BSDTrackA.CM32.thB_functional_equation
#print axioms BSDTrackA.CM32.thA_mul_thC
#print axioms BSDTrackA.CM32.thA_mul_thB_pos
#print axioms BSDTrackA.CM32.differentiable_Lk
#print axioms BSDTrackA.CM32.analyticOrderAt_Lk_one
#print axioms BSDTrackA.CM32.hasSum_Lk
#print axioms BSDTrackA.CM32.C_mul_of_coprime
#print axioms BSDTrackA.CM32.C_prime_one_rec
#print axioms BSDTrackA.CM32.C_prime_three
#check @BSDTrackA.bsdRank_E₃
#print axioms BSDTrackA.bsdRank_E₃
#check @BSDTrackA.bsdRank_E₁
#print axioms BSDTrackA.bsdRank_E₁
#print axioms BSDTrackA.CM576.analyticOrderAt_L₆_one
#check @BSDTrackA.bsdRank_E₃₆
#print axioms BSDTrackA.bsdRank_E₃₆
#check @BSDTrackA.Family.Kn_functional_equation
#print axioms BSDTrackA.Family.Kn_functional_equation
#check @BSDTrackA.ECN_analytic
#print axioms BSDTrackA.ECN_analytic
#check @BSDTrackA.bsdRank_ECN_iff
#print axioms BSDTrackA.bsdRank_ECN_iff
#check @BSDTrackA.bsdRank_ECN_iff_of_root_number_neg
#print axioms BSDTrackA.bsdRank_ECN_iff_of_root_number_neg
#check @BSDTrackA.Family.KE_functional_equation
#print axioms BSDTrackA.Family.KE_functional_equation
#check @BSDTrackA.ECN_even_analytic
#print axioms BSDTrackA.ECN_even_analytic
#check @BSDTrackA.bsdRank_ECN_two_iff
#print axioms BSDTrackA.bsdRank_ECN_two_iff
#check @BSDTrackA.LnE_one_eq_zero_of_mod_four
#print axioms BSDTrackA.LnE_one_eq_zero_of_mod_four
#check @BSDTrackA.bsdRank_ECN_two_iff_of_root_number_neg
#print axioms BSDTrackA.bsdRank_ECN_two_iff_of_root_number_neg
#check @BSDTrackA.Family.Ln_one_ne_zero_of_re_pos
#print axioms BSDTrackA.Family.Ln_one_ne_zero_of_re_pos
#check @BSDTrackA.bsdRank_ECN_three
#print axioms BSDTrackA.bsdRank_ECN_three
#check @BSDTrackA.bsdRank_E₂
#print axioms BSDTrackA.bsdRank_E₂
#check @BSDTrackA.bsdRank_ECN_eleven
#print axioms BSDTrackA.bsdRank_ECN_eleven
#check @BSDTrackA.bsdRank_ECN_19
#print axioms BSDTrackA.bsdRank_ECN_19
#check @BSDTrackA.bsdRank_ECN_10
#print axioms BSDTrackA.bsdRank_ECN_10
#check @BSDTrackA.bsdRank_ECN_26
#print axioms BSDTrackA.bsdRank_ECN_26
#check @BSDTrackA.bsdRank_ECN_43
#print axioms BSDTrackA.bsdRank_ECN_43
#check @BSDTrackA.bsdRank_ECN_59
#print axioms BSDTrackA.bsdRank_ECN_59
#check @BSDTrackA.bsdRank_ECN_67
#print axioms BSDTrackA.bsdRank_ECN_67
#check @BSDTrackA.bsdRank_ECN_83
#print axioms BSDTrackA.bsdRank_ECN_83
#check @BSDTrackA.bsdRank_ECN_58
#print axioms BSDTrackA.bsdRank_ECN_58
#check @BSDTrackA.bsdRank_ECN_74
#print axioms BSDTrackA.bsdRank_ECN_74
#check @BSDTrackA.bsdRank_ECN_106
#print axioms BSDTrackA.bsdRank_ECN_106
#check @BSDTrackA.bsdRank_ECN_122
#print axioms BSDTrackA.bsdRank_ECN_122
#check @BSDTrackA.Zhao.Λn_eq_sum_classes
#print axioms BSDTrackA.Zhao.Λn_eq_sum_classes
#check @BSDTrackA.Zhao.Ln_one_eq_sum_classes
#print axioms BSDTrackA.Zhao.Ln_one_eq_sum_classes
#check @BSDTrackA.Zhao.hasSum_Zc
#print axioms BSDTrackA.Zhao.hasSum_Zc
#check @BSDTrackA.Zhao.Zc_one_eq_Zd_one
#print axioms BSDTrackA.Zhao.Zc_one_eq_Zd_one
#check @BSDTrackA.ZhaoW.g₃_eq
#print axioms BSDTrackA.ZhaoW.g₃_eq
#check @BSDTrackA.ZhaoW.g₂_ne_zero
#print axioms BSDTrackA.ZhaoW.g₂_ne_zero
#check @BSDTrackA.ZhaoW.weierstrass_point_equation
#print axioms BSDTrackA.ZhaoW.weierstrass_point_equation
#check @BSDTrackA.ZhaoW.wp_mul_wp_hh
#print axioms BSDTrackA.ZhaoW.wp_mul_wp_hh
#check @BSDTrackA.ZhaoW.Ch_ne_zero
#print axioms BSDTrackA.ZhaoW.Ch_ne_zero
#check @BSDTrackA.ZhaoW.wp_one_add_I'
#print axioms BSDTrackA.ZhaoW.wp_one_add_I'
#check @BSDTrackA.ZhaoW.xw_one_add_I
#print axioms BSDTrackA.ZhaoW.xw_one_add_I
#check @BSDTrackA.ZhaoW.xw_periodic
#print axioms BSDTrackA.ZhaoW.xw_periodic
#check @BSDTrackA.WZeta.deriv_zeta
#print axioms BSDTrackA.WZeta.deriv_zeta
#check @BSDTrackA.WZeta.zeta_add_coe
#print axioms BSDTrackA.WZeta.zeta_add_coe
#check @BSDTrackA.WZeta.zeta_add_theorem
#print axioms BSDTrackA.WZeta.zeta_add_theorem
#check @BSDTrackA.Bessel.integral_bessel
#print axioms BSDTrackA.Bessel.integral_bessel
#check @BSDTrackA.Kron.hasSum_integral_oddKernel
#print axioms BSDTrackA.Kron.hasSum_integral_oddKernel
#check @BSDTrackA.Kron.hasSum_re_cot
#print axioms BSDTrackA.Kron.hasSum_re_cot
#check @BSDTrackA.Kron.integral_oddKernel_mul_exp
#print axioms BSDTrackA.Kron.integral_oddKernel_mul_exp
#check @BSDTrackA.Kron.Zc_one_eq_integral
#print axioms BSDTrackA.Kron.Zc_one_eq_integral
#check @BSDTrackA.Kron.hasSum_oddEven
#print axioms BSDTrackA.Kron.hasSum_oddEven
#check @BSDTrackA.KronZ.zeta_eq_pi_E
#print axioms BSDTrackA.KronZ.zeta_eq_pi_E
#check @BSDTrackA.KronZ.hasSum_re_cot_zeta
#print axioms BSDTrackA.KronZ.hasSum_re_cot_zeta
#check @BSDTrackA.KronZ.Zc_one_eq_zeta
#print axioms BSDTrackA.KronZ.Zc_one_eq_zeta
#check @BSDTrackA.KronZ.Ln_one_eq_sum_zeta
#print axioms BSDTrackA.KronZ.Ln_one_eq_sum_zeta
#check @BSDTrackA.bsdRank_of_selmer_bound
#print axioms BSDTrackA.bsdRank_of_selmer_bound
#check @BSDTrackA.bsdRank_of_selmer2_bound
#print axioms BSDTrackA.bsdRank_of_selmer2_bound
#check @BSDTrackA.bsdRank_of_selmer2Stoll_bound
#print axioms BSDTrackA.bsdRank_of_selmer2Stoll_bound
#print axioms BSDTrackA.two_pow_mwRank_mul_le_card_selmer2Stoll
#check @BSDTrackA.bsdRank_ECN41_iff
#print axioms BSDTrackA.bsdRank_ECN41_iff
#check @BSDTrackA.two_le_order_Ln
#print axioms BSDTrackA.two_le_order_Ln
#check @BSDTrackA.bsdRank_ECN_iff_of_tunnell
#print axioms BSDTrackA.bsdRank_ECN_iff_of_tunnell
#check @BSDTrackA.bsdRank_ECN41_iff_of_tunnell
#print axioms BSDTrackA.bsdRank_ECN41_iff_of_tunnell
#check @BSDTrackA.deriv_deriv_Λn_one_re
#print axioms BSDTrackA.deriv_deriv_Λn_one_re
#check @BSDTrackA.analyticOrderAt_Ln_eq_two
#print axioms BSDTrackA.analyticOrderAt_Ln_eq_two
#check @BSDTrackA.Family.integral_lower2
#print axioms BSDTrackA.Family.integral_lower2
#check @BSDTrackA.Family.term2_le
#print axioms BSDTrackA.Family.term2_le
#check @BSDTrackA.Family.integral_hG2_pos_41
#print axioms BSDTrackA.Family.integral_hG2_pos_41
#check @BSDTrackA.bsdRank_ECN41_iff_L_one
#print axioms BSDTrackA.bsdRank_ECN41_iff_L_one
#check @BSDTrackA.bsdRank_ECN41_of_tunnell
#print axioms BSDTrackA.bsdRank_ECN41_of_tunnell
#check @BSDTrackA.iteratedDeriv_Λn_one_re
#print axioms BSDTrackA.iteratedDeriv_Λn_one_re
#check @BSDTrackA.analyticOrderAt_eq_add
#print axioms BSDTrackA.analyticOrderAt_eq_add
#check @BSDTrackA.analyticOrderAt_Ln_eq_of_vanishing
#print axioms BSDTrackA.analyticOrderAt_Ln_eq_of_vanishing
#check @BSDTrackA.bsdRank_ECN_of_order
#print axioms BSDTrackA.bsdRank_ECN_of_order
#check @BSDTrackA.Family.integral_lowerK
#print axioms BSDTrackA.Family.integral_lowerK
#check @BSDTrackA.Family.JK_upper
#print axioms BSDTrackA.Family.JK_upper
#check @BSDTrackA.Family.JK_lower
#print axioms BSDTrackA.Family.JK_lower
#check @BSDTrackA.Family.JK_crude
#print axioms BSDTrackA.Family.JK_crude
#check @BSDTrackA.Family.termK_le
#print axioms BSDTrackA.Family.termK_le
#check @BSDTrackA.Family.termT_le
#print axioms BSDTrackA.Family.termT_le
#check @BSDTrackA.Family.fix_bounds
#print axioms BSDTrackA.Family.fix_bounds
#check @BSDTrackA.Family.val_powDn_le
#print axioms BSDTrackA.Family.val_powDn_le
#check @BSDTrackA.Family.le_val_powUp
#print axioms BSDTrackA.Family.le_val_powUp
#check @BSDTrackA.bsdRank_of_global_realization
#print axioms BSDTrackA.bsdRank_of_global_realization
#check @BSDTrackA.bsd_and_sha_of_global_data
#print axioms BSDTrackA.bsd_and_sha_of_global_data
#print axioms BSDTrackA.finrank_rat_tensor
#print axioms BSDTrackA.bsdRank_of_global_realization_rat
#print axioms BSDTrackA.finrank_ker_le_one_of_cyclic
#print axioms BSDTrackA.mwRank_le_one_of_cyclic_realization
#print axioms BSDTrackA.bsdRank_of_positive_realization
#print axioms BSDTrackA.bsdRank_of_selfAdjoint_realization
#print axioms BSDTrackA.finrank_ker_le_of_generated
#print axioms BSDTrackA.mwRank_le_of_generated_realization
#print axioms BSDTrackA.bsdRank_of_rank_two_of_order_le_three
#print axioms BSDTrackA.order_eq_two_of_rank_two
