import LevConjecture.CLT.TwoTime.Final
import LevConjecture.CLT.Rate.FinalRate
import LevConjecture.CLT.Prefix.JointP2
import LevConjecture.CLT.Uniform
import LevConjecture.CLT.Kolmogorov

/-! Axiom audit for the CLT paper: every Lean result named in the table of the section
"Machine-checked proof in Lean". Each should report only `propext`, `Classical.choice`
and `Quot.sound`. -/

open LevConjecture LevConjecture.CLT

-- headline
#print axioms LevConjecture.CLT.clt
#print axioms LevConjecture.CLT.key_hyp
#print axioms LevConjecture.CLT.clt_of_key
-- reusable martingale CLT
#print axioms MartingaleCLT.norm_local
#print axioms MartingaleCLT.charFun_bound
#print axioms MartingaleCLT.tendstoInDistribution_sum
-- decomposition and martingale structure
#print axioms LevConjecture.CLT.decomposition
#print axioms LevConjecture.CLT.piK_eq_avg_swap
#print axioms LevConjecture.CLT.martingale_orth
#print axioms LevConjecture.CLT.sum_Mpart
#print axioms LevConjecture.CLT.sum_Mpart_sq
#print axioms LevConjecture.CLT.sum_piK_mul
-- avoidance and the martingale part
#print axioms LevConjecture.CLT.prob_atoms
#print axioms LevConjecture.CLT.prob_atoms_crude
#print axioms LevConjecture.CLT.cond_pred
#print axioms LevConjecture.CLT.prob_cfg_good
#print axioms LevConjecture.CLT.prob_cfg_le
#print axioms LevConjecture.CLT.avoid_explicit
#print axioms LevConjecture.CLT.ghost_prob
#print axioms LevConjecture.CLT.mean_piK
#print axioms LevConjecture.CLT.mean_piK_sq
#print axioms LevConjecture.CLT.mean_piK_dev
#print axioms LevConjecture.CLT.mean_abs_Q_sub_V
#print axioms LevConjecture.CLT.mean_abs_Vc
#print axioms LevConjecture.CLT.tendsto_sig2n
#print axioms LevConjecture.CLT.hQ_uniform
#print axioms LevConjecture.CLT.martingale_part_clt
-- reduction to the key estimate
#print axioms LevConjecture.CLT.sum_B_sq
#print axioms LevConjecture.CLT.mean_B_sq
#print axioms LevConjecture.CLT.mean_B_sq_small
-- the key estimate
#print axioms LevConjecture.CLT.keyErr_eq
#print axioms LevConjecture.CLT.abs_mean_N_inc_le
#print axioms LevConjecture.CLT.sum_Z_inc_swap
#print axioms LevConjecture.CLT.pointwise_cfg
#print axioms LevConjecture.CLT.Gamma_expand
#print axioms LevConjecture.CLT.strad_term_eq
#print axioms LevConjecture.CLT.prob_atoms_gen
#print axioms LevConjecture.CLT.Esm_swap
#print axioms LevConjecture.CLT.card_fib_M1
#print axioms LevConjecture.CLT.card_fib_M2
#print axioms LevConjecture.CLT.good_diff
#print axioms LevConjecture.CLT.WtG_O_zero
#print axioms LevConjecture.CLT.dO_eq
#print axioms LevConjecture.CLT.card_H1set_sharp
#print axioms LevConjecture.CLT.card_H2set_sharp
#print axioms LevConjecture.CLT.leftover_le
#print axioms LevConjecture.CLT.leftover_total
#print axioms LevConjecture.CLT.trunc_bound
#print axioms LevConjecture.CLT.oSum_eq
#print axioms LevConjecture.CLT.OP_approx
#print axioms LevConjecture.CLT.Gamma_approx
#print axioms LevConjecture.CLT.Gamma_near
#print axioms LevConjecture.CLT.Theta_mid
#print axioms LevConjecture.CLT.Theta_small
#print axioms LevConjecture.CLT.Theta_tail
#print axioms LevConjecture.CLT.abs_keyErr_le
#print axioms LevConjecture.CLT.keyErr_param
-- rate of convergence
#print axioms MartingaleCLT.charFun_bound_sharp
#print axioms MartingaleCLT.charFun_bound_stopped
#print axioms LevConjecture.CLT.sig2n_rate
#print axioms LevConjecture.CLT.mean_abs_Q_sum
#print axioms LevConjecture.CLT.mean_Vc_ge
#print axioms LevConjecture.CLT.errG_rate
#print axioms LevConjecture.CLT.quad_rate
#print axioms LevConjecture.CLT.keyErr_param_sum
#print axioms LevConjecture.CLT.keyErr_rate
#print axioms LevConjecture.CLT.B_rate
#print axioms LevConjecture.CLT.clt_rate
#print axioms LevConjecture.CLT.clt_prefix
#print axioms LevConjecture.CLT.clt_prefix_of_key
#print axioms LevConjecture.CLT.clt_joint
#print axioms LevConjecture.CLT.clt_lincomb
#print axioms LevConjecture.CLT.martingale_part_cltJ
#print axioms LevConjecture.Prefix.second_orderP_thm
#print axioms LevConjecture.Prefix.variance_thmP
#print axioms LevConjecture.Prefix.EZZP_expansion
#print axioms LevConjecture.Prefix.dPP_full
#print axioms LevConjecture.CLT.key_hypP
#print axioms LevConjecture.CLT.keyErr_paramP
#print axioms LevConjecture.CLT.ThetaP_mid
#print axioms LevConjecture.CLT.Gamma_approxX
#print axioms LevConjecture.CLT.OP_approxX
#print axioms LevConjecture.CLT.oSumX_eq
#print axioms LevConjecture.CLT.decompositionP
#print axioms LevConjecture.CLT.sum_MpartP_sq
#print axioms LevConjecture.CLT.martingale_part_cltP
#print axioms LevConjecture.CLT.sig2nP_eq
#print axioms LevConjecture.CLT.sigJ_eq
#print axioms LevConjecture.CLT.Cn_eq
#print axioms LevConjecture.CLT.tendsto_Cn
#print axioms LevConjecture.CLT.Kfun_eq
#print axioms LevConjecture.CLT.Vocc_sig2nP
#print axioms LevConjecture.CLT.mean_B_sq_smallP
-- Corollary 1
#print axioms LevConjecture.CLT.clt_uniform
#print axioms LevConjecture.CLT.clt_uniform_seq
#print axioms LevConjecture.CLT.polya
#print axioms LevConjecture.CLT.std_cdf_tendsto
-- Corollary 2
#print axioms LevConjecture.CLT.clt_kolmogorov
#print axioms LevConjecture.CLT.clt_kolmogorov_std
#print axioms LevConjecture.CLT.kolmogorov_core
#print axioms Esseen.kolmogorov_of_charFun
#print axioms Esseen.smoothing_ineq
#print axioms Esseen.smoothed_diff_le
#print axioms Esseen.conv_fourier
