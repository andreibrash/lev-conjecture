import LevConjecture.CLT.BiasVariance

/-!
# CLT, part 9: the theorem, assuming the key covariance estimate

`clt_of_key`: if `KeyHyp` holds then `(N - n(1 - (1-1/n)^n)) / √n → 𝒩(0, e⁻¹ - 2e⁻²)` in distribution for
every sequence of finite abelian groups with `|G_j| → ∞`. The step from `M/√n` to `(N - c)/√n` is a
characteristic-function version of Slutsky's lemma: `E B² = o(n)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Complex
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

theorem tendsto_logpow_succ_div (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ k / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 := (h.comp hn1).const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ h2
  · have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log ((n : ℝ) + 1) ^ k := by
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    simp only [Function.comp, one_mul, add_zero]
    rw [div_le_iff₀ (by linarith)]
    have : 2 * (Real.log ((n : ℝ) + 1) ^ k / ((n : ℝ) + 1)) * n
        = Real.log ((n : ℝ) + 1) ^ k * (2 * n / ((n : ℝ) + 1)) := by ring
    rw [this]
    have h2n : (1 : ℝ) ≤ 2 * n / ((n : ℝ) + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith

/-- **`E B² = o(n)`**, uniformly over groups, given `KeyHyp`. -/
theorem mean_B_sq_small (hK : KeyHyp) : ∀ ε > 0, ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G], N0 ≤ Fintype.card G →
    (∑ σ : Fin (Fintype.card G) ≃ G, Bpart (σ : Fin (Fintype.card G) → G) ^ 2)
      / Fintype.card (Fin (Fintype.card G) ≃ G) ≤ ε * Fintype.card G := by
  intro ε hε
  obtain ⟨C1, hC1⟩ := variance_thm
  obtain ⟨C2, hC2⟩ := main_theorem
  obtain ⟨N1, hN1⟩ := hK (ε / 8) (by positivity)
  obtain ⟨N2, hN2⟩ := hQ_uniform (ε / 8) (by positivity)
  -- deterministic terms
  have t1 := (tendsto_logpow_succ_div 2).const_mul (|C1|)
  have t2 := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
  have t3 := (((tendsto_logpow_succ_div 2).const_mul (2 * C2 ^ 2)).add
    ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 * C2 ^ 2)))
  simp only [mul_zero] at t1
  rw [Real.sqrt_zero] at t2
  simp only [mul_zero, add_zero] at t3
  have e1 := t1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  have e2 := t2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  have e3 := t3.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  obtain ⟨N3, hN3⟩ := (e1.and (e2.and e3)).exists_forall_of_atTop
  refine ⟨max (max N1 N2) (max N3 2), fun G _ _ _ hn => ?_⟩
  set n := Fintype.card G with hndef
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨d1, d2, d3⟩ := hN3 n hn3
  have hnpos : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [mean_B_sq hnpos e]
  -- Var N
  have hV := (hC1 G hn4).2
  have hVar : |VarN G n / n - sig2| ≤ |C1| * Real.log ((n : ℝ) + 1) ^ 2 / n := by
    unfold sig2
    rw [show VarN G n / n - (Real.exp (-1) - 2 * Real.exp (-2))
      = (VarN G n - (Real.exp (-1) - 2 * Real.exp (-2)) * n) / n by field_simp, abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    exact hV.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  -- E Vc
  have hVc : |(∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G) - sig2|
      ≤ Real.sqrt (1 / n) + ε / 8 := by
    have hq := (hN2 n hn2 G e).le
    have hqv := mean_abs_Q_sub_V e
    rw [show (∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G) - sig2
      = (∑ σ : Fin n ≃ G, (Vc (σ : Fin n → G) - sig2)) / Fintype.card (Fin n ≃ G) by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp]
    rw [abs_div, abs_of_pos hord]
    calc |∑ σ : Fin n ≃ G, (Vc (σ : Fin n → G) - sig2)| / Fintype.card (Fin n ≃ G)
        ≤ (∑ σ : Fin n ≃ G, (|Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Qv (σ : Fin n → G) - sig2|))
            / Fintype.card (Fin n ≃ G) := by
          apply div_le_div_of_nonneg_right _ hord.le
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => ?_))
          calc |Vc (σ : Fin n → G) - sig2|
              = |(Qv (σ : Fin n → G) - sig2) - (Qv (σ : Fin n → G) - Vc (σ : Fin n → G))| := by ring_nf
            _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
      _ = _ := by rw [sum_add_distrib, add_div]
      _ ≤ _ := add_le_add hqv hq
  -- E N
  have hE := hC2 G
  have hEN : ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n) ^ 2
      ≤ 2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2 := by
    have : |(∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n|
        ≤ C2 * Real.log ((n : ℝ) + 1) + C2 := hE
    have hab := sq_abs ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n)
    rw [← hab]
    have h0 := abs_nonneg ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n)
    nlinarith [sq_nonneg (C2 * Real.log ((n : ℝ) + 1) - C2)]
  have hkey := hN1 G hn1
  -- assemble
  have hVarN : (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G)
      - ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G)) ^ 2 = VarN G n := rfl
  rw [hVarN]
  rw [abs_le] at hVar hVc hkey
  have hVar' : VarN G n ≤ n * sig2 + |C1| * Real.log ((n : ℝ) + 1) ^ 2 := by
    have := hVar.2
    rw [sub_le_iff_le_add, div_le_iff₀ hN] at this
    have h' : |C1| * Real.log ((n : ℝ) + 1) ^ 2 / n * n = |C1| * Real.log ((n : ℝ) + 1) ^ 2 := by
      field_simp
    nlinarith
  have d1' : |C1| * Real.log ((n : ℝ) + 1) ^ 2 ≤ ε / 8 * n := by
    have := d1.le
    rw [mul_div_assoc', div_le_iff₀ hN] at this
    exact this
  have d3' : 2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2 ≤ ε / 8 * n := by
    have := d3.le
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hN] at this
    simpa [mul_one_div] using this
  have d2' : Real.sqrt (1 / n) ≤ ε / 8 := d2.le
  nlinarith [hVc.1, hVc.2, hkey.1, hkey.2]

theorem norm_cexp_sub_cexp (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)
      = Complex.exp ((b : ℂ) * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at this

/-- **CLT, given the key covariance estimate.** -/
theorem clt_of_key (hK : KeyHyp) (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
          / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 sig2nn) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun j => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable (fun t => ?_)
  have hM := (martingale_part_clt Gs hG).tendsto_charFun t
  -- the difference of characteristic functions tends to zero
  set a : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j => ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
      / Real.sqrt (Fintype.card (Gs j)))) t with ha
  set b : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j => Mpart (σ : Fin (Fintype.card (Gs j)) → Gs j) / Real.sqrt (Fintype.card (Gs j)))) t with hb
  have hdiff : Tendsto (fun j => ‖a j - b j‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := mean_B_sq_small hK ((ε / (|t| + 1)) ^ 2) (by positivity)
    obtain ⟨J, hJ⟩ := (tendsto_atTop.mp hG) (max N0 1) |>.exists_forall_of_atTop
    refine ⟨J, fun j hj => ?_⟩
    have hnj := hJ j hj
    set n := Fintype.card (Gs j)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnj
    have hnN : N0 ≤ n := le_trans (le_max_left _ _) hnj
    have hN : (0 : ℝ) < n := by exact_mod_cast hn1
    have hord : (0 : ℝ) < Fintype.card (Fin n ≃ Gs j) := by exact_mod_cast Fintype.card_pos
    have hB := hN0 (Gs j) hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    simp only [ha, hb]
    rw [MartingaleCLT.charFun_uniformOn_map, MartingaleCLT.charFun_uniformOn_map, ← sub_div,
      ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hpt : ∀ σ : Fin n ≃ Gs j,
        ‖Complex.exp (((t * (((Ndist (σ : Fin n → Gs j) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (Mpart (σ : Fin n → Gs j) / Real.sqrt n) : ℝ) : ℂ) * I)‖
        ≤ |t| * |Bpart (σ : Fin n → Gs j)| / Real.sqrt n := by
      intro σ
      refine (norm_cexp_sub_cexp _ _).trans (le_of_eq ?_)
      have hdec := decomposition (σ : Fin n → Gs j) (by omega)
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
      have hB' : (Ndist (σ : Fin n → Gs j) : ℝ) - cN n
          = Mpart (σ : Fin n → Gs j) + Bpart (σ : Fin n → Gs j) := by unfold cN; linarith
      have : t * (((Ndist (σ : Fin n → Gs j) : ℝ) - cN n) / Real.sqrt n)
          - t * (Mpart (σ : Fin n → Gs j) / Real.sqrt n) = t * (Bpart (σ : Fin n → Gs j) / Real.sqrt n) := by
        rw [hB']; ring
      rw [this, abs_mul, abs_div, abs_of_pos hs]; ring
    calc ‖∑ σ : Fin n ≃ Gs j, (Complex.exp (((t * (((Ndist (σ : Fin n → Gs j) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (Mpart (σ : Fin n → Gs j) / Real.sqrt n) : ℝ) : ℂ) * I))‖
          / (Fintype.card (Fin n ≃ Gs j) : ℝ)
        ≤ (∑ σ : Fin n ≃ Gs j, |t| * |Bpart (σ : Fin n → Gs j)| / Real.sqrt n)
          / Fintype.card (Fin n ≃ Gs j) :=
          div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum (fun σ _ => hpt σ))) hord.le
      _ = |t| / Real.sqrt n * ((∑ σ : Fin n ≃ Gs j, |Bpart (σ : Fin n → Gs j)|) / Fintype.card (Fin n ≃ Gs j)) := by
          rw [mul_div_assoc', mul_sum, sum_div, sum_div]
          refine sum_congr rfl (fun σ _ => by ring)
      _ ≤ |t| / Real.sqrt n * Real.sqrt ((∑ σ : Fin n ≃ Gs j, Bpart (σ : Fin n → Gs j) ^ 2)
            / Fintype.card (Fin n ≃ Gs j)) :=
          mul_le_mul_of_nonneg_left (mean_abs_le_sqrt _) (by positivity)
      _ ≤ |t| / Real.sqrt n * Real.sqrt ((ε / (|t| + 1)) ^ 2 * n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)
      _ = |t| * (ε / (|t| + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
          field_simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg t]
  have hd : Tendsto (fun j => a j - b j) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  have := hd.add hM
  rw [zero_add] at this
  refine this.congr (fun j => ?_)
  simp only [ha, hb]
  ring

#print axioms clt_of_key

end CLT
end LevConjecture
