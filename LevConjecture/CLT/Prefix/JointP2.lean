import LevConjecture.CLT.Prefix.JointP

/-!
# Prefix CLT, part 6: the finite-dimensional distributions

`clt_lincomb`: `Σ_i ((N_{m_i} - c_{m_i})/√n) λ_i → 𝒩(0, Σ λ_i λ_{i'} K(α_i, α_{i'}))`;
`clt_joint`: the vector `((N_{m_i} - c_{m_i})/√n)_i` converges to `multivariateGaussian 0 K`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Complex
open scoped NNReal Matrix

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} {k : ℕ}

/-! ### The covariance kernel -/

/-- `K(α, β) = e^{-α∨β}(1 - e^{-α∧β}) - (α∧β) e^{-(α+β)}`. -/
noncomputable def Kfun (α β : ℝ) : ℝ :=
  Real.exp (-max α β) * (1 - Real.exp (-min α β)) - min α β * Real.exp (-(α + β))

theorem Kfun_comm (α β : ℝ) : Kfun α β = Kfun β α := by
  unfold Kfun; rw [max_comm, min_comm, add_comm]

/-- `K(α, β) = e^{-α-β}(e^{α∧β} - 1 - α∧β)`. -/
theorem Kfun_eq (α β : ℝ) : Kfun α β = Real.exp (-(α + β)) * (Real.exp (min α β) - 1 - min α β) := by
  unfold Kfun
  have e1 : Real.exp (-max α β) = Real.exp (-(α + β)) * Real.exp (min α β) := by
    rw [← Real.exp_add]; congr 1; linarith [min_add_max α β]
  have e2 : Real.exp (-max α β) * Real.exp (-min α β) = Real.exp (-(α + β)) := by
    rw [← Real.exp_add]; congr 1; linarith [min_add_max α β]
  rw [mul_sub, mul_one, e2, e1]; ring

theorem Kfun_self (α : ℝ) : Kfun α α = sig2P α := by
  unfold Kfun sig2P
  rw [max_self, min_self]
  have : Real.exp (-α) * Real.exp (-α) = Real.exp (-2 * α) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(α + α)) = Real.exp (-2 * α) := by ring_nf
  rw [h2, mul_sub, mul_one, this]; ring

/-- `Σ_{i,i'} λ_i λ_{i'} K(α_i, α_{i'})`. -/
noncomputable def sJ (αs : Fin k → ℝ) (lam : Fin k → ℝ) : ℝ :=
  ∑ i, ∑ i', lam i * lam i' * Kfun (αs i) (αs i')

/-- The covariance matrix. -/
noncomputable def Kmat (αs : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ := fun i i' => Kfun (αs i) (αs i')

theorem Cn_eq_minmax (n a b : ℕ) (hn : 1 ≤ n) (h1 : 1 ≤ min a b) (h2 : max a b ≤ n) :
    Cn n a b = (1 - 1 / (n : ℝ)) ^ (max a b - 1) * (1 - (1 - 1 / (n : ℝ)) ^ (min a b))
      - ((min a b : ℕ) : ℝ) / n * (1 - 1 / (n : ℝ)) ^ (a + b - 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    exact Cn_eq n a b hn (le_trans h1 (min_le_left a b)) h (le_trans (le_max_right a b) h2)
  · rw [Cn_comm, max_eq_left h, min_eq_right h, show a + b - 2 = b + a - 2 by omega]
    exact Cn_eq n b a hn (le_trans h1 (min_le_right a b)) h (le_trans (le_max_left a b) h2)

theorem eventually_one_le (ns ms : ℕ → ℕ) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / ns j) atTop (𝓝 α)) : ∀ᶠ j in atTop, 1 ≤ ms j := by
  filter_upwards [hα.eventually (lt_mem_nhds hα0)] with j hp
  by_contra h
  have : ms j = 0 := by omega
  rw [this] at hp; simp at hp

theorem eventually_two_le (ns ms : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / ns j) atTop (𝓝 α)) : ∀ᶠ j in atTop, 2 ≤ ms j := by
  have h1 : ∀ᶠ j in atTop, α / 2 < (ms j : ℝ) / ns j :=
    hα.eventually (lt_mem_nhds (show α / 2 < α by linarith))
  have h2 : ∀ᶠ j in atTop, 4 / α ≤ (ns j : ℝ) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
    exact this.eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2] with j hj1 hj2
  have hnpos : (0 : ℝ) < ns j := lt_of_lt_of_le (by positivity) hj2
  rw [lt_div_iff₀ hnpos] at hj1
  have : (2 : ℝ) < ms j := by
    have e : α / 2 * (4 / α) = 2 := by field_simp; ring
    have := mul_le_mul_of_nonneg_left hj2 (show (0 : ℝ) ≤ α / 2 by positivity)
    linarith
  have : 2 < ms j := by exact_mod_cast this
  omega

theorem tendsto_Cn (ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (as bs : ℕ → ℕ)
    (has : ∀ j, as j ≤ ns j) (hbs : ∀ j, bs j ≤ ns j) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : Tendsto (fun j => (as j : ℝ) / ns j) atTop (𝓝 α))
    (hβ : Tendsto (fun j => (bs j : ℝ) / ns j) atTop (𝓝 β)) :
    Tendsto (fun j => Cn (ns j) (as j) (bs j)) atTop (𝓝 (Kfun α β)) := by
  have hmx : Tendsto (fun j => ((max (as j) (bs j) : ℕ) : ℝ) / ns j) atTop (𝓝 (max α β)) :=
    (hα.max hβ).congr (fun j => by rw [Nat.cast_max, max_div_div_right (Nat.cast_nonneg _)])
  have hmn : Tendsto (fun j => ((min (as j) (bs j) : ℕ) : ℝ) / ns j) atTop (𝓝 (min α β)) :=
    (hα.min hβ).congr (fun j => by rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)])
  have hq_mx := tendsto_q_pow ns (fun j => max (as j) (bs j)) hn (max α β) hmx
  have hq_mn := tendsto_q_pow ns (fun j => min (as j) (bs j)) hn (min α β) hmn
  have hq_a := tendsto_q_pow ns as hn α hα
  have hq_b := tendsto_q_pow ns bs hn β hβ
  have hq : Tendsto (fun j => 1 - 1 / (ns j : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun j => 1 / (ns j : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hlim := ((hq_mx.div hq one_ne_zero).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_mn)).sub
    (hmn.mul ((hq_a.mul hq_b).div (hq.pow 2) (by norm_num)))
  have hval : Real.exp (-max α β) / 1 * (1 - Real.exp (-min α β))
      - min α β * (Real.exp (-α) * Real.exp (-β) / 1 ^ 2) = Kfun α β := by
    unfold Kfun
    have : Real.exp (-α) * Real.exp (-β) = Real.exp (-(α + β)) := by rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 2), eventually_one_le ns as α hα0 hα,
    eventually_one_le ns bs β hβ0 hβ] with j hj ha1 hb1
  have hN : (2 : ℝ) ≤ ns j := by exact_mod_cast hj
  have hq0 : (1 - 1 / (ns j : ℝ)) ≠ 0 := by
    have : 1 / (ns j : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hmn1 : 1 ≤ min (as j) (bs j) := le_min ha1 hb1
  have hmx1 : 1 ≤ max (as j) (bs j) := le_trans ha1 (le_max_left _ _)
  rw [Cn_eq_minmax (ns j) (as j) (bs j) (by omega) hmn1 (max_le (has j) (hbs j))]
  have e1 : (1 - 1 / (ns j : ℝ)) ^ (max (as j) (bs j) - 1)
      = (1 - 1 / (ns j : ℝ)) ^ (max (as j) (bs j)) / (1 - 1 / (ns j : ℝ)) := by
    rw [eq_div_iff hq0, ← pow_succ, Nat.sub_add_cancel hmx1]
  have e2 : (1 - 1 / (ns j : ℝ)) ^ (as j + bs j - 2)
      = (1 - 1 / (ns j : ℝ)) ^ (as j) * (1 - 1 / (ns j : ℝ)) ^ (bs j) / (1 - 1 / (ns j : ℝ)) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hq0), ← pow_add, ← pow_add]; congr 1; omega
  rw [e1, e2]
  rfl

theorem sigJ_nonneg (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : 0 ≤ sigJ n lam ms := by
  unfold sigJ
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hN : (0 : ℝ) < n := by exact_mod_cast hpos
  have hq0 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast hpos
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by have : 0 ≤ 1 / (n : ℝ) := by positivity
                                       linarith
  apply div_nonneg _ hN.le
  refine sum_nonneg (fun t _ => mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hq0 t) ?_))
  have := pow_le_one₀ hq0 hq1 (n := t)
  linarith

theorem tendsto_sigJ (ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (lam : Fin k → ℝ) (ms : Fin k → ℕ → ℕ)
    (hms : ∀ i j, ms i j ≤ ns j) (αs : Fin k → ℝ) (hα0 : ∀ i, 0 < αs i)
    (hα : ∀ i, Tendsto (fun j => (ms i j : ℝ) / ns j) atTop (𝓝 (αs i))) :
    Tendsto (fun j => sigJ (ns j) lam (fun i => ms i j)) atTop (𝓝 (sJ αs lam)) := by
  have := tendsto_finsetSum (univ : Finset (Fin k)) (fun i _ => tendsto_finsetSum (univ : Finset (Fin k))
    (fun i' _ => (tendsto_Cn ns hn (ms i) (ms i') (hms i) (hms i') (αs i) (αs i') (hα0 i) (hα0 i')
      (hα i) (hα i')).const_mul (lam i * lam i')))
  exact this.congr (fun j => (sigJ_eq (ns j) lam (fun i => ms i j)).symm)

theorem sJ_nonneg (ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (lam : Fin k → ℝ) (ms : Fin k → ℕ → ℕ)
    (hms : ∀ i j, ms i j ≤ ns j) (αs : Fin k → ℝ) (hα0 : ∀ i, 0 < αs i)
    (hα : ∀ i, Tendsto (fun j => (ms i j : ℝ) / ns j) atTop (𝓝 (αs i))) : 0 ≤ sJ αs lam :=
  ge_of_tendsto' (tendsto_sigJ ns hn lam ms hms αs hα0 hα) (fun j => sigJ_nonneg _ _ _)

/-! ### The martingale CLT for the combined martingale -/

noncomputable def XJ (σ : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) : ℝ :=
  WJ n lam ms t * inc (σ : Fin n → G) t / Real.sqrt n

theorem sum_XJ (σ : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    ∑ t ∈ range n, XJ σ lam ms t = MJ (σ : Fin n → G) lam ms / Real.sqrt n := by
  unfold XJ MJ; rw [sum_div]

theorem sum_XJ_sq (σ : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    ∑ t ∈ range n, XJ σ lam ms t ^ 2 = QJ (σ : Fin n → G) lam ms := by
  unfold XJ QJ
  rw [sum_div]
  refine sum_congr rfl (fun t _ => ?_)
  rw [div_pow, Real.sq_sqrt (n.cast_nonneg)]
  ring

theorem abs_XJ_le (σ : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) (ht : t < n) :
    |XJ σ lam ms t| ≤ (∑ i, |lam i|) / Real.sqrt n := by
  unfold XJ
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc |WJ n lam ms t| * |inc (σ : Fin n → G) t| ≤ (∑ i, |lam i|) * 1 :=
        mul_le_mul (abs_WJ_le n lam ms t) (abs_inc_le _ t ht) (abs_nonneg _)
          (sum_nonneg (fun i _ => abs_nonneg _))
    _ = _ := mul_one _

theorem QJ_le (σ : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    QJ (σ : Fin n → G) lam ms ≤ (∑ i, |lam i|) ^ 2 := by
  unfold QJ
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; rw [Nat.cast_zero, div_zero]; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  rw [div_le_iff₀ hn]
  calc ∑ t ∈ range n, WJ n lam ms t ^ 2 * inc (σ : Fin n → G) t ^ 2
      ≤ ∑ _t ∈ range n, (∑ i, |lam i|) ^ 2 := by
        refine sum_le_sum (fun t ht => ?_)
        have h1 := WJ_sq_le n lam ms t
        have h2 : inc (σ : Fin n → G) t ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_inc_le _ t (mem_range.mp ht))
        calc WJ n lam ms t ^ 2 * inc (σ : Fin n → G) t ^ 2 ≤ (∑ i, |lam i|) ^ 2 * 1 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := mul_one _
    _ = (∑ i, |lam i|) ^ 2 * n := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem XJ_mart (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) (ht : t < n) (φ : (Fin t → ℝ) → ℂ) :
    ∑ σ : Fin n ≃ G, φ (fun j => XJ σ lam ms j) * (XJ σ lam ms t : ℂ) = 0 := by
  have hinv : ∀ (σ : Fin n ≃ G) (b : Fin n), t ≤ b.val →
      (fun j : Fin t => XJ ((Equiv.swap ⟨t, ht⟩ b).trans σ) lam ms j) = (fun j : Fin t => XJ σ lam ms j) := by
    intro σ b hb
    funext j
    have hj := j.isLt
    unfold XJ inc
    rw [xi_swap_inv σ ⟨t, ht⟩ b (j.val + 1) j.isLt (by omega),
      piK_swap_inv σ ⟨t, ht⟩ b j.val j.isLt.le (by omega)]
  have hre := martingale_orth' (G := G) t ht (fun σ => (φ (fun j => XJ σ lam ms j)).re)
    (fun σ b hb => by simp only [hinv σ b hb])
  have him := martingale_orth' (G := G) t ht (fun σ => (φ (fun j => XJ σ lam ms j)).im)
    (fun σ b hb => by simp only [hinv σ b hb])
  have hX : ∀ σ : Fin n ≃ G, XJ σ lam ms t
      = (WJ n lam ms t / Real.sqrt n) * (xi (σ : Fin n → G) (t + 1) - piK (σ : Fin n → G) (t + 1)) := by
    intro σ; unfold XJ inc; ring
  have hre' : ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).re * XJ σ lam ms t = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).re
          * (WJ n lam ms t / Real.sqrt n * (xi (σ : Fin n → G) (t + 1) - piK (σ : Fin n → G) (t + 1)))
        = WJ n lam ms t / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).re
            * (xi (σ : Fin n → G) (t + 1) - piK (σ : Fin n → G) (t + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [hre, mul_zero]
  have him' : ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).im * XJ σ lam ms t = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).im
          * (WJ n lam ms t / Real.sqrt n * (xi (σ : Fin n → G) (t + 1) - piK (σ : Fin n → G) (t + 1)))
        = WJ n lam ms t / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => XJ σ lam ms j)).im
            * (xi (σ : Fin n → G) (t + 1) - piK (σ : Fin n → G) (t + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [him, mul_zero]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact hre'
  · rw [Complex.im_sum, Complex.zero_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact him'

theorem martingale_part_cltJ (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (k : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ → ℕ) (hms : ∀ i j, ms i j ≤ Fintype.card (Gs j))
    (αs : Fin k → ℝ) (hα0 : ∀ i, 0 < αs i)
    (hα : ∀ i, Tendsto (fun j => (ms i j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 (αs i))) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        MJ (σ : Fin (Fintype.card (Gs j)) → Gs j) lam (fun i => ms i j) / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 (sJ αs lam).toNNReal) := by
  set Λ := ∑ i, |lam i| with hΛ
  have hΛ0 : 0 ≤ Λ := sum_nonneg (fun i _ => abs_nonneg _)
  have hs0 := sJ_nonneg (fun j => Fintype.card (Gs j)) hG lam ms hms αs hα0 hα
  have hcl : Tendsto (fun j => Λ / Real.sqrt (Fintype.card (Gs j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 / Real.sqrt m) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr (fun m => ?_)
      rw [Real.sqrt_div' _ (m.cast_nonneg), Real.sqrt_one]
    have := (h1.comp hG).const_mul Λ
    rw [mul_zero] at this
    refine this.congr (fun j => ?_)
    simp only [Function.comp]; ring
  have hsig := tendsto_sigJ (fun j => Fintype.card (Gs j)) hG lam ms hms αs hα0 hα
  have hQ : Tendsto (fun j => (∑ σ : Fin (Fintype.card (Gs j)) ≃ Gs j,
      |∑ t ∈ range (Fintype.card (Gs j)), XJ σ lam (fun i => ms i j) t ^ 2 - (((sJ αs lam).toNNReal : ℝ≥0) : ℝ)|)
        / (Fintype.card (Fin (Fintype.card (Gs j)) ≃ Gs j) : ℝ)) atTop (𝓝 0) := by
    simp_rw [sum_XJ_sq]
    rw [Real.coe_toNNReal _ hs0]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hQ_uniformJ (ε / 2 / (Λ ^ 2 + 1)) (by positivity)
    obtain ⟨J1, hJ1⟩ := (tendsto_atTop.mp hG) N |>.exists_forall_of_atTop
    obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hsig) (ε / 2) (by positivity)
    refine ⟨max J1 J2, fun j hj => ?_⟩
    set n := Fintype.card (Gs j)
    haveI : Nonempty (Fin n ≃ Gs j) := ⟨(Fintype.equivFin (Gs j)).symm⟩
    have hord : (0 : ℝ) < Fintype.card (Fin n ≃ Gs j) := by exact_mod_cast Fintype.card_pos
    have h1 := hN n (hJ1 j (le_trans (le_max_left _ _) hj)) (Gs j) (Fintype.equivFin (Gs j)).symm k lam
      (fun i => ms i j)
    rw [← hΛ] at h1
    have h1' : Λ ^ 2 * (ε / 2 / (Λ ^ 2 + 1)) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg Λ]
    have h2 := hJ2 j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at h2
    have hpt : ∀ σ : Fin n ≃ Gs j, |QJ (σ : Fin n → Gs j) lam (fun i => ms i j) - sJ αs lam|
        ≤ |QJ (σ : Fin n → Gs j) lam (fun i => ms i j) - sigJ n lam (fun i => ms i j)|
          + |sigJ n lam (fun i => ms i j) - sJ αs lam| := fun σ => abs_sub_le _ _ _
    have hle : (∑ σ : Fin n ≃ Gs j, |QJ (σ : Fin n → Gs j) lam (fun i => ms i j) - sJ αs lam|)
          / Fintype.card (Fin n ≃ Gs j)
        ≤ (∑ σ : Fin n ≃ Gs j, |QJ (σ : Fin n → Gs j) lam (fun i => ms i j) - sigJ n lam (fun i => ms i j)|)
            / Fintype.card (Fin n ≃ Gs j) + |sigJ n lam (fun i => ms i j) - sJ αs lam| := by
      calc _ ≤ (∑ σ : Fin n ≃ Gs j, (|QJ (σ : Fin n → Gs j) lam (fun i => ms i j) - sigJ n lam (fun i => ms i j)|
              + |sigJ n lam (fun i => ms i j) - sJ αs lam|)) / Fintype.card (Fin n ≃ Gs j) :=
            div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
        _ = _ := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div]
            field_simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have key := MartingaleCLT.tendstoInDistribution_sum
    (Ω := fun j => Fin (Fintype.card (Gs j)) ≃ Gs j)
    (fun j t σ => XJ σ lam (fun i => ms i j) t) (fun j => Fintype.card (Gs j))
    (fun j t ht φ => XJ_mart lam (fun i => ms i j) t ht φ)
    (fun j => Λ / Real.sqrt (Fintype.card (Gs j))) (fun j => by positivity)
    (fun j t ht σ => abs_XJ_le σ lam (fun i => ms i j) t ht) hcl (Λ ^ 2)
    (fun j σ => by rw [sum_XJ_sq]; exact QJ_le σ lam (fun i => ms i j)) (sJ αs lam).toNNReal hQ
  simp_rw [sum_XJ] at key
  exact key

/-! ### Linear combinations -/

theorem clt_lincomb (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (k : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ → ℕ) (hms : ∀ i j, ms i j ≤ Fintype.card (Gs j))
    (αs : Fin k → ℝ) (hα0 : ∀ i, 0 < αs i)
    (hα : ∀ i, Tendsto (fun j => (ms i j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 (αs i))) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        ∑ i, ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms i j) : ℝ)
            - cP (Fintype.card (Gs j)) (ms i j)) / Real.sqrt (Fintype.card (Gs j)) * lam i)
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 (sJ αs lam).toNNReal) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun j => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable (fun t => ?_)
  have hM := (martingale_part_cltJ Gs hG k lam ms hms αs hα0 hα).tendsto_charFun t
  have hm2 : ∀ᶠ j in atTop, ∀ i, 2 ≤ ms i j :=
    eventually_all.mpr (fun i => eventually_two_le (fun j => Fintype.card (Gs j)) (ms i) hG (αs i) (hα0 i) (hα i))
  set a : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
      ∑ i, ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms i j) : ℝ)
            - cP (Fintype.card (Gs j)) (ms i j)) / Real.sqrt (Fintype.card (Gs j)) * lam i)) t with ha
  set b : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
      MJ (σ : Fin (Fintype.card (Gs j)) → Gs j) lam (fun i => ms i j) / Real.sqrt (Fintype.card (Gs j)))) t
    with hb
  set Lk : ℝ := (k : ℝ) * ∑ i, lam i ^ 2 + 1 with hLk
  have hLk0 : 0 < Lk := by rw [hLk]; positivity
  have hdiff : Tendsto (fun j => ‖a j - b j‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := mean_B_sq_smallP key_hypP ((ε / (|t| + 1)) ^ 2 / Lk) (by positivity)
    obtain ⟨J, hJ⟩ := ((tendsto_atTop.mp hG) (max N0 1)).and hm2 |>.exists_forall_of_atTop
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨hnj, hmj⟩ := hJ j hj
    set n := Fintype.card (Gs j)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnj
    have hnN : N0 ≤ n := le_trans (le_max_left _ _) hnj
    have hN : (0 : ℝ) < n := by exact_mod_cast hn1
    have hord : (0 : ℝ) < Fintype.card (Fin n ≃ Gs j) := by exact_mod_cast Fintype.card_pos
    -- the combined bias
    have hBi : ∀ i, (∑ σ : Fin n ≃ Gs j, BpartP (σ : Fin n → Gs j) (ms i j) ^ 2)
        / Fintype.card (Fin n ≃ Gs j) ≤ (ε / (|t| + 1)) ^ 2 / Lk * n :=
      fun i => hN0 (Gs j) (ms i j) hnN (hmj i) (hms i j)
    have hB : (∑ σ : Fin n ≃ Gs j, BJ (σ : Fin n → Gs j) lam (fun i => ms i j) ^ 2)
        / Fintype.card (Fin n ≃ Gs j) ≤ (ε / (|t| + 1)) ^ 2 * n := by
      calc _ ≤ (∑ σ : Fin n ≃ Gs j, (k : ℝ) * ∑ i, lam i ^ 2 * BpartP (σ : Fin n → Gs j) (ms i j) ^ 2)
            / Fintype.card (Fin n ≃ Gs j) :=
            div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => BJ_sq_le _ _ _)) hord.le
        _ = (k : ℝ) * ∑ i, lam i ^ 2 * ((∑ σ : Fin n ≃ Gs j, BpartP (σ : Fin n → Gs j) (ms i j) ^ 2)
            / Fintype.card (Fin n ≃ Gs j)) := by
            rw [← mul_sum, mul_div_assoc]
            congr 1
            rw [sum_comm, sum_div]
            refine sum_congr rfl (fun i _ => ?_)
            rw [← mul_sum, mul_div_assoc]
        _ ≤ (k : ℝ) * ∑ i, lam i ^ 2 * ((ε / (|t| + 1)) ^ 2 / Lk * n) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hBi i) (sq_nonneg _))
        _ = ((k : ℝ) * ∑ i, lam i ^ 2) * ((ε / (|t| + 1)) ^ 2 / Lk * n) := by
            rw [← sum_mul, ← mul_assoc]
        _ ≤ Lk * ((ε / (|t| + 1)) ^ 2 / Lk * n) := by
            apply mul_le_mul_of_nonneg_right (by rw [hLk]; linarith) (by positivity)
        _ = (ε / (|t| + 1)) ^ 2 * n := by field_simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    simp only [ha, hb]
    rw [MartingaleCLT.charFun_uniformOn_map, MartingaleCLT.charFun_uniformOn_map, ← sub_div,
      ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hpt : ∀ σ : Fin n ≃ Gs j,
        ‖Complex.exp (((t * (∑ i, ((Prefix.NdistP (σ : Fin n → Gs j) (ms i j) : ℝ) - cP n (ms i j))
              / Real.sqrt n * lam i) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (MJ (σ : Fin n → Gs j) lam (fun i => ms i j) / Real.sqrt n) : ℝ) : ℂ) * I)‖
        ≤ |t| * |BJ (σ : Fin n → Gs j) lam (fun i => ms i j)| / Real.sqrt n := by
      intro σ
      refine (norm_cexp_sub_cexp _ _).trans (le_of_eq ?_)
      have hdec := LJ_decomp (σ : Fin n → Gs j) (by omega) lam (fun i => ms i j) (fun i => hms i j)
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
      have hsum : ∑ i, ((Prefix.NdistP (σ : Fin n → Gs j) (ms i j) : ℝ) - cP n (ms i j)) / Real.sqrt n * lam i
          = (∑ i, lam i * ((Prefix.NdistP (σ : Fin n → Gs j) (ms i j) : ℝ) - cP n (ms i j))) / Real.sqrt n := by
        rw [sum_div]; refine sum_congr rfl (fun i _ => by ring)
      have : t * (∑ i, ((Prefix.NdistP (σ : Fin n → Gs j) (ms i j) : ℝ) - cP n (ms i j)) / Real.sqrt n * lam i)
          - t * (MJ (σ : Fin n → Gs j) lam (fun i => ms i j) / Real.sqrt n)
          = t * (BJ (σ : Fin n → Gs j) lam (fun i => ms i j) / Real.sqrt n) := by
        rw [hsum, hdec]; ring
      rw [this, abs_mul, abs_div, abs_of_pos hs]; ring
    calc ‖∑ σ : Fin n ≃ Gs j,
          (Complex.exp (((t * (∑ i, ((Prefix.NdistP (σ : Fin n → Gs j) (ms i j) : ℝ) - cP n (ms i j))
              / Real.sqrt n * lam i) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (MJ (σ : Fin n → Gs j) lam (fun i => ms i j) / Real.sqrt n) : ℝ) : ℂ) * I))‖
          / (Fintype.card (Fin n ≃ Gs j) : ℝ)
        ≤ (∑ σ : Fin n ≃ Gs j, |t| * |BJ (σ : Fin n → Gs j) lam (fun i => ms i j)| / Real.sqrt n)
          / Fintype.card (Fin n ≃ Gs j) :=
          div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum (fun σ _ => hpt σ))) hord.le
      _ = |t| / Real.sqrt n * ((∑ σ : Fin n ≃ Gs j, |BJ (σ : Fin n → Gs j) lam (fun i => ms i j)|)
            / Fintype.card (Fin n ≃ Gs j)) := by
          rw [mul_div_assoc', mul_sum, sum_div, sum_div]
          refine sum_congr rfl (fun σ _ => by ring)
      _ ≤ |t| / Real.sqrt n * Real.sqrt ((∑ σ : Fin n ≃ Gs j, BJ (σ : Fin n → Gs j) lam (fun i => ms i j) ^ 2)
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

/-! ### Joint convergence -/

theorem dot_Kmat (αs : Fin k → ℝ) (x : Fin k → ℝ) : x ⬝ᵥ (Kmat αs *ᵥ x) = sJ αs x := by
  unfold sJ Kmat
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun i' _ => by ring))

/-- **Joint central limit theorem for the first `m_1, …, m_k` steps.** -/
theorem clt_joint (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (k : ℕ) (αs : Fin k → ℝ) (hα0 : ∀ i, 0 < αs i) (ms : Fin k → ℕ → ℕ)
    (hms : ∀ i j, ms i j ≤ Fintype.card (Gs j))
    (hα : ∀ i, Tendsto (fun j => (ms i j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 (αs i))) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        (WithLp.toLp 2 (fun i => ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms i j) : ℝ)
            - cP (Fintype.card (Gs j)) (ms i j)) / Real.sqrt (Fintype.card (Gs j))) : EuclideanSpace ℝ (Fin k)))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (multivariateGaussian 0 (Kmat αs)) := by
  have hPSD : (Kmat αs).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · ext i i'
      simp only [Matrix.conjTranspose_apply, Kmat, star_trivial]
      exact Kfun_comm _ _
    · simp only [star_trivial]
      rw [dot_Kmat]
      exact sJ_nonneg (fun j => Fintype.card (Gs j)) hG x ms hms αs hα0 hα
  refine TendstoInDistribution.of_tendsto_charFun (fun j => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable (fun t => ?_)
  have hlin := (clt_lincomb Gs hG k (WithLp.ofLp t) ms hms αs hα0 hα).tendsto_charFun 1
  rw [Measure.map_id, charFun_gaussianReal] at hlin
  have hs0 := sJ_nonneg (fun j => Fintype.card (Gs j)) hG (WithLp.ofLp t) ms hms αs hα0 hα
  have hseq : ∀ j, charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
      (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
        ∑ i, ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms i j) : ℝ)
            - cP (Fintype.card (Gs j)) (ms i j)) / Real.sqrt (Fintype.card (Gs j)) * WithLp.ofLp t i)) 1
      = charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
      (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
        (WithLp.toLp 2 (fun i => ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms i j) : ℝ)
            - cP (Fintype.card (Gs j)) (ms i j)) / Real.sqrt (Fintype.card (Gs j))) : EuclideanSpace ℝ (Fin k)))) t := by
    intro j
    rw [charFun_map_eq_charFun_map_inner_one (Measurable.of_discrete.aemeasurable) t]
    congr 2
    funext σ
    simp only [PiLp.inner_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl (fun i _ => by ring)
  rw [Measure.map_id, charFun_multivariateGaussian hPSD]
  convert hlin.congr hseq using 2
  rw [inner_zero_right, Real.coe_toNNReal _ hs0, dot_Kmat]
  push_cast
  ring_nf

end CLT
end LevConjecture
