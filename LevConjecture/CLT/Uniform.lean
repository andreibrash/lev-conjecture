import LevConjecture.CLT.TwoTime.Final

/-!
# Corollary 1: the CLT holds uniformly over groups, in Kolmogorov distance

For every `ε > 0` there is `n₀` such that for every finite abelian group `G` of order `n ≥ n₀`,
`sup_x |P((N - E N)/√(Var N) ≤ x) - Φ(x)| < ε`.

The proof follows the paper: along any sequence of groups with `|G_j| → ∞`,
* Theorem 1 (`clt`) gives `(N - c(n))/√n ⇒ N(0, σ²)`;
* the first paper's `main_theorem` and `variance_thm` give `(E N - c(n))/√n → 0`, `Var N/n → σ²`;
* a sandwich argument (Slutsky's lemma for deterministic shifts and scalings) gives pointwise
  convergence of the distribution functions of `(N - E N)/√(Var N)` to `Φ`;
* Pólya's theorem upgrades this to uniform convergence (`polya`), using that `Φ` is 1-Lipschitz;
* a contradiction argument turns the sequential statement into the uniform-in-`G` one.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The standard normal distribution function. -/
noncomputable def stdPhi : ℝ → ℝ := cdf (gaussianReal 0 1)

theorem gaussianPDFReal_le_one (z : ℝ) : gaussianPDFReal 0 1 z ≤ 1 := by
  rw [gaussianPDFReal_def]
  have h1 : 1 ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  have h2 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-(z - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc _ ≤ 1 * 1 := mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

/-- `Φ` is 1-Lipschitz (the standard normal density is at most 1). -/
theorem stdPhi_lip {x y : ℝ} (hxy : x ≤ y) : stdPhi y ≤ stdPhi x + (y - x) := by
  have hI : (gaussianReal 0 1) (Set.Ioc x y) ≤ ENNReal.ofReal (y - x) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ∫⁻ z in Set.Ioc x y, gaussianPDF 0 1 z ≤ ∫⁻ _ in Set.Ioc x y, 1 := by
          apply lintegral_mono; intro z
          show ENNReal.ofReal (gaussianPDFReal 0 1 z) ≤ 1
          exact ENNReal.ofReal_le_one.mpr (gaussianPDFReal_le_one z)
      _ = ENNReal.ofReal (y - x) := by
          rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioc]
  have hsub : Set.Iic y ⊆ Set.Iic x ∪ Set.Ioc x y := by
    intro z hz
    by_cases h : z ≤ x
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_not_ge h, hz⟩
  have hx0 : 0 ≤ stdPhi x := cdf_nonneg _ x
  have key : ENNReal.ofReal (stdPhi y) ≤ ENNReal.ofReal (stdPhi x + (y - x)) := by
    rw [ENNReal.ofReal_add hx0 (by linarith)]
    unfold stdPhi
    rw [ofReal_cdf, ofReal_cdf]
    calc (gaussianReal 0 1) (Set.Iic y) ≤ (gaussianReal 0 1) (Set.Iic x ∪ Set.Ioc x y) :=
          measure_mono hsub
      _ ≤ (gaussianReal 0 1) (Set.Iic x) + (gaussianReal 0 1) (Set.Ioc x y) :=
          measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hI
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp key

/-- **Pólya's theorem** for the standard normal limit: monotone `[0,1]`-valued functions that
converge pointwise to `Φ` converge uniformly. -/
theorem polya {F : ℕ → ℝ → ℝ} (hmono : ∀ j, Monotone (F j)) (h0 : ∀ j x, 0 ≤ F j x)
    (h1 : ∀ j x, F j x ≤ 1) (hpt : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (stdPhi x))) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, |F j x - stdPhi x| < ε := by
  intro ε hε
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.mp
    ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually (gt_mem_nhds hδ0))
  obtain ⟨U0, hU⟩ := Filter.eventually_atTop.mp
    ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually
      (lt_mem_nhds (show 1 - δ < 1 by linarith)))
  set U := max U0 L
  set K := ⌈(U - L) / δ⌉₊
  set g : ℕ → ℝ := fun k => L + k * δ with hg
  have hgK : U ≤ g K := by
    have h := Nat.le_ceil ((U - L) / δ)
    rw [div_le_iff₀ hδ0] at h
    simp only [hg]; linarith
  have hev : ∀ᶠ j in atTop, ∀ k ∈ Finset.range (K + 1), |F j (g k) - stdPhi (g k)| < δ := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact ((Metric.tendsto_nhds.mp (hpt (g k))) δ hδ0).mono
      (fun j hj => by rwa [Real.dist_eq] at hj)
  filter_upwards [hev] with j hj x
  have hP0 : 0 ≤ stdPhi x := cdf_nonneg _ x
  have hP1 : stdPhi x ≤ 1 := cdf_le_one _ x
  have hF0 := h0 j x
  have hF1 := h1 j x
  have hPm : Monotone stdPhi := monotone_cdf _
  by_cases hxL : x < L
  · have hg0 : g 0 = L := by simp [hg]
    have e0 := hj 0 (by simp)
    rw [hg0] at e0
    have hPL : stdPhi L < δ := hL L le_rfl
    have hFx : F j x ≤ F j L := hmono j hxL.le
    have hPx : stdPhi x ≤ stdPhi L := hPm hxL.le
    rw [abs_lt] at e0 ⊢
    constructor <;> linarith
  by_cases hxU : g K ≤ x
  · have eK := hj K (by simp)
    have hPK : 1 - δ < stdPhi (g K) := hU (g K) (le_trans (le_max_left _ _) hgK)
    have hFx : F j (g K) ≤ F j x := hmono j hxU
    have hPx : stdPhi (g K) ≤ stdPhi x := hPm hxU
    rw [abs_lt] at eK ⊢
    constructor <;> linarith
  push_neg at hxL hxU
  set k := ⌊(x - L) / δ⌋₊ with hk
  have hxl0 : 0 ≤ (x - L) / δ := div_nonneg (by linarith) hδ0.le
  have hk1 : g k ≤ x := by
    have h := Nat.floor_le hxl0
    rw [le_div_iff₀ hδ0] at h
    simp only [hg]; linarith
  have hk2 : x < g (k + 1) := by
    have h := Nat.lt_floor_add_one ((x - L) / δ)
    rw [← hk, div_lt_iff₀ hδ0] at h
    simp only [hg]; push_cast; linarith
  have hkK : k < K := by
    rw [hk, Nat.floor_lt hxl0]
    have : (x - L) / δ < (K : ℝ) := by
      rw [div_lt_iff₀ hδ0]; simp only [hg] at hxU; linarith
    exact this
  have ea := hj k (Finset.mem_range.mpr (by omega))
  have eb := hj (k + 1) (Finset.mem_range.mpr (by omega))
  have hgs : g (k + 1) = g k + δ := by simp only [hg]; push_cast; ring
  have la := stdPhi_lip hk1
  have lb := stdPhi_lip hk2.le
  have hFa : F j (g k) ≤ F j x := hmono j hk1
  have hFb : F j x ≤ F j (g (k + 1)) := hmono j hk2.le
  have hPa : stdPhi (g k) ≤ stdPhi x := hPm hk1
  rw [abs_lt] at ea eb ⊢
  constructor <;> linarith

theorem sig2_pos : 0 < sig2 := by
  unfold sig2
  have h : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  rw [h]
  have := Real.exp_one_gt_d9
  have h2 := Real.exp_pos (-2)
  nlinarith

/-- `P(N(0,σ²) ≤ σ y) = Φ(y)`. -/
theorem gauss_sig_Iic (y : ℝ) :
    (gaussianReal 0 sig2nn).real (Set.Iic (√sig2 * y)) = stdPhi y := by
  have hs : 0 < √sig2 := Real.sqrt_pos.mpr sig2_pos
  have hmap : (gaussianReal 0 1).map (fun z => √sig2 * z) = gaussianReal 0 sig2nn := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one]
      rw [Real.sq_sqrt sig2_nonneg]; rfl
  rw [← hmap, stdPhi, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
  congr 2
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  exact ⟨fun h => le_of_mul_le_mul_left h hs, fun h => mul_le_mul_of_nonneg_left h hs.le⟩

section Seq

variable (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
  [∀ j, DecidableEq (Gs j)]

/-- Pointwise convergence of the distribution function of `(N - c(n))/√n` (portmanteau). -/
theorem clt_cdf (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) (y : ℝ) :
    Tendsto (fun j => (uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).real
      {σ | ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
          / Real.sqrt (Fintype.card (Gs j)) ≤ y})
      atTop (𝓝 ((gaussianReal 0 sig2nn).real (Set.Iic y))) := by
  have h := (clt Gs hG).tendsto
  have hv : sig2nn ≠ 0 := by
    intro h0; have := congrArg (fun v : ℝ≥0 => (v : ℝ)) h0
    simp only [NNReal.coe_zero] at this
    exact (ne_of_gt sig2_pos) this
  have hfr : (gaussianReal 0 sig2nn) (frontier (Set.Iic y)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_mono_null (frontier_Iic_subset y) (measure_singleton y)
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := Set.Iic y)
    (by rw [Measure.coe_toProbabilityMeasure, Measure.map_id]; exact hfr)
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at key
  have key2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key
  refine key2.congr (fun j => ?_)
  simp only [Function.comp, measureReal_def]
  rw [Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  rfl

theorem tendsto_sqrt_logpow (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) (k : ℕ) :
    Tendsto (fun j => √(Real.log ((Fintype.card (Gs j) : ℝ) + 1) ^ k / Fintype.card (Gs j)))
      atTop (𝓝 0) := by
  have := ((tendsto_logpow_succ_div k).comp hG).sqrt
  rw [Real.sqrt_zero] at this
  exact this

/-- `Var N / n → σ²`. -/
theorem tendsto_var_div (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    Tendsto (fun j => VarN (Gs j) (Fintype.card (Gs j)) / Fintype.card (Gs j)) atTop
      (𝓝 sig2) := by
  obtain ⟨C, hC⟩ := variance_thm
  have hl := ((tendsto_logpow_succ_div 2).comp hG).const_mul C
  rw [mul_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hl
  filter_upwards [(tendsto_atTop.mp hG) 2] with j hj
  set n := Fintype.card (Gs j)
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 := (hC (Gs j) hj).2
  simp only [Function.comp, Real.norm_eq_abs]
  have e : VarN (Gs j) n / n - sig2
      = (VarN (Gs j) n - (Real.exp (-1) - 2 * Real.exp (-2)) * n) / n := by
    unfold sig2; field_simp
  rw [e, abs_div, abs_of_pos hN, mul_div_assoc']
  exact div_le_div_of_nonneg_right h2 hN.le

/-- `(E N - c(n))/√n → 0`. -/
theorem tendsto_mean_div (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    Tendsto (fun j => (EN (Gs j) (Fintype.card (Gs j)) - cN (Fintype.card (Gs j)))
      / √(Fintype.card (Gs j))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := main_theorem
  have hl := ((tendsto_sqrt_logpow Gs hG 2).add (tendsto_sqrt_logpow Gs hG 0)).const_mul |C|
  rw [add_zero, mul_zero] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hl
  filter_upwards [(tendsto_atTop.mp hG) 1] with j hj
  set n := Fintype.card (Gs j)
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hN
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h1 := hC (Gs j)
  simp only [Real.norm_eq_abs, sub_zero]
  rw [Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, Real.sqrt_sq hlog, pow_zero, Real.sqrt_one,
    abs_div, abs_of_pos hsn, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hsn]
  have hc : |EN (Gs j) n - cN n| ≤ C * Real.log ((n : ℝ) + 1) + C := by unfold cN; exact h1
  have : C * Real.log ((n : ℝ) + 1) + C ≤ |C| * (Real.log ((n : ℝ) + 1) + 1) := by
    have := le_abs_self C
    nlinarith
  linarith

/-- Pointwise convergence of the distribution function of `(N - E N)/√(Var N)` to `Φ`
(Slutsky's lemma for deterministic shifts and scalings). -/
theorem std_cdf_tendsto (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) (x : ℝ) :
    Tendsto (fun j => (uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).real
      {σ | ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - EN (Gs j) (Fintype.card (Gs j)))
          / Real.sqrt (VarN (Gs j) (Fintype.card (Gs j))) ≤ x})
      atTop (𝓝 (stdPhi x)) := by
  set s := √sig2 with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr sig2_pos
  -- the moving threshold
  set z : ℕ → ℝ := fun j => x * √(VarN (Gs j) (Fintype.card (Gs j)) / Fintype.card (Gs j))
    + (EN (Gs j) (Fintype.card (Gs j)) - cN (Fintype.card (Gs j))) / √(Fintype.card (Gs j))
    with hz
  have hzt : Tendsto z atTop (𝓝 (s * x)) := by
    have := ((tendsto_var_div Gs hG).sqrt.const_mul x).add (tendsto_mean_div Gs hG)
    rw [add_zero, mul_comm] at this
    exact this
  -- eventually the event is `{(N - c)/√n ≤ z j}`
  have hVpos : ∀ᶠ j in atTop, 0 < VarN (Gs j) (Fintype.card (Gs j)) / Fintype.card (Gs j) :=
    (tendsto_var_div Gs hG).eventually (lt_mem_nhds sig2_pos)
  have hset : ∀ᶠ j in atTop,
      {σ : Fin (Fintype.card (Gs j)) ≃ Gs j |
        ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - EN (Gs j) (Fintype.card (Gs j)))
          / Real.sqrt (VarN (Gs j) (Fintype.card (Gs j))) ≤ x}
      = {σ : Fin (Fintype.card (Gs j)) ≃ Gs j | ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
          / Real.sqrt (Fintype.card (Gs j)) ≤ z j} := by
    filter_upwards [hVpos, (tendsto_atTop.mp hG) 1] with j hV hj
    set n := Fintype.card (Gs j)
    have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hN
    have hVp : 0 < VarN (Gs j) n := by
      have := mul_pos hV hN; rwa [div_mul_cancel₀ _ hN.ne'] at this
    have hsV : 0 < √(VarN (Gs j) n) := Real.sqrt_pos.mpr hVp
    have hzj : z j = (x * √(VarN (Gs j) n) + EN (Gs j) n - cN n) / √(n : ℝ) := by
      simp only [hz]
      rw [Real.sqrt_div' _ hN.le]
      field_simp
      ring
    ext σ
    simp only [Set.mem_setOf_eq]
    rw [hzj, div_le_iff₀ hsV, div_le_div_iff_of_pos_right hsn]
    constructor <;> intro h <;> linarith
  -- the sandwich
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlo := clt_cdf Gs hG (s * (x - δ))
  have hhi := clt_cdf Gs hG (s * (x + δ))
  rw [gauss_sig_Iic] at hlo hhi
  have hzin : ∀ᶠ j in atTop, s * (x - δ) ≤ z j ∧ z j ≤ s * (x + δ) := by
    have hsd : 0 < s * δ := mul_pos hs hδ0
    filter_upwards [hzt.eventually (lt_mem_nhds (show s * (x - δ) < s * x by nlinarith)),
      hzt.eventually (gt_mem_nhds (show s * x < s * (x + δ) by nlinarith))] with j h1 h2
    exact ⟨h1.le, h2.le⟩
  have e1 := (Metric.tendsto_nhds.mp hlo) δ hδ0
  have e2 := (Metric.tendsto_nhds.mp hhi) δ hδ0
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hset.and (hzin.and (e1.and e2)))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨hS, ⟨hz1, hz2⟩, d1, d2⟩ := hJ j hj
  rw [Real.dist_eq] at d1 d2 ⊢
  rw [hS]
  set μ := uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))
  set W : (Fin (Fintype.card (Gs j)) ≃ Gs j) → ℝ := fun σ =>
    ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
      / Real.sqrt (Fintype.card (Gs j))
  have m1 : μ.real {σ | W σ ≤ s * (x - δ)} ≤ μ.real {σ | W σ ≤ z j} :=
    measureReal_mono (fun σ (h : W σ ≤ _) => show W σ ≤ _ from le_trans h hz1)
  have m2 : μ.real {σ | W σ ≤ z j} ≤ μ.real {σ | W σ ≤ s * (x + δ)} :=
    measureReal_mono (fun σ (h : W σ ≤ _) => show W σ ≤ _ from le_trans h hz2)
  have l1 := stdPhi_lip (show x - δ ≤ x by linarith)
  have l2 := stdPhi_lip (show x ≤ x + δ by linarith)
  have p1 : stdPhi (x - δ) ≤ stdPhi x := monotone_cdf _ (show x - δ ≤ x by linarith)
  have p2 : stdPhi x ≤ stdPhi (x + δ) := monotone_cdf _ (show x ≤ x + δ by linarith)
  rw [abs_lt] at d1 d2 ⊢
  constructor <;> linarith

/-- **Corollary 1, sequential form.** Along any sequence of groups with `|G_j| → ∞`, the
distribution functions of `(N - E N)/√(Var N)` converge to `Φ` uniformly. -/
theorem clt_uniform_seq (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x : ℝ,
      |(uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).real
          {σ | ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ)
              - EN (Gs j) (Fintype.card (Gs j)))
            / Real.sqrt (VarN (Gs j) (Fintype.card (Gs j))) ≤ x} - stdPhi x| < ε := by
  refine polya (fun j => ?_) (fun j x => measureReal_nonneg) (fun j x => ?_)
    (std_cdf_tendsto Gs hG)
  · intro a b hab
    exact measureReal_mono (fun σ (h : _ ≤ a) => show _ ≤ b from le_trans h hab)
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

end Seq

/-- **Corollary 1.** For every `ε > 0` there is `n₀` such that for every finite abelian group `G`
of order `n ≥ n₀` and every `x ∈ ℝ`,
`|P((N - E N)/√(Var N) ≤ x) - Φ(x)| < ε`, where `Φ` is the standard normal distribution
function and `σ` is a uniformly random ordering of `G`. -/
theorem clt_uniform :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G → ∀ x : ℝ,
        |(uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
            {σ | ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - EN G (Fintype.card G))
              / Real.sqrt (VarN G (Fintype.card G)) ≤ x}
          - cdf (gaussianReal 0 1) x| < ε := by
  intro ε hε
  by_contra hcon
  push_neg at hcon
  choose Gs i1 i2 i3 hn x hx using hcon
  have hG : Tendsto (fun j => @Fintype.card (Gs j) (i2 j)) atTop atTop :=
    tendsto_atTop_mono hn tendsto_id
  obtain ⟨j, hj⟩ := (@clt_uniform_seq Gs i1 i2 i3 hG ε hε).exists
  exact absurd (hj (x j)) (not_lt.mpr (hx j))

end CLT
end LevConjecture
