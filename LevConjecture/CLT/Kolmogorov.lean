import LevConjecture.CLT.Rate.FinalRate
import LevConjecture.CLT.Uniform
import LevConjecture.CLT.Esseen.Kolmogorov

/-!
# Corollary 2: a Kolmogorov-distance rate

For every `0 < a < 1/8` there is a constant `C` such that for every finite abelian group of order `n ≥ 2`,
* `sup_x |P((N - c(n))/(σ√n) ≤ x) - Φ(x)| ≤ C n^{-a}` (`clt_kolmogorov`), and
* `sup_x |P((N - E N)/√(Var N) ≤ x) - Φ(x)| ≤ C n^{-a}` (`clt_kolmogorov_std`).

The first follows from Theorem 2 (`clt_rate`) by the Esseen-type smoothing inequality
(`Esseen.kolmogorov_of_charFun`); the second from the first and the mean and variance theorems of
the earlier paper, by a change of location and scale.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

theorem sig2_le_one : sig2 ≤ 1 := by
  unfold sig2
  have := Real.exp_pos (-2)
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

theorem sig2nn_ne_zero : sig2nn ≠ 0 := by
  intro h0; have := congrArg (fun v : ℝ≥0 => (v : ℝ)) h0
  simp only [NNReal.coe_zero] at this
  exact (ne_of_gt sig2_pos) this

/-- The normalized count `(N - c(n))/√n` as a function of the ordering. -/
noncomputable def Xn (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (σ : Fin (Fintype.card G) ≃ G) : ℝ :=
  ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - cN (Fintype.card G)) / Real.sqrt (Fintype.card G)

/-- Its law under a uniformly random ordering. -/
noncomputable def lawX (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).map (Xn G)

section
variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

instance : IsProbabilityMeasure (lawX G) := by unfold lawX; infer_instance

theorem cdf_lawX (y : ℝ) :
    cdf (lawX G) y = (uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
      {σ | Xn G σ ≤ y} := by
  rw [cdf_eq_real, measureReal_def, measureReal_def, lawX,
    Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  rfl

theorem abs_Xn_aux {n : ℕ} (hn1 : 1 ≤ n) (Nd : ℕ) (hNdn : Nd ≤ n) :
    |((Nd : ℝ) - cN n) / Real.sqrt n| ≤ Real.sqrt n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
  have hNd : (Nd : ℝ) ≤ n := by exact_mod_cast hNdn
  have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn1
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hp0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ n := pow_nonneg hq0 _
  have hp1 : (1 - 1 / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
  have hc0 : 0 ≤ cN n := by unfold cN; nlinarith
  have hc1 : cN n ≤ n := by unfold cN; nlinarith
  have hNd0 : (0 : ℝ) ≤ Nd := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn, Real.mul_self_sqrt hN.le, abs_le]
  constructor <;> linarith

theorem abs_Xn_le (σ : Fin (Fintype.card G) ≃ G) :
    |Xn G σ| ≤ Real.sqrt (Fintype.card G) := by
  unfold Xn
  refine abs_Xn_aux Fintype.card_pos _ ?_
  unfold Ndist
  calc _ ≤ (Finset.univ : Finset (Fin (Fintype.card G))).card := Finset.card_image_le
    _ = Fintype.card G := Finset.card_fin _

theorem charFun_lawX_sub_one (t : ℝ) :
    ‖charFun (lawX G) t - 1‖ ≤ Real.sqrt (Fintype.card G) * |t| := by
  set U := uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))
  have h1 : charFun (lawX G) t = ∫ σ, cexp ((t : ℂ) * (Xn G σ : ℂ) * I) ∂U := by
    rw [lawX, charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have h2 : charFun (lawX G) t - 1 = ∫ σ, (cexp ((t : ℂ) * (Xn G σ : ℂ) * I) - 1) ∂U := by
    rw [h1, integral_sub Integrable.of_finite Integrable.of_finite]
    simp
  rw [h2]
  have hb : ∀ σ, ‖cexp ((t : ℂ) * (Xn G σ : ℂ) * I) - 1‖ ≤ Real.sqrt (Fintype.card G) * |t| := by
    intro σ
    have e : cexp ((t : ℂ) * (Xn G σ : ℂ) * I) = cexp (I * ((t * Xn G σ : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [e]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_Xn_le G σ) (abs_nonneg t)
  have := norm_integral_le_of_norm_le_const (μ := U) (Eventually.of_forall hb)
  simpa [measureReal_def] using this

end

/-- **Corollary 2, core estimate.** For `0 < a < 1/8` and `n ≥ 3`, the distribution function of
`(N - c(n))/√n` is within `C n^{-a} log n` of that of `N(0, σ²)`. -/
theorem kolmogorov_core (a : ℝ) (ha : 0 < a) (ha1 : a < 1 / 8) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G], 3 ≤ Fintype.card G → ∀ y : ℝ,
      |cdf (lawX G) y - cdf (gaussianReal 0 sig2nn) y|
        ≤ C1 * ((Fintype.card G : ℝ) ^ (-a) * Real.log (Fintype.card G)) := by
  obtain ⟨C, hC⟩ := clt_rate (1 / 2 - 4 * a) (by linarith)
  set K := max C 0
  refine ⟨12 + 32 * K + 6 / √(sig2nn : ℝ), add_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (le_max_right _ _))) (div_nonneg (by norm_num) (Real.sqrt_nonneg _)),
    fun G _ _ _ hn y => ?_⟩
  set n := Fintype.card G
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine Esseen.kolmogorov_of_charFun (lawX G) sig2nn sig2nn_ne_zero sig2_le_one a ha (by linarith)
    n K hn3 (le_max_right _ _) (charFun_lawX_sub_one G) (fun t _ => ?_) y
  have h := hC G t
  rw [show -(1 : ℝ) / 2 + (1 / 2 - 4 * a) = -(4 * a) by ring] at h
  have e : charFun (gaussianReal 0 sig2nn) t = ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ) := by
    rw [Esseen.charFun_gauss0]
    congr 2
    show -sig2 * t ^ 2 / 2 = -(t ^ 2 * sig2 / 2)
    ring
  rw [e]
  refine h.trans ?_
  have : 0 ≤ (1 + |t|) ^ 3 * (n : ℝ) ^ (-(4 * a)) := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

theorem trivial_bound_two {a : ℝ} (ha : a ≤ 1) {u b : ℝ} (ha0 : 0 ≤ u) (ha1 : u ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |u - b| ≤ 4 * ((2 : ℝ) ^ (-a) * Real.log 2) := by
  have h1 : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-a) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ -a by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have h2 := Real.log_two_gt_d9
  have h3 : |u - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith

/-- **Corollary 2 (first part)**, with a logarithm. -/
theorem clt_kolmogorov_log (a : ℝ) (ha : 0 < a) (ha1 : a < 1 / 8) : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    2 ≤ Fintype.card G → ∀ x : ℝ,
      |(uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
          {σ | ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - cN (Fintype.card G))
            / (Real.sqrt sig2 * Real.sqrt (Fintype.card G)) ≤ x}
        - cdf (gaussianReal 0 1) x|
      ≤ C * ((Fintype.card G : ℝ) ^ (-a) * Real.log (Fintype.card G)) := by
  obtain ⟨C1, hC10, hC1⟩ := kolmogorov_core a ha ha1
  refine ⟨max C1 4, fun G _ _ _ hn2 x => ?_⟩
  set n := Fintype.card G
  set U := uniformOn (Set.univ : Set (Fin n ≃ G))
  have hs : 0 < Real.sqrt sig2 := Real.sqrt_pos.mpr sig2_pos
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
  have hset : {σ : Fin n ≃ G | ((Ndist (σ : Fin n → G) : ℝ) - cN n)
      / (Real.sqrt sig2 * Real.sqrt n) ≤ x} = {σ | Xn G σ ≤ Real.sqrt sig2 * x} := by
    ext σ
    show ((Ndist (σ : Fin n → G) : ℝ) - cN n) / (Real.sqrt sig2 * Real.sqrt n) ≤ x
      ↔ Xn G σ ≤ Real.sqrt sig2 * x
    rw [Xn, div_le_iff₀ (mul_pos hs hsn), div_le_iff₀ hsn]
    constructor <;> intro h <;> linarith
  rw [hset, ← cdf_lawX, ← stdPhi, ← gauss_sig_Iic, ← cdf_eq_real]
  have hfac : 0 ≤ (n : ℝ) ^ (-a) * Real.log n :=
    mul_nonneg (Real.rpow_nonneg hN.le _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h2 : n = 2 := by omega
    have := trivial_bound_two (a := a) (by linarith) (cdf_nonneg (lawX G) (Real.sqrt sig2 * x))
      (cdf_le_one _ _) (cdf_nonneg (gaussianReal 0 sig2nn) (Real.sqrt sig2 * x)) (cdf_le_one _ _)
    rw [h2] at hfac ⊢
    push_cast at hfac ⊢
    calc _ ≤ 4 * ((2 : ℝ) ^ (-a) * Real.log 2) := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
  · exact (hC1 G h3 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfac)

/-! ### The standardized version -/

/-- A pdf-bound version of the Lipschitz estimate for `Φ`. -/
theorem stdPhi_le_of_pdf {u v M : ℝ} (huv : u ≤ v) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Set.Ioc u v, gaussianPDFReal 0 1 y ≤ M) : stdPhi v ≤ stdPhi u + M * (v - u) := by
  have hI : (gaussianReal 0 1) (Set.Ioc u v) ≤ ENNReal.ofReal (M * (v - u)) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc ∫⁻ z in Set.Ioc u v, gaussianPDF 0 1 z ≤ ∫⁻ _ in Set.Ioc u v, ENNReal.ofReal M := by
          apply setLIntegral_mono measurable_const
          intro z hz
          show ENNReal.ofReal (gaussianPDFReal 0 1 z) ≤ ENNReal.ofReal M
          exact ENNReal.ofReal_le_ofReal (hM z hz)
      _ = ENNReal.ofReal (M * (v - u)) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioc, ← ENNReal.ofReal_mul hM0]
  have hsub : Set.Iic v ⊆ Set.Iic u ∪ Set.Ioc u v := by
    intro z hz
    by_cases h : z ≤ u
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_not_ge h, hz⟩
  have hx0 : 0 ≤ stdPhi u := cdf_nonneg _ u
  have hMv : 0 ≤ M * (v - u) := mul_nonneg hM0 (by linarith)
  have key : ENNReal.ofReal (stdPhi v) ≤ ENNReal.ofReal (stdPhi u + M * (v - u)) := by
    rw [ENNReal.ofReal_add hx0 hMv]
    unfold stdPhi
    rw [ofReal_cdf, ofReal_cdf]
    calc (gaussianReal 0 1) (Set.Iic v) ≤ (gaussianReal 0 1) (Set.Iic u ∪ Set.Ioc u v) :=
          measure_mono hsub
      _ ≤ (gaussianReal 0 1) (Set.Iic u) + (gaussianReal 0 1) (Set.Ioc u v) :=
          measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hI
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp key

theorem pdf_le_of_sq {x y : ℝ} (h : x ^ 2 / 4 ≤ y ^ 2) :
    gaussianPDFReal 0 1 y ≤ Real.exp (-(x ^ 2 / 8)) := by
  rw [gaussianPDFReal_def]
  have h1 : 1 ≤ √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
    nlinarith [Real.pi_gt_three]
  have h2 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ Real.exp (-(x ^ 2 / 8)) := by
    apply Real.exp_le_exp.mpr
    rw [NNReal.coe_one, sub_zero]
    linarith
  calc _ ≤ 1 * Real.exp (-(x ^ 2 / 8)) := mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one
    _ = _ := one_mul _

theorem abs_mul_exp_le (x : ℝ) : |x| * Real.exp (-(x ^ 2 / 8)) ≤ 2 := by
  have h := Real.add_one_le_exp (x ^ 2 / 8)
  have hx : |x| ≤ 2 * Real.exp (x ^ 2 / 8) := by
    have : |x| ≤ 2 * (x ^ 2 / 8 + 1) := by
      have := sq_abs x
      nlinarith [sq_nonneg (|x| - 2)]
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hx

/-- `|Φ(ax) - Φ(x)| ≤ 2|a - 1|` for `1/2 ≤ a ≤ 2`. -/
theorem stdPhi_scale {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 2) (x : ℝ) :
    |stdPhi (a * x) - stdPhi x| ≤ 2 * |a - 1| := by
  set M := Real.exp (-(x ^ 2 / 8))
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hkey : M * |a * x - x| ≤ 2 * |a - 1| := by
    rw [show a * x - x = (a - 1) * x by ring, abs_mul]
    have := abs_mul_exp_le x
    nlinarith [abs_nonneg (a - 1)]
  have hmono := monotone_cdf (gaussianReal 0 1)
  rcases le_total x (a * x) with hle | hle
  · have hb := stdPhi_le_of_pdf hle hM0 (fun y hy => by
      apply pdf_le_of_sq
      obtain ⟨hy1, hy2⟩ := hy
      rcases le_total 0 x with hx | hx
      · have h1 : x ≤ y := hy1.le
        have h2 : 0 ≤ y := hx.trans h1
        nlinarith [mul_le_mul h1 h1 hx h2]
      · have h1 : a * x ≤ 1 / 2 * x := mul_le_mul_of_nonpos_right ha1 hx
        have h2 : -(x / 2) ≤ -y := by linarith
        have h3 := mul_le_mul h2 h2 (by linarith) (by linarith)
        nlinarith)
    have h0 : stdPhi x ≤ stdPhi (a * x) := hmono hle
    rw [abs_of_nonneg (by linarith)]
    have : M * (a * x - x) ≤ 2 * |a - 1| := by
      rw [← abs_of_nonneg (show 0 ≤ a * x - x by linarith)]; exact hkey
    linarith
  · have hb := stdPhi_le_of_pdf hle hM0 (fun y hy => by
      apply pdf_le_of_sq
      obtain ⟨hy1, hy2⟩ := hy
      rcases le_total 0 x with hx | hx
      · have h1 : 1 / 2 * x ≤ a * x := mul_le_mul_of_nonneg_right ha1 hx
        have h2 : x / 2 ≤ y := by linarith
        have h3 := mul_le_mul h2 h2 (by linarith) (by linarith)
        nlinarith
      · have h2 : -x ≤ -y := by linarith
        have h3 := mul_le_mul h2 h2 (by linarith) (by linarith)
        nlinarith)
    have h0 : stdPhi (a * x) ≤ stdPhi x := hmono hle
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have : M * (x - a * x) ≤ 2 * |a - 1| := by
      rw [← abs_of_nonneg (show 0 ≤ x - a * x by linarith), abs_sub_comm]; exact hkey
    linarith

theorem log_succ_le_two_log {n : ℝ} (hn : 2 ≤ n) : Real.log (n + 1) ≤ 2 * Real.log n := by
  rw [← Real.log_rpow (by linarith), Real.rpow_two]
  exact Real.log_le_log (by linarith) (by nlinarith)

theorem log_div_le {a : ℝ} (ha : a ≤ 1 / 2) {n : ℝ} (hn : 1 ≤ n) : Real.log n / n ≤ 2 * n ^ (-a) := by
  have hn0 : 0 < n := by linarith
  have h := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 - a by linarith)
  rw [div_le_iff₀ hn0]
  have e : n ^ (-a) * n = n ^ (1 - a) := by
    rw [show 1 - a = -a + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
  have hp : 0 ≤ n ^ (1 - a) := Real.rpow_nonneg hn0.le _
  rw [mul_assoc, e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem inv_sqrt_le {a : ℝ} (ha : a ≤ 1 / 2) {n : ℝ} (hn : 1 ≤ n) : 1 / Real.sqrt n ≤ n ^ (-a) := by
  have hn0 : 0 < n := by linarith
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn0.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

set_option maxHeartbeats 1600000 in
/-- **Corollary 2 (second part).** The same rate for `(N - E N)/√(Var N)`, with a logarithm. -/
theorem clt_kolmogorov_std_log (a0 : ℝ) (ha0' : 0 < a0) (ha1' : a0 < 1 / 8) : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    2 ≤ Fintype.card G → ∀ x : ℝ,
      |(uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
          {σ | ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - EN G (Fintype.card G))
            / Real.sqrt (VarN G (Fintype.card G)) ≤ x}
        - cdf (gaussianReal 0 1) x|
      ≤ C * ((Fintype.card G : ℝ) ^ (-a0) * Real.log (Fintype.card G)) := by
  obtain ⟨C1, hC10, hC1⟩ := kolmogorov_core a0 ha0' ha1'
  obtain ⟨Cm, hCm⟩ := main_theorem
  obtain ⟨Cv, hCv⟩ := variance_thm
  set Cm' := |Cm|
  set Cv' := |Cv|
  set σ2 := sig2
  have hσ : 0 < σ2 := sig2_pos
  have hss : 0 < Real.sqrt σ2 := Real.sqrt_pos.mpr hσ
  have hCm0 : 0 ≤ Cm' := abs_nonneg _
  have hCv0 : 0 ≤ Cv' := abs_nonneg _
  have hσne : σ2 ≠ 0 := hσ.ne'
  have hssne : Real.sqrt σ2 ≠ 0 := hss.ne'
  set Cb := 3 * Cm' / Real.sqrt σ2 + 16 * Cv' / σ2 with hCb
  have hA0 : 0 ≤ 3 * Cm' / Real.sqrt σ2 := div_nonneg (mul_nonneg (by norm_num) hCm0) hss.le
  have hB0 : 0 ≤ 16 * Cv' / σ2 := div_nonneg (mul_nonneg (by norm_num) hCv0) hσ.le
  have hCb0 : 0 ≤ Cb := add_nonneg hA0 hB0
  refine ⟨max (C1 + 2 * Cb) 4, fun G _ _ _ hn2 x => ?_⟩
  set n := Fintype.card G
  set U := uniformOn (Set.univ : Set (Fin n ≃ G))
  set E := EN G n
  set V := VarN G n
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
  have hsnne : Real.sqrt n ≠ 0 := hsn.ne'
  have hNne : (n : ℝ) ≠ 0 := hN.ne'
  set L := Real.log n
  set P := (n : ℝ) ^ (-a0) * L with hP
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg hN.le _) hL0
  have hprob0 : 0 ≤ U.real {σ | ((Ndist (σ : Fin n → G) : ℝ) - E) / Real.sqrt V ≤ x} :=
    measureReal_nonneg
  have hprob1 : U.real {σ | ((Ndist (σ : Fin n → G) : ℝ) - E) / Real.sqrt V ≤ x} ≤ 1 := by
    refine (measureReal_mono (Set.subset_univ _)).trans ?_
    simp [measureReal_def]
  have htriv : |U.real {σ | ((Ndist (σ : Fin n → G) : ℝ) - E) / Real.sqrt V ≤ x}
      - cdf (gaussianReal 0 1) x| ≤ 1 := by
    have := cdf_nonneg (gaussianReal 0 1) x; have := cdf_le_one (gaussianReal 0 1) x
    rw [abs_le]; constructor <;> linarith
  -- small `n`
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h2 : n = 2 := by omega
    have := trivial_bound_two (a := a0) (by linarith) hprob0 hprob1 (cdf_nonneg (gaussianReal 0 1) x) (cdf_le_one _ _)
    have hfac : 0 ≤ (2 : ℝ) ^ (-a0) * Real.log 2 :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.log_nonneg (by norm_num))
    have hn2' : (n : ℝ) = 2 := by exact_mod_cast h2
    have hP2 : P = (2 : ℝ) ^ (-a0) * Real.log 2 := by
      show (n : ℝ) ^ (-a0) * Real.log n = _
      rw [hn2']
    rw [hP2]
    calc _ ≤ 4 * ((2 : ℝ) ^ (-a0) * Real.log 2) := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
  have hN3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le hN]
    have := Real.exp_one_lt_d9
    linarith
  -- the mean and variance inputs
  have hmean : |E - cN n| ≤ Cm' * (3 * L) := by
    have h := hCm G
    have hl := log_succ_le_two_log hN2
    have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : Cm * Real.log ((n : ℝ) + 1) + Cm ≤ Cm' * (Real.log ((n : ℝ) + 1) + 1) := by
      have := le_abs_self Cm; nlinarith
    have : Cm' * (Real.log ((n : ℝ) + 1) + 1) ≤ Cm' * (3 * L) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
    have e : E - cN n = EN G (Fintype.card G)
        - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ Fintype.card G) := rfl
    rw [e]; linarith
  have hvar : |V - σ2 * n| ≤ Cv' * (4 * L ^ 2) := by
    have h := (hCv G hn2).2
    have hl := log_succ_le_two_log hN2
    have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hsq : Real.log ((n : ℝ) + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have : Cv * Real.log ((n : ℝ) + 1) ^ 2 ≤ Cv' * (4 * L ^ 2) := by
      have := le_abs_self Cv
      calc Cv * Real.log ((n : ℝ) + 1) ^ 2 ≤ Cv' * Real.log ((n : ℝ) + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_right (le_abs_self Cv) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    have e : V - σ2 * n = VarN G (Fintype.card G)
        - (Real.exp (-1) - 2 * Real.exp (-2)) * Fintype.card G := rfl
    rw [e]; linarith
  have hLn : L / n ≤ 2 * (n : ℝ) ^ (-a0) := log_div_le (by linarith) hN1
  have hisq : 1 / Real.sqrt n ≤ (n : ℝ) ^ (-a0) := inv_sqrt_le (by linarith) hN1
  -- the relative variance error
  set δ := |V / (σ2 * n) - 1| with hδ
  have hδle : δ ≤ (8 * Cv' / σ2) * P := by
    have e : V / (σ2 * n) - 1 = (V - σ2 * n) / (σ2 * n) := by field_simp
    rw [hδ, e, abs_div, abs_of_pos (mul_pos hσ hN), div_le_iff₀ (mul_pos hσ hN)]
    have : Cv' * (4 * L ^ 2) ≤ (8 * Cv' / σ2) * P * (σ2 * n) := by
      have hh : L * L ≤ L * (2 * (n : ℝ) ^ (-a0) * n) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        rw [div_le_iff₀ hN] at hLn; exact hLn
      have e2 : (8 * Cv' / σ2) * P * (σ2 * n) = 4 * Cv' * (L * (2 * (n : ℝ) ^ (-a0) * n)) := by
        rw [hP]; field_simp; try ring
      rw [e2]
      nlinarith
    linarith
  -- large relative error: trivial bound
  by_cases hbig : 1 / 2 < δ
  · calc _ ≤ 1 := htriv
      _ ≤ 2 * δ := by linarith
      _ ≤ 2 * ((8 * Cv' / σ2) * P) := by linarith
      _ ≤ (C1 + 2 * Cb) * P := by
          have : 8 * Cv' / σ2 ≤ Cb := by
            rw [hCb]
            have : 8 * Cv' / σ2 ≤ 16 * Cv' / σ2 := by
              apply div_le_div_of_nonneg_right _ hσ.le; linarith
            linarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
  push_neg at hbig
  -- scale and shift
  have hq : V / (σ2 * n) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    rw [hδ, abs_le] at hbig
    constructor <;> linarith [hbig.1, hbig.2]
  have hVpos : 0 < V := by
    have h1 : 0 < V / (σ2 * n) := by linarith [hq.1]
    have := mul_pos h1 (mul_pos hσ hN)
    rwa [div_mul_cancel₀ _ (mul_pos hσ hN).ne'] at this
  set a := Real.sqrt (V / (σ2 * n)) with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith [hq.1])
  have haa : a * a = V / (σ2 * n) := Real.mul_self_sqrt (by linarith [hq.1])
  have ha1 : 1 / 2 ≤ a := by nlinarith [hq.1]
  have ha2 : a ≤ 2 := by nlinarith [hq.2]
  have had : |a - 1| ≤ δ := by
    rw [hδ, ← haa, show a * a - 1 = (a - 1) * (a + 1) by ring, abs_mul,
      abs_of_pos (show 0 < a + 1 by linarith)]
    have := abs_nonneg (a - 1)
    nlinarith
  set b := (E - cN n) / (Real.sqrt σ2 * Real.sqrt n) with hb
  have hbb : |b| ≤ (3 * Cm' / Real.sqrt σ2) * P := by
    rw [hb, abs_div, abs_of_pos (mul_pos hss hsn), div_le_iff₀ (mul_pos hss hsn)]
    have e : (3 * Cm' / Real.sqrt σ2) * P * (Real.sqrt σ2 * Real.sqrt n)
        = 3 * Cm' * L * ((n : ℝ) ^ (-a0) * Real.sqrt n) := by
      rw [hP]; field_simp; try ring
    rw [e]
    have h1 : 1 ≤ (n : ℝ) ^ (-a0) * Real.sqrt n := by
      rw [div_le_iff₀ hsn] at hisq
      exact hisq
    have hCm0 : 0 ≤ Cm' := abs_nonneg _
    calc |E - cN n| ≤ Cm' * (3 * L) := hmean
      _ = 3 * Cm' * L * 1 := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left h1
          exact mul_nonneg (mul_nonneg (by norm_num) hCm0) hL0
  -- the event
  have hz : ∀ σ : Fin n ≃ G, (((Ndist (σ : Fin n → G) : ℝ) - E) / Real.sqrt V ≤ x
      ↔ Xn G σ ≤ Real.sqrt σ2 * (a * x + b)) := by
    intro σ
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hVpos
    have haV : Real.sqrt σ2 * a * Real.sqrt n = Real.sqrt V := by
      rw [ha, ← Real.sqrt_mul hσ.le,
        ← Real.sqrt_mul (mul_nonneg hσ.le (div_nonneg hVpos.le (mul_pos hσ hN).le))]
      congr 1; field_simp
    have hbV : Real.sqrt σ2 * b * Real.sqrt n = E - cN n := by
      rw [hb]; field_simp
    unfold Xn
    rw [div_le_iff₀ hsV, div_le_iff₀ hsn]
    constructor
    · intro h
      have : Real.sqrt σ2 * (a * x + b) * Real.sqrt n = x * Real.sqrt V + (E - cN n) := by
        rw [← haV, ← hbV]; ring
      rw [this]; linarith
    · intro h
      have : Real.sqrt σ2 * (a * x + b) * Real.sqrt n = x * Real.sqrt V + (E - cN n) := by
        rw [← haV, ← hbV]; ring
      rw [this] at h; linarith
  have hset : {σ : Fin n ≃ G | ((Ndist (σ : Fin n → G) : ℝ) - E) / Real.sqrt V ≤ x}
      = {σ | Xn G σ ≤ Real.sqrt σ2 * (a * x + b)} := by
    ext σ; exact hz σ
  rw [hset, ← cdf_lawX]
  set y := Real.sqrt σ2 * (a * x + b)
  have hcore : |cdf (lawX G) y - cdf (gaussianReal 0 sig2nn) y| ≤ C1 * P := hC1 G h3 y
  have hG : cdf (gaussianReal 0 sig2nn) y = stdPhi (a * x + b) := by
    rw [cdf_eq_real]; exact gauss_sig_Iic _
  rw [hG] at hcore
  have hshift : |stdPhi (a * x + b) - stdPhi (a * x)| ≤ |b| := by
    rcases le_total 0 b with hb0 | hb0
    · have h1 := stdPhi_lip (show a * x ≤ a * x + b by linarith)
      have h2 : stdPhi (a * x) ≤ stdPhi (a * x + b) := monotone_cdf _ (by linarith)
      rw [abs_le]; constructor <;> linarith [abs_nonneg b, le_abs_self b, neg_abs_le b]
    · have h1 := stdPhi_lip (show a * x + b ≤ a * x by linarith)
      have h2 : stdPhi (a * x + b) ≤ stdPhi (a * x) := monotone_cdf _ (by linarith)
      rw [abs_le]; constructor <;> linarith [abs_nonneg b, le_abs_self b, neg_abs_le b]
  have hscale := stdPhi_scale ha1 ha2 x
  have e1 : cdf (gaussianReal 0 1) x = stdPhi x := rfl
  rw [e1]
  calc |cdf (lawX G) y - stdPhi x|
      ≤ |cdf (lawX G) y - stdPhi (a * x + b)| + |stdPhi (a * x + b) - stdPhi (a * x)|
        + |stdPhi (a * x) - stdPhi x| := by
        have := abs_sub_le (cdf (lawX G) y) (stdPhi (a * x + b)) (stdPhi x)
        have := abs_sub_le (stdPhi (a * x + b)) (stdPhi (a * x)) (stdPhi x)
        linarith
    _ ≤ C1 * P + (3 * Cm' / Real.sqrt σ2) * P + 2 * ((8 * Cv' / σ2) * P) := by
        have : 2 * |a - 1| ≤ 2 * ((8 * Cv' / σ2) * P) := by linarith
        linarith
    _ ≤ (C1 + 2 * Cb) * P := by
        have h1 : 0 ≤ 3 * Cm' / Real.sqrt σ2 * P := mul_nonneg hA0 hP0
        have h2 : 0 ≤ 16 * Cv' / σ2 * P := mul_nonneg hB0 hP0
        have e : (C1 + 2 * Cb) * P = C1 * P + 2 * (3 * Cm' / Real.sqrt σ2 * P)
            + 2 * (16 * Cv' / σ2 * P) := by rw [hCb]; ring
        have e2 : 2 * ((8 * Cv' / σ2) * P) = 16 * Cv' / σ2 * P := by ring
        rw [e]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0

/-- A logarithm is absorbed by a smaller exponent. -/
theorem absorb_log {a : ℝ} (ha1 : a < 1 / 8) {n : ℝ} (hn : 1 ≤ n) :
    n ^ (-((a + 1 / 8) / 2)) * Real.log n ≤ 2 / (1 / 8 - a) * n ^ (-a) := by
  have hn0 : 0 < n := by linarith
  have hd : 0 < (1 / 8 - a) / 2 := by linarith
  have h := Real.log_le_rpow_div hn0.le hd
  have hp : 0 ≤ n ^ (-((a + 1 / 8) / 2)) := Real.rpow_nonneg hn0.le _
  calc n ^ (-((a + 1 / 8) / 2)) * Real.log n
      ≤ n ^ (-((a + 1 / 8) / 2)) * (n ^ ((1 / 8 - a) / 2) / ((1 / 8 - a) / 2)) :=
        mul_le_mul_of_nonneg_left h hp
    _ = (n ^ (-((a + 1 / 8) / 2)) * n ^ ((1 / 8 - a) / 2)) / ((1 / 8 - a) / 2) := by ring
    _ = n ^ (-a) / ((1 / 8 - a) / 2) := by
        rw [← Real.rpow_add hn0]; congr 2; ring
    _ = 2 / (1 / 8 - a) * n ^ (-a) := by field_simp

/-- **Corollary 2 (first part).** For every `0 < a < 1/8`, the Kolmogorov distance between
`(N - c(n))/(σ√n)` and the standard normal law is `O(n^{-a})`, uniformly over groups. -/
theorem clt_kolmogorov (a : ℝ) (ha : 0 < a) (ha1 : a < 1 / 8) : ∃ C : ℝ, ∀ (G : Type)
    [AddCommGroup G] [Fintype G] [DecidableEq G], 2 ≤ Fintype.card G → ∀ x : ℝ,
      |(uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
          {σ | ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - cN (Fintype.card G))
            / (Real.sqrt sig2 * Real.sqrt (Fintype.card G)) ≤ x}
        - cdf (gaussianReal 0 1) x|
      ≤ C * (Fintype.card G : ℝ) ^ (-a) := by
  obtain ⟨C, hC⟩ := clt_kolmogorov_log ((a + 1 / 8) / 2) (by linarith) (by linarith)
  refine ⟨max C 0 * (2 / (1 / 8 - a)), fun G _ _ _ hn2 x => (hC G hn2 x).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast (show 1 ≤ Fintype.card G by omega)
  have h0 : 0 ≤ (Fintype.card G : ℝ) ^ (-((a + 1 / 8) / 2)) * Real.log (Fintype.card G) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hn1)
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) (absorb_log ha1 hn1) h0 (le_max_right _ _)

/-- **Corollary 2 (second part).** The same rate for `(N - E N)/√(Var N)`. -/
theorem clt_kolmogorov_std (a : ℝ) (ha : 0 < a) (ha1 : a < 1 / 8) : ∃ C : ℝ, ∀ (G : Type)
    [AddCommGroup G] [Fintype G] [DecidableEq G], 2 ≤ Fintype.card G → ∀ x : ℝ,
      |(uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).real
          {σ | ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - EN G (Fintype.card G))
            / Real.sqrt (VarN G (Fintype.card G)) ≤ x}
        - cdf (gaussianReal 0 1) x|
      ≤ C * (Fintype.card G : ℝ) ^ (-a) := by
  obtain ⟨C, hC⟩ := clt_kolmogorov_std_log ((a + 1 / 8) / 2) (by linarith) (by linarith)
  refine ⟨max C 0 * (2 / (1 / 8 - a)), fun G _ _ _ hn2 x => (hC G hn2 x).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast (show 1 ≤ Fintype.card G by omega)
  have h0 : 0 ≤ (Fintype.card G : ℝ) ^ (-((a + 1 / 8) / 2)) * Real.log (Fintype.card G) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hn1)
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) (absorb_log ha1 hn1) h0 (le_max_right _ _)

end CLT
end LevConjecture
