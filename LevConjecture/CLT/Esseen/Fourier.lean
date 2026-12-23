import Mathlib

/-!
# Esseen-type smoothing, part 1: Fourier representation of Gaussian-smoothed distribution functions

For a probability measure `μ` on `ℝ` and a variance `v > 0`, the distribution function of
`μ ∗ N(0, v)` has the Fourier representation
`(μ ∗ N(0,v))(a, b] = (2π)⁻¹ ∫ exp(-v t²/2) φ_μ(t) I_{a,b}(t) dt`, with
`I_{a,b}(t) = ∫_a^b e^{-ity} dy`, `|I_{a,b}(t)| ≤ 2/|t|`. Consequently the smoothed distribution
functions of `μ` and of `N(0, s)` differ by at most `π⁻¹ ∫ exp(-v t²/2) |φ_μ(t) - e^{-st²/2}| / |t| dt`.

This file depends only on Mathlib.
-/

open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped NNReal Real

namespace Esseen

variable {v : ℝ≥0}

/-- The Gaussian factor `exp(-(v/2) t²)`. -/
noncomputable def gk (v : ℝ≥0) (t : ℝ) : ℝ := Real.exp (-((v : ℝ) / 2) * t ^ 2)

theorem gk_pos (t : ℝ) : 0 < gk v t := Real.exp_pos _

theorem gk_le_one (t : ℝ) : gk v t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ (v : ℝ) / 2 * t ^ 2 := by positivity
  linarith

theorem continuous_gk : Continuous (gk v) := by unfold gk; fun_prop

theorem vpos (hv : v ≠ 0) : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)

theorem integrable_gk (hv : v ≠ 0) : Integrable (gk v) := by
  have := integrable_exp_neg_mul_sq (b := (v : ℝ) / 2) (by linarith [vpos hv])
  unfold gk
  convert this using 2

/-- `I_{a,b}(t) = ∫_a^b e^{-ity} dy`. -/
noncomputable def Iab (a b t : ℝ) : ℂ := ∫ y in a..b, cexp (((-(t * y)) : ℝ) * I)

theorem continuous_Iab (a b : ℝ) : Continuous (Iab a b) := by
  unfold Iab
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t y : ℝ => cexp (((-(t * y)) : ℝ) * I)) (by fun_prop) continuous_const

theorem norm_Iab_le (a b t : ℝ) : ‖Iab a b t‖ ≤ |b - a| := by
  unfold Iab
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun y : ℝ => cexp (((-(t * y)) : ℝ) * I)) (fun y _ => by
      rw [Complex.norm_exp_ofReal_mul_I])
  simpa using this

theorem norm_Iab_le' (a b : ℝ) {t : ℝ} (ht : t ≠ 0) : ‖Iab a b t‖ ≤ 2 / |t| := by
  have hc : (-(t : ℂ) * I) ≠ 0 := by
    simp [ht]
  have e : Iab a b t = (cexp (-(t : ℂ) * I * b) - cexp (-(t : ℂ) * I * a)) / (-(t : ℂ) * I) := by
    unfold Iab
    rw [← integral_exp_mul_complex hc]
    congr 1; ext y; congr 1; push_cast; ring
  rw [e, norm_div]
  have h1 : ‖-(t : ℂ) * I‖ = |t| := by simp
  have h2 : ‖cexp (-(t : ℂ) * I * b) - cexp (-(t : ℂ) * I * a)‖ ≤ 2 := by
    have e1 : ‖cexp (-(t : ℂ) * I * b)‖ = 1 := by
      rw [show -(t : ℂ) * I * b = ((-(t * b) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have e2 : ‖cexp (-(t : ℂ) * I * a)‖ = 1 := by
      rw [show -(t : ℂ) * I * a = ((-(t * a) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc _ ≤ ‖cexp (-(t : ℂ) * I * b)‖ + ‖cexp (-(t : ℂ) * I * a)‖ := norm_sub_le _ _
      _ = 2 := by rw [e1, e2]; norm_num
  rw [h1]
  exact div_le_div_of_nonneg_right h2 (abs_nonneg t)

/-- Fourier inversion for the Gaussian density. -/
theorem gauss_fourier (hv : v ≠ 0) (y : ℝ) :
    ∫ t, (gk v t : ℂ) * cexp (((-(t * y)) : ℝ) * I)
      = ((2 * π * gaussianPDFReal 0 v y : ℝ) : ℂ) := by
  have hvp := vpos hv
  have hw : v⁻¹ ≠ 0 := inv_ne_zero hv
  have h := charFun_gaussianReal (μ := 0) (v := v⁻¹) (-y)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hw] at h
  set K := √(2 * π / v) with hK
  have hKpos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hgk : ∀ t, gk v t = K * gaussianPDFReal 0 v⁻¹ t := by
    intro t
    rw [gaussianPDFReal_def, gk]
    simp only [NNReal.coe_inv, sub_zero]
    have e : 2 * π * (v : ℝ)⁻¹ = 2 * π / v := by ring
    rw [e, ← mul_assoc, ← hK, mul_inv_cancel₀ hKpos.ne', one_mul]
    congr 1
    field_simp
  have e1 : ∀ t, (gk v t : ℂ) * cexp (((-(t * y)) : ℝ) * I)
      = (K : ℂ) * (gaussianPDFReal 0 v⁻¹ t • cexp (((-y : ℝ) : ℂ) * t * I)) := by
    intro t
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← hgk]
    congr 2
    push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, h]
  have hE : cexp (((-y : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * I - ((v⁻¹ : ℝ≥0) : ℝ) * ((-y : ℝ) : ℂ) ^ 2 / 2)
      = ((Real.exp (-(y - 0) ^ 2 / (2 * v)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  have hK2 : K * √(2 * π * v) = 2 * π := by
    rw [hK, ← Real.sqrt_mul (by positivity),
      show 2 * π / v * (2 * π * v) = (2 * π) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have hs : 0 < √(2 * π * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_inv] at hE ⊢
  rw [hE, ← Complex.ofReal_mul]
  congr 1
  calc K * Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ)))
      = (K * √(2 * π * (v : ℝ))) * ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * (v : ℝ)))) := by
        rw [← mul_assoc, mul_assoc K, mul_inv_cancel₀ hs.ne', mul_one]
    _ = _ := by rw [hK2]

theorem norm_gk_mul_exp (t r : ℝ) : ‖(gk v t : ℂ) * cexp ((r : ℂ) * I)‖ = gk v t := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gk_pos t)]

/-- The Gaussian mass of a translated interval, in Fourier form. -/
theorem point_fourier (hv : v ≠ 0) (z a b : ℝ) (hab : a ≤ b) :
    (((gaussianReal 0 v).real (Ioc (a - z) (b - z)) : ℝ) : ℂ)
      = ((2 * π)⁻¹ : ℂ) * ∫ t, (gk v t : ℂ) * cexp (((t * z : ℝ) : ℂ) * I) * Iab a b t := by
  have s1 : (gaussianReal 0 v).real (Ioc (a - z) (b - z))
      = ∫ y in a..b, gaussianPDFReal 0 v (y - z) := by
    rw [intervalIntegral.integral_comp_sub_right (fun y => gaussianPDFReal 0 v y) z,
      intervalIntegral.integral_of_le (by linarith), measureReal_def,
      gaussianReal_apply_eq_integral _ hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        (fun _ _ => gaussianPDFReal_nonneg _ _ _))]
  have s2 : ∀ y, ((gaussianPDFReal 0 v (y - z) : ℝ) : ℂ)
      = ((2 * π)⁻¹ : ℂ) * ∫ t, (gk v t : ℂ) * cexp (((-(t * (y - z))) : ℝ) * I) := by
    intro y
    rw [gauss_fourier hv]
    push_cast
    field_simp
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Set.uIoc_of_le hab, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hint : Integrable (Function.uncurry
      (fun (y t : ℝ) => (gk v t : ℂ) * cexp (((-(t * (y - z))) : ℝ) * I)))
      ((volume.restrict (Set.uIoc a b)).prod volume) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (integrable_gk hv)) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have := continuous_gk (v := v)
      unfold Function.uncurry
      fun_prop
    · exact Eventually.of_forall (fun p => by
        simp only [Function.uncurry, one_mul]
        rw [norm_gk_mul_exp])
  rw [s1, ← intervalIntegral.integral_ofReal]
  simp_rw [s2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hint]
  congr 1
  congr 1
  ext t
  unfold Iab
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext y
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem integrable_fourier_integrand (hv : v ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) : Integrable (fun t => (gk v t : ℂ) * charFun μ t * Iab a b t) := by
  refine Integrable.mono' ((integrable_gk hv).mul_const |b - a|) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have := continuous_gk (v := v)
    have := continuous_Iab a b
    have : Continuous (charFun μ) := continuous_charFun
    fun_prop
  · exact Eventually.of_forall (fun t => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gk_pos t)]
      have h1 := norm_charFun_le_one (μ := μ) t
      have h2 := norm_Iab_le a b t
      have h3 := (gk_pos (v := v) t).le
      calc gk v t * ‖charFun μ t‖ * ‖Iab a b t‖ ≤ gk v t * 1 * |b - a| := by gcongr
        _ = _ := by ring)

set_option maxHeartbeats 1000000 in
/-- **Fourier representation** of the smoothed measure of an interval. -/
theorem conv_fourier (hv : v ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ)
    (hab : a ≤ b) :
    (((μ ∗ gaussianReal 0 v).real (Ioc a b) : ℝ) : ℂ)
      = ((2 * π)⁻¹ : ℂ) * ∫ t, (gk v t : ℂ) * charFun μ t * Iab a b t := by
  have h1 : (μ ∗ gaussianReal 0 v).real (Ioc a b)
      = ∫ x, (gaussianReal 0 v).real (Ioc (a - x) (b - x)) ∂μ := by
    have hi : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) (μ ∗ gaussianReal 0 v) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
    have := integral_conv hi
    rw [integral_indicator_one measurableSet_Ioc] at this
    rw [this]
    congr 1; ext x
    have e : (fun y => (Ioc a b).indicator (1 : ℝ → ℝ) (x + y))
        = (Ioc (a - x) (b - x)).indicator (1 : ℝ → ℝ) := by
      ext y
      have hiff : x + y ∈ Ioc a b ↔ y ∈ Ioc (a - x) (b - x) := by
        simp only [Set.mem_Ioc]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      by_cases hy : y ∈ Ioc (a - x) (b - x)
      · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]; rfl
      · rw [Set.indicator_of_notMem (fun h => hy (hiff.mp h)), Set.indicator_of_notMem hy]
    rw [e, integral_indicator_one measurableSet_Ioc]
  have hint : Integrable (Function.uncurry
      (fun (x t : ℝ) => (gk v t : ℂ) * cexp (((t * x : ℝ) : ℂ) * I) * Iab a b t))
      (μ.prod volume) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod
      ((integrable_gk hv).mul_const |b - a|)) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have := continuous_gk (v := v)
      have := continuous_Iab a b
      unfold Function.uncurry
      fun_prop
    · exact Eventually.of_forall (fun p => by
        simp only [Function.uncurry, one_mul]
        rw [norm_mul, norm_gk_mul_exp]
        exact mul_le_mul_of_nonneg_left (norm_Iab_le a b p.2) (gk_pos _).le)
  rw [h1, ← integral_complex_ofReal]
  simp_rw [point_fourier hv _ a b hab]
  rw [integral_const_mul, integral_integral_swap hint]
  congr 1
  congr 1
  ext t
  rw [integral_mul_const, integral_const_mul, charFun_apply_real]
  congr 2
  congr 1
  ext x
  congr 1
  push_cast; ring

theorem measureReal_Ioc_eq_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    μ.real (Ioc a b) = cdf μ b - cdf μ a := by
  have h : μ (Ioc a b) = ENNReal.ofReal (cdf μ b - cdf μ a) := by
    rw [← StieltjesFunction.measure_Ioc, measure_cdf]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ hab))]

/-- **Smoothed comparison.** The `N(0,v)`-smoothed distribution functions of `μ` and of `N(0,s)`
differ by at most `π⁻¹ ∫ e^{-vt²/2} |φ_μ(t) - φ_{N(0,s)}(t)| / |t| dt`. -/
theorem smoothed_diff_le (hv : v ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ≥0)
    (hint : Integrable (fun t => gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|))
    (x : ℝ) :
    |cdf (μ ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x|
      ≤ π⁻¹ * ∫ t, gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t| := by
  set β := π⁻¹ * ∫ t, gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|
  have hbound : ∀ a ≤ x, |(cdf (μ ∗ gaussianReal 0 v) x - cdf (μ ∗ gaussianReal 0 v) a) - (cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) a)| ≤ β := by
    intro a hax
    have c1 := conv_fourier hv μ a x hax
    have c2 := conv_fourier hv (gaussianReal 0 s) a x hax
    rw [measureReal_Ioc_eq_cdf _ hax] at c1 c2
    have hd : ((((cdf (μ ∗ gaussianReal 0 v) x - cdf (μ ∗ gaussianReal 0 v) a) - (cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) a)) : ℝ) : ℂ)
        = ((2 * π)⁻¹ : ℂ) * ∫ t, (gk v t : ℂ) * (charFun μ t - charFun (gaussianReal 0 s) t)
            * Iab a x t := by
      rw [show (((cdf (μ ∗ gaussianReal 0 v) x - cdf (μ ∗ gaussianReal 0 v) a) - (cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) a) : ℝ) : ℂ)
          = (((cdf (μ ∗ gaussianReal 0 v) x - cdf (μ ∗ gaussianReal 0 v) a) : ℝ) : ℂ)
            - (((cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) a) : ℝ) : ℂ) by push_cast; ring,
        c1, c2, ← mul_sub, ← integral_sub (integrable_fourier_integrand hv μ a x)
        (integrable_fourier_integrand hv _ a x)]
      congr 2; ext t; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd, norm_mul]
    have hπ : ‖((2 * π)⁻¹ : ℂ)‖ = (2 * π)⁻¹ := by
      rw [show ((2 * π)⁻¹ : ℂ) = (((2 * π)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hπ]
    have hle : ‖∫ t, (gk v t : ℂ) * (charFun μ t - charFun (gaussianReal 0 s) t) * Iab a x t‖
        ≤ ∫ t, 2 * (gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|) := by
      apply norm_integral_le_of_norm_le (hint.const_mul 2)
      have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gk_pos t)]
      have h2 := norm_Iab_le' a x ht
      have h0 : 0 ≤ gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ :=
        mul_nonneg (gk_pos t).le (norm_nonneg _)
      calc gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ * ‖Iab a x t‖
          ≤ gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ * (2 / |t|) := by gcongr
        _ = _ := by ring
    rw [integral_const_mul] at hle
    calc (2 * π)⁻¹ * ‖∫ t, (gk v t : ℂ) * (charFun μ t - charFun (gaussianReal 0 s) t)
            * Iab a x t‖
        ≤ (2 * π)⁻¹ * (2 * ∫ t, gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = β := by simp only [β]; field_simp
  have hlim : Tendsto (fun a => |(cdf (μ ∗ gaussianReal 0 v) x - cdf (μ ∗ gaussianReal 0 v) a) - (cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) a)|) atBot (𝓝 |cdf (μ ∗ gaussianReal 0 v) x - cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x|) := by
    have h1 := (tendsto_cdf_atBot (μ := μ ∗ gaussianReal 0 v))
    have h2 := (tendsto_cdf_atBot (μ := gaussianReal 0 s ∗ gaussianReal 0 v))
    have := ((tendsto_const_nhds (x := cdf (μ ∗ gaussianReal 0 v) x)).sub h1).sub ((tendsto_const_nhds (x := cdf (gaussianReal 0 s ∗ gaussianReal 0 v) x)).sub h2)
    simp only [sub_zero] at this
    exact this.abs
  exact le_of_tendsto hlim (Filter.eventually_atBot.mpr ⟨x, fun a ha => hbound a ha⟩)

end Esseen
