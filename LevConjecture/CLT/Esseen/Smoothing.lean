import LevConjecture.CLT.Esseen.Fourier

/-!
# Esseen-type smoothing, part 2: the smoothing inequality against a Gaussian

For a probability measure `μ` on `ℝ`, a Gaussian `N(0, s)` and a smoothing variance `v > 0`,
`|F_μ(x) - F_{N(0,s)}(x)| ≤ (2/π) ∫ e^{-vt²/2} |φ_μ(t) - e^{-st²/2}| / |t| dt + 6 √v / √s`
for every `x` (`smoothing_ineq`).

The proof is Esseen's: the `N(0,v)`-smoothed distribution functions are compared in Fourier form
(`Esseen.smoothed_diff_le`), and a short argument at a near-maximal point of `|F_μ - F_{N(0,s)}|`
removes the smoothing, using that `F_{N(0,s)}` is `1/√s`-Lipschitz and that `N(0,v)` gives mass at
most `1/4` to `{|u| ≥ 2√v}` (Chebyshev).

This file depends only on Mathlib.
-/

open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped NNReal Real

namespace Esseen

variable {v s : ℝ≥0}

theorem gaussianPDFReal_le (hs : s ≠ 0) (z : ℝ) : gaussianPDFReal 0 s z ≤ (√(s : ℝ))⁻¹ := by
  have hsp := vpos hs
  rw [gaussianPDFReal_def]
  have h1 : √(s : ℝ) ≤ √(2 * π * s) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have h2 : (√(2 * π * s))⁻¹ ≤ (√(s : ℝ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hsp) h1
  have h3 : Real.exp (-(z - 0) ^ 2 / (2 * (s : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc _ ≤ (√(s : ℝ))⁻¹ * 1 :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
    _ = _ := mul_one _

/-- The distribution function of `N(0,s)` is `1/√s`-Lipschitz. -/
theorem cdf_gauss_lip (hs : s ≠ 0) {x y : ℝ} (hxy : x ≤ y) :
    cdf (gaussianReal 0 s) y ≤ cdf (gaussianReal 0 s) x + (√(s : ℝ))⁻¹ * (y - x) := by
  set m := (√(s : ℝ))⁻¹ with hm
  have hm0 : 0 ≤ m := by positivity
  have hI : (gaussianReal 0 s) (Set.Ioc x y) ≤ ENNReal.ofReal (m * (y - x)) := by
    rw [gaussianReal_apply 0 hs]
    calc ∫⁻ z in Set.Ioc x y, gaussianPDF 0 s z ≤ ∫⁻ _ in Set.Ioc x y, ENNReal.ofReal m := by
          apply lintegral_mono; intro z
          show ENNReal.ofReal (gaussianPDFReal 0 s z) ≤ ENNReal.ofReal m
          exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le hs z)
      _ = ENNReal.ofReal (m * (y - x)) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioc, ← ENNReal.ofReal_mul hm0]
  have hsub : Set.Iic y ⊆ Set.Iic x ∪ Set.Ioc x y := by
    intro z hz
    by_cases h : z ≤ x
    · exact Or.inl h
    · exact Or.inr ⟨lt_of_not_ge h, hz⟩
  have hx0 : 0 ≤ cdf (gaussianReal 0 s) x := cdf_nonneg _ x
  have hmy : 0 ≤ m * (y - x) := mul_nonneg hm0 (by linarith)
  have key : ENNReal.ofReal (cdf (gaussianReal 0 s) y)
      ≤ ENNReal.ofReal (cdf (gaussianReal 0 s) x + m * (y - x)) := by
    rw [ENNReal.ofReal_add hx0 hmy, ofReal_cdf, ofReal_cdf]
    calc (gaussianReal 0 s) (Set.Iic y) ≤ (gaussianReal 0 s) (Set.Iic x ∪ Set.Ioc x y) :=
          measure_mono hsub
      _ ≤ (gaussianReal 0 s) (Set.Iic x) + (gaussianReal 0 s) (Set.Ioc x y) :=
          measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hI
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp key

/-- Chebyshev for `N(0,v)`: the mass of `{|u| > 2√v}` is at most `1/4`. -/
theorem gauss_tail (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Icc (-(2 * √(v : ℝ))) (2 * √(v : ℝ)))ᶜ ≤ 1 / 4 := by
  have hvp := vpos hv
  have hc : 0 < 2 * √(v : ℝ) := by positivity
  have h := meas_ge_le_variance_div_sq (μ := gaussianReal 0 v) (X := id)
    (memLp_id_gaussianReal 2) hc
  rw [variance_id_gaussianReal] at h
  have hmean : (gaussianReal 0 v)[id] = 0 := by
    simpa using integral_id_gaussianReal (μ := 0) (v := v)
  have hsub : (Set.Icc (-(2 * √(v : ℝ))) (2 * √(v : ℝ)))ᶜ
      ⊆ {ω | 2 * √(v : ℝ) ≤ |id ω - (gaussianReal 0 v)[id]|} := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
    have hmean0 : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
    simp only [Set.mem_setOf_eq, id, hmean0, sub_zero]
    rcases hu with hu | hu
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h2 : (gaussianReal 0 v) (Set.Icc (-(2 * √(v : ℝ))) (2 * √(v : ℝ)))ᶜ
      ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_mono hsub).trans (h.trans (le_of_eq ?_))
    congr 1
    rw [mul_pow, Real.sq_sqrt hvp.le]
    field_simp
    norm_num
  rw [measureReal_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal (by norm_num)] at this

/-- The smoothed distribution function is an average of translates. -/
theorem cdf_conv_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (μ ∗ gaussianReal 0 v) x = ∫ u, cdf μ (x - u) ∂(gaussianReal 0 v) := by
  rw [cdf_eq_real, Measure.conv_comm, ← integral_indicator_one measurableSet_Iic,
    integral_conv (f := (Set.Iic x).indicator (1 : ℝ → ℝ))
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)]
  congr 1; ext u
  have e : (fun z => (Set.Iic x).indicator (1 : ℝ → ℝ) (u + z))
      = (Set.Iic (x - u)).indicator (1 : ℝ → ℝ) := by
    ext z
    have hiff : u + z ∈ Set.Iic x ↔ z ∈ Set.Iic (x - u) := by
      simp only [Set.mem_Iic]; constructor <;> intro h <;> linarith
    by_cases hz : z ∈ Set.Iic (x - u)
    · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz]; rfl
    · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz]
  rw [e, integral_indicator_one measurableSet_Iic, cdf_eq_real]

theorem integrable_cdf_comp (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x : ℝ) : Integrable (fun u => cdf μ (x - u)) ν := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall (fun u => ?_))
  · exact ((monotone_cdf μ).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _

/-- **The smoothing inequality** (Esseen) for a Gaussian limit. -/
theorem smoothing_ineq (hv : v ≠ 0) (hs : s ≠ 0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun t => gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|))
    (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 s) x|
      ≤ 2 * (π⁻¹ * ∫ t, gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t|)
        + 6 * √(v : ℝ) / √(s : ℝ) := by
  set β := π⁻¹ * ∫ t, gk v t * ‖charFun μ t - charFun (gaussianReal 0 s) t‖ / |t| with hβ
  set F := cdf μ
  set G := cdf (gaussianReal 0 s)
  set N := gaussianReal 0 v
  set m := (√(s : ℝ))⁻¹ with hm
  set δ := 2 * √(v : ℝ) with hδ
  have hvp := vpos hv
  have hδ0 : 0 ≤ δ := by positivity
  have hm0 : 0 ≤ m := by positivity
  -- the smoothed difference
  have hsm : ∀ y, |∫ u, (F (y - u) - G (y - u)) ∂N| ≤ β := by
    intro y
    rw [integral_sub (integrable_cdf_comp _ _ y) (integrable_cdf_comp _ _ y),
      ← cdf_conv_eq, ← cdf_conv_eq]
    exact smoothed_diff_le hv μ s hint y
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hsm 0)
  -- the supremum of the difference
  have hbdd : BddAbove (Set.range fun y => |F y - G y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := cdf_nonneg μ y; have := cdf_le_one μ y
    have := cdf_nonneg (gaussianReal 0 s) y; have := cdf_le_one (gaussianReal 0 s) y
    rw [abs_le]; constructor <;> linarith
  set Δ := ⨆ y, |F y - G y| with hΔ
  have hle : ∀ y, |F y - G y| ≤ Δ := fun y => le_ciSup hbdd y
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hle 0)
  -- the window and its complement
  set A := Set.Icc (-δ) δ with hA
  have hAm : MeasurableSet A := measurableSet_Icc
  set p := N.real Aᶜ with hp
  have hp1 : p ≤ 1 / 4 := gauss_tail hv
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hpA : N.real A = 1 - p := by
    have := measureReal_add_measureReal_compl (μ := N) hAm
    have hu : N.real Set.univ = 1 := by simp [measureReal_def]
    rw [hu] at this
    linarith
  -- one-sided bound, used with both signs
  have side : ∀ (h : ℝ → ℝ) (c : ℝ), Integrable h N → (∀ u ∈ A, c ≤ h u) → (∀ u, -Δ ≤ h u) →
      ∫ u, h u ∂N ≤ β → c ≤ (4 / 3) * β + Δ / 3 := by
    intro h c hi hA hall hβh
    have i1 : N.real A • c ≤ ∫ u in A, h u ∂N :=
      setIntegral_ge_of_const_le hAm (measure_ne_top _ _) hA hi.integrableOn
    have i2 : N.real Aᶜ • (-Δ) ≤ ∫ u in Aᶜ, h u ∂N :=
      setIntegral_ge_of_const_le hAm.compl (measure_ne_top _ _) (fun u _ => hall u)
        hi.integrableOn
    have hsplit := integral_add_compl hAm hi
    rw [smul_eq_mul, hpA] at i1
    rw [smul_eq_mul, ← hp] at i2
    have htot : (1 - p) * c - p * Δ ≤ β := by linarith
    by_cases hc : c ≤ 0
    · linarith
    · push_neg at hc
      have : (3 / 4) * c ≤ (1 - p) * c := by nlinarith
      have : p * Δ ≤ Δ / 4 := by nlinarith
      linarith
  have hupper : ∀ x0, F x0 - G x0 ≤ (4 / 3) * β + 2 * m * δ + Δ / 3 := by
    intro x0
    have := side (fun u => F (x0 + δ - u) - G (x0 + δ - u)) (F x0 - G x0 - 2 * m * δ)
      ((integrable_cdf_comp _ _ _).sub (integrable_cdf_comp _ _ _))
      (fun u hu => by
        simp only [hA, Set.mem_Icc] at hu
        have h1 : F x0 ≤ F (x0 + δ - u) := monotone_cdf μ (by linarith)
        have h2 := cdf_gauss_lip hs (show x0 ≤ x0 + δ - u by linarith)
        have h3 : m * (x0 + δ - u - x0) ≤ m * (2 * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0
        simp only [G, F] at *
        linarith)
      (fun u => by have := hle (x0 + δ - u); rw [abs_le] at this; linarith [this.1])
      ((le_abs_self _).trans (hsm (x0 + δ)))
    linarith
  have hlower : ∀ x0, G x0 - F x0 ≤ (4 / 3) * β + 2 * m * δ + Δ / 3 := by
    intro x0
    have hsm' : ∫ u, (G (x0 - δ - u) - F (x0 - δ - u)) ∂N ≤ β := by
      have e : ∫ u, (G (x0 - δ - u) - F (x0 - δ - u)) ∂N
          = -∫ u, (F (x0 - δ - u) - G (x0 - δ - u)) ∂N := by
        rw [← integral_neg]; congr 1; ext u; ring
      rw [e]
      exact (neg_le_abs _).trans (hsm (x0 - δ))
    have := side (fun u => G (x0 - δ - u) - F (x0 - δ - u)) (G x0 - F x0 - 2 * m * δ)
      ((integrable_cdf_comp _ _ _).sub (integrable_cdf_comp _ _ _))
      (fun u hu => by
        simp only [hA, Set.mem_Icc] at hu
        have h1 : F (x0 - δ - u) ≤ F x0 := monotone_cdf μ (by linarith)
        have h2 := cdf_gauss_lip hs (show x0 - δ - u ≤ x0 by linarith)
        have h3 : m * (x0 - (x0 - δ - u)) ≤ m * (2 * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0
        simp only [G, F] at *
        linarith)
      (fun u => by have := hle (x0 - δ - u); rw [abs_le] at this; linarith [this.2])
      hsm'
    linarith
  have hΔle : Δ ≤ (4 / 3) * β + 2 * m * δ + Δ / 3 := by
    apply ciSup_le
    intro y
    rw [abs_le]; constructor
    · linarith [hlower y]
    · linarith [hupper y]
  have hfin : Δ ≤ 2 * β + 3 * m * δ := by linarith
  have hmd : 3 * m * δ = 6 * √(v : ℝ) / √(s : ℝ) := by
    rw [hm, hδ]; field_simp; ring
  calc |F x - G x| ≤ Δ := hle x
    _ ≤ 2 * β + 3 * m * δ := hfin
    _ = _ := by rw [hmd]

end Esseen
