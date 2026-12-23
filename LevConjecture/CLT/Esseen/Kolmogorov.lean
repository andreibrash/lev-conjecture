import LevConjecture.CLT.Esseen.Smoothing

/-!
# Esseen-type smoothing, part 3: a Kolmogorov-distance bound from a characteristic-function rate

If a probability measure `ν` on `ℝ` satisfies `|φ_ν(t) - 1| ≤ √n |t|` and
`|φ_ν(t) - e^{-st²/2}| ≤ K (1+|t|)³ n^{-1/10}` for `|t| ≤ n^{1/40}`, where `0 < s ≤ 1` and
`n ≥ 3`, then `sup_x |F_ν(x) - F_{N(0,s)}(x)| ≤ (12 + 32K + 6/√s) n^{-1/40} log n`
(`kolmogorov_of_charFun`).

The proof applies `Esseen.smoothing_ineq` with smoothing variance `v = (n^{-1/40} log n)²` and
splits the integral at `|t| = 1/n` and `|t| = T = n^{1/40}`.

This file depends only on Mathlib.
-/

open MeasureTheory ProbabilityTheory Complex Set Filter Topology
open scoped NNReal Real

namespace Esseen

theorem charFun_gauss0 (s : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 s) t = ((Real.exp (-(s : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast; ring

theorem norm_charFun_gauss_sub_one (s : ℝ≥0) (hs1 : (s : ℝ) ≤ 1) {t : ℝ} (ht : |t| ≤ 1) :
    ‖charFun (gaussianReal 0 s) t - 1‖ ≤ |t| := by
  rw [charFun_gauss0, show ((Real.exp (-(s : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) - 1
    = ((Real.exp (-(s : ℝ) * t ^ 2 / 2) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : Real.exp (-(s : ℝ) * t ^ 2 / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (s : ℝ) * t ^ 2 := by positivity
    linarith
  have h2 := Real.add_one_le_exp (-(s : ℝ) * t ^ 2 / 2)
  rw [abs_of_nonpos (by linarith)]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have ht2 : t ^ 2 ≤ |t| := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  have : (s : ℝ) * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  linarith

set_option maxHeartbeats 2000000 in
/-- **Kolmogorov distance from a characteristic-function rate.** -/
theorem kolmogorov_of_charFun (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℝ≥0) (hs : s ≠ 0)
    (hs1 : (s : ℝ) ≤ 1) (n K : ℝ) (hn : 3 ≤ n) (hK : 0 ≤ K)
    (hsmall : ∀ t, ‖charFun ν t - 1‖ ≤ √n * |t|)
    (hrate : ∀ t, |t| ≤ n ^ ((1 : ℝ) / 40) →
      ‖charFun ν t - charFun (gaussianReal 0 s) t‖ ≤ K * (1 + |t|) ^ 3 * n ^ (-(1 : ℝ) / 10))
    (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 s) x|
      ≤ (12 + 32 * K + 6 / √(s : ℝ)) * (n ^ (-(1 : ℝ) / 40) * Real.log n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  set T := n ^ ((1 : ℝ) / 40) with hT
  set w := n ^ (-(1 : ℝ) / 40) * L with hw
  set ε := 1 / n with hε
  have hT1 : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have hTpos : 0 < T := by linarith
  have hnw : 0 < n ^ (-(1 : ℝ) / 40) := Real.rpow_pos_of_pos hn0 _
  have hwpos : 0 < w := by positivity
  have hTw : T * w = L := by
    rw [hT, hw, ← mul_assoc, ← Real.rpow_add hn0]; norm_num
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hn0]; exact hn1
  have hεT : ε ≤ T := hε1.trans hT1
  set v : ℝ≥0 := ⟨w ^ 2, sq_nonneg _⟩ with hv
  have hvv : (v : ℝ) = w ^ 2 := rfl
  have hv0 : v ≠ 0 := by
    intro h; have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hvv, NNReal.coe_zero] at this
    exact (pow_pos hwpos 2).ne' this
  have hsqv : √(v : ℝ) = w := by rw [hvv, Real.sqrt_sq hwpos.le]
  -- the integrand and its majorants
  set D : ℝ → ℂ := fun t => charFun ν t - charFun (gaussianReal 0 s) t with hD
  set f : ℝ → ℝ := fun t => gk v t * ‖D t‖ / |t| with hf
  set c1 := √n + 1 with hc1
  set A2 := K * (1 + T) ^ 3 * n ^ (-(1 : ℝ) / 10) with hA2
  set S := (fun t : ℝ => |t|) ⁻¹' Icc ε T with hS
  set k1 : ℝ → ℝ := (Icc (-ε) ε).indicator (fun _ => c1) with hk1
  set k2 : ℝ → ℝ := S.indicator (fun t => A2 * |t|⁻¹) with hk2
  set B3 := 2 / T * Real.exp (-((v : ℝ) * T ^ 2 / 4)) with hB3
  set k3 : ℝ → ℝ := fun t => B3 * Real.exp (-((v : ℝ) / 4) * t ^ 2) with hk3
  have hc10 : 0 ≤ c1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  have hB30 : 0 ≤ B3 := by positivity
  have hk1n : ∀ t, 0 ≤ k1 t := fun t => Set.indicator_nonneg (fun _ _ => hc10) t
  have hk2n : ∀ t, 0 ≤ k2 t := fun t => Set.indicator_nonneg
    (fun u _ => mul_nonneg hA20 (inv_nonneg.mpr (abs_nonneg u))) t
  have hk3n : ∀ t, 0 ≤ k3 t := fun t => mul_nonneg hB30 (Real.exp_pos _).le
  have hSm : MeasurableSet S := measurableSet_Icc.preimage continuous_abs.measurable
  -- pointwise domination
  have hdom : ∀ t, f t ≤ k1 t + k2 t + k3 t := by
    intro t
    have hgk1 : gk v t ≤ 1 := gk_le_one t
    have hgk0 : 0 < gk v t := gk_pos t
    rcases eq_or_ne t 0 with h0 | h0
    · have : f t = 0 := by simp [hf, h0]
      rw [this]; linarith [hk1n t, hk2n t, hk3n t]
    have hta : 0 < |t| := abs_pos.mpr h0
    by_cases h1 : |t| ≤ ε
    · have hk1t : k1 t = c1 := by
        rw [hk1]; apply Set.indicator_of_mem
        rw [Set.mem_Icc]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
      have hDle : ‖D t‖ ≤ c1 * |t| := by
        have e : D t = (charFun ν t - 1) - (charFun (gaussianReal 0 s) t - 1) := by
          simp only [hD]; ring
        rw [e]
        calc _ ≤ ‖charFun ν t - 1‖ + ‖charFun (gaussianReal 0 s) t - 1‖ := norm_sub_le _ _
          _ ≤ √n * |t| + |t| :=
            add_le_add (hsmall t) (norm_charFun_gauss_sub_one s hs1 (h1.trans hε1))
          _ = c1 * |t| := by rw [hc1]; ring
      have : f t ≤ c1 := by
        simp only [hf]
        rw [div_le_iff₀ hta]
        calc gk v t * ‖D t‖ ≤ 1 * (c1 * |t|) :=
              mul_le_mul hgk1 hDle (norm_nonneg _) zero_le_one
          _ = c1 * |t| := one_mul _
      linarith [hk2n t, hk3n t]
    push_neg at h1
    by_cases h2 : |t| ≤ T
    · have hk2t : k2 t = A2 * |t|⁻¹ := by
        rw [hk2]; apply Set.indicator_of_mem
        show |t| ∈ Icc ε T
        exact ⟨h1.le, h2⟩
      have hDle : ‖D t‖ ≤ A2 := by
        have := hrate t h2
        calc ‖D t‖ ≤ K * (1 + |t|) ^ 3 * n ^ (-(1 : ℝ) / 10) := this
          _ ≤ A2 := by
            rw [hA2]
            have : (1 + |t|) ^ 3 ≤ (1 + T) ^ 3 := by
              apply pow_le_pow_left₀ (by positivity); linarith
            gcongr
      have : f t ≤ A2 * |t|⁻¹ := by
        simp only [hf]
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (abs_nonneg t))
        calc gk v t * ‖D t‖ ≤ 1 * A2 := mul_le_mul hgk1 hDle (norm_nonneg _) zero_le_one
          _ = A2 := one_mul _
      linarith [hk1n t, hk3n t]
    push_neg at h2
    have hD2 : ‖D t‖ ≤ 2 := by
      simp only [hD]
      calc _ ≤ ‖charFun ν t‖ + ‖charFun (gaussianReal 0 s) t‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
        _ = 2 := by norm_num
    have hgk : gk v t ≤ Real.exp (-((v : ℝ) * T ^ 2 / 4)) * Real.exp (-((v : ℝ) / 4) * t ^ 2) := by
      rw [← Real.exp_add, gk]
      apply Real.exp_le_exp.mpr
      have ht2 : T ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ hTpos.le h2.le 2
      have hv0' : (0 : ℝ) ≤ v := v.2
      nlinarith
    have : f t ≤ k3 t := by
      simp only [hf, hk3, hB3]
      rw [div_le_iff₀ hta]
      have hTt : 2 / T * |t| ≥ 2 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hTpos]; linarith
      have hE : 0 ≤ Real.exp (-((v : ℝ) * T ^ 2 / 4)) * Real.exp (-((v : ℝ) / 4) * t ^ 2) :=
        by positivity
      calc gk v t * ‖D t‖ ≤ (Real.exp (-((v : ℝ) * T ^ 2 / 4)) * Real.exp (-((v : ℝ) / 4) * t ^ 2)) * 2 :=
            mul_le_mul hgk hD2 (norm_nonneg _) hE
        _ ≤ (Real.exp (-((v : ℝ) * T ^ 2 / 4)) * Real.exp (-((v : ℝ) / 4) * t ^ 2)) * (2 / T * |t|) :=
            mul_le_mul_of_nonneg_left hTt hE
        _ = _ := by ring
    linarith [hk1n t, hk2n t]
  -- integrability
  have hk1i : Integrable k1 := by
    rw [hk1]
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hSfin : volume S < ⊤ := by
    have hsub : S ⊆ Icc (-T) T := by
      intro t ht
      have ht' : |t| ∈ Icc ε T := ht
      rw [Set.mem_Icc] at ht' ⊢
      constructor <;> linarith [neg_abs_le t, le_abs_self t, ht'.2]
    exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hk2i : Integrable k2 := by
    rw [hk2]
    refine IntegrableOn.integrable_indicator ?_ hSm
    refine IntegrableOn.of_bound hSfin ?_ (A2 * ε⁻¹) ?_
    · exact (measurable_const.mul (continuous_abs.measurable.inv)).aestronglyMeasurable
        |>.restrict
    · refine (ae_restrict_iff' hSm).mpr (Eventually.of_forall (fun t ht => ?_))
      have ht' : |t| ∈ Icc ε T := ht
      have hta : 0 < |t| := lt_of_lt_of_le hε0 ht'.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA20 (inv_nonneg.mpr hta.le))]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hta hε0).mpr ht'.1) hA20
  have hvpos : (0 : ℝ) < v / 4 := by have := vpos hv0; linarith
  have hk3i : Integrable k3 := (integrable_exp_neg_mul_sq hvpos).const_mul B3
  have hfm : AEStronglyMeasurable f := by
    have h1 : Continuous (gk v) := continuous_gk
    have h2 : Continuous (charFun ν) := continuous_charFun
    have h3 : Continuous (charFun (gaussianReal 0 s)) := continuous_charFun
    have hm : Measurable f :=
      ((h1.mul (h2.sub h3).norm).measurable).div continuous_abs.measurable
    exact hm.aestronglyMeasurable
  have hf0 : ∀ t, 0 ≤ f t := fun t => by
    simp only [hf]; exact div_nonneg (mul_nonneg (gk_pos t).le (norm_nonneg _)) (abs_nonneg t)
  have hfi : Integrable f := by
    refine Integrable.mono' ((hk1i.add hk2i).add hk3i) hfm (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    exact hdom t
  -- the three integrals
  have I1 : ∫ t, k1 t = c1 * (2 * ε) := by
    rw [hk1, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have I2 : ∫ t, k2 t = 2 * A2 * Real.log (T / ε) := by
    have e : k2 = fun t => (Icc ε T).indicator (fun r => A2 * r⁻¹) |t| := by
      ext t
      rw [hk2]
      by_cases ht : |t| ∈ Icc ε T
      · rw [Set.indicator_of_mem (show t ∈ S from ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (show t ∉ S from ht), Set.indicator_of_notMem ht]
    rw [e, integral_comp_abs (f := fun r => (Icc ε T).indicator (fun r => A2 * r⁻¹) r),
      setIntegral_indicator measurableSet_Icc]
    have hI : Ioi (0 : ℝ) ∩ Icc ε T = Icc ε T := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨lt_of_lt_of_le hε0 h.1, h⟩
    rw [hI, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hεT, integral_inv_of_pos hε0 hTpos]
    ring
  have I3 : ∫ t, k3 t = B3 * √(π / ((v : ℝ) / 4)) := by
    simp only [hk3]
    rw [integral_const_mul, integral_gaussian]
  have hint : ∫ t, f t ≤ c1 * (2 * ε) + 2 * A2 * Real.log (T / ε) + B3 * √(π / ((v : ℝ) / 4)) := by
    have hmono := integral_mono hfi ((hk1i.add hk2i).add hk3i) (fun t => hdom t)
    have h1 := integral_add (hk1i.add hk2i) hk3i
    have h2 := integral_add hk1i hk2i
    simp only [Pi.add_apply] at h1 h2 hmono
    linarith
  -- estimating the pieces
  have hP : n ^ (-(1 : ℝ) / 40) * L = w := rfl
  have e1 : c1 * (2 * ε) ≤ 4 * (n ^ (-(1 : ℝ) / 40) * L) := by
    have hsq : 1 ≤ √n := by rw [Real.one_le_sqrt]; exact hn1
    have hsqpos : 0 < √n := by linarith
    have hnn : n = √n * √n := (Real.mul_self_sqrt hn0.le).symm
    have h1 : c1 * (2 * ε) ≤ 4 / √n := by
      rw [hc1, hε, le_div_iff₀ hsqpos]
      rw [show (√n + 1) * (2 * (1 / n)) * √n = 2 * (√n + 1) * √n / n by ring, div_le_iff₀ hn0]
      nlinarith
    have h2 : 1 / √n ≤ n ^ (-(1 : ℝ) / 40) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc c1 * (2 * ε) ≤ 4 / √n := h1
      _ = 4 * (1 / √n) := by ring
      _ ≤ 4 * (n ^ (-(1 : ℝ) / 40) * 1) := by rw [mul_one]; gcongr
      _ ≤ 4 * (n ^ (-(1 : ℝ) / 40) * L) := by gcongr
  have e2 : 2 * A2 * Real.log (T / ε) ≤ 32 * K * (n ^ (-(1 : ℝ) / 40) * L) := by
    have hlog : Real.log (T / ε) ≤ 2 * L := by
      rw [hε, div_div_eq_mul_div, div_one, Real.log_mul hTpos.ne' hn0.ne', hT,
        Real.log_rpow hn0]
      rw [← hL]; nlinarith
    have hT3 : (1 + T) ^ 3 ≤ 8 * T ^ 3 := by nlinarith [sq_nonneg T]
    have hTpow : T ^ 3 * n ^ (-(1 : ℝ) / 10) = n ^ (-(1 : ℝ) / 40) := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      norm_num
    have hlog0 : 0 ≤ Real.log (T / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    have hn10 : 0 ≤ n ^ (-(1 : ℝ) / 10) := (Real.rpow_pos_of_pos hn0 _).le
    calc 2 * A2 * Real.log (T / ε)
        ≤ 2 * (K * (8 * T ^ 3) * n ^ (-(1 : ℝ) / 10)) * (2 * L) := by
          rw [hA2]; gcongr
      _ = 32 * K * ((T ^ 3 * n ^ (-(1 : ℝ) / 10)) * L) := by ring
      _ = _ := by rw [hTpow]
  have e3 : B3 * √(π / ((v : ℝ) / 4)) ≤ 8 * (n ^ (-(1 : ℝ) / 40) * L) := by
    have hvT : (v : ℝ) * T ^ 2 = L ^ 2 := by rw [hvv, ← hTw]; ring
    have hsq : √(π / ((v : ℝ) / 4)) = 2 * √π / w := by
      have h4 : (v : ℝ) / 4 = (w / 2) ^ 2 := by rw [hvv]; ring
      rw [Real.sqrt_div' π (by positivity), h4, Real.sqrt_sq (by positivity)]
      field_simp
    have hexp : Real.exp (-((v : ℝ) * T ^ 2 / 4)) ≤ n ^ (-(1 : ℝ) / 40) := by
      rw [hvT, Real.rpow_def_of_pos hn0, ← hL]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpi : √π ≤ 2 := by
      have h := Real.sqrt_le_sqrt (show π ≤ 2 ^ 2 by nlinarith [Real.pi_lt_four])
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    rw [hsq, hB3]
    have e : 2 / T * Real.exp (-((v : ℝ) * T ^ 2 / 4)) * (2 * √π / w)
        = 4 * √π * Real.exp (-((v : ℝ) * T ^ 2 / 4)) / L := by
      rw [← hTw]; field_simp; norm_num
    rw [e, div_le_iff₀ (by linarith)]
    have hpow0 : 0 ≤ n ^ (-(1 : ℝ) / 40) := hnw.le
    have hexp0 : 0 ≤ Real.exp (-((v : ℝ) * T ^ 2 / 4)) := (Real.exp_pos _).le
    calc 4 * √π * Real.exp (-((v : ℝ) * T ^ 2 / 4)) ≤ 4 * 2 * n ^ (-(1 : ℝ) / 40) := by
          gcongr
      _ ≤ 8 * (n ^ (-(1 : ℝ) / 40) * L) * L := by
          have : 1 ≤ L * L := by nlinarith
          nlinarith
  -- assemble
  have hsm := smoothing_ineq hv0 hs ν hfi x
  have hI0 : 0 ≤ ∫ t, f t := integral_nonneg hf0
  have hpi : 2 * π⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hsmooth : 6 * √(v : ℝ) / √(s : ℝ) = 6 / √(s : ℝ) * (n ^ (-(1 : ℝ) / 40) * L) := by
    rw [hsqv, hP]; ring
  have hP0 : 0 ≤ n ^ (-(1 : ℝ) / 40) * L := by positivity
  calc |cdf ν x - cdf (gaussianReal 0 s) x|
      ≤ 2 * (π⁻¹ * ∫ t, f t) + 6 * √(v : ℝ) / √(s : ℝ) := hsm
    _ ≤ (∫ t, f t) + 6 / √(s : ℝ) * (n ^ (-(1 : ℝ) / 40) * L) := by
        rw [hsmooth]
        have : 2 * (π⁻¹ * ∫ t, f t) ≤ ∫ t, f t := by
          rw [← mul_assoc]; nlinarith
        linarith
    _ ≤ (4 + 32 * K + 8) * (n ^ (-(1 : ℝ) / 40) * L) + 6 / √(s : ℝ) * (n ^ (-(1 : ℝ) / 40) * L) := by
        linarith
    _ = _ := by ring

end Esseen
