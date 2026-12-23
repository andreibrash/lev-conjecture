import MartingaleCLT.Finite

/-!
# Convergence in distribution

For a sequence of finite uniform probability spaces carrying martingale difference sequences with
uniformly small increments, bounded quadratic variation, and quadratic variation converging in mean
to `σ²`, the sums converge in distribution to `𝒩(0, σ²)` (`tendstoInDistribution_sum`).
The passage from characteristic functions to distributions is Mathlib's Lévy continuity theorem
(`TendstoInDistribution.of_tendsto_charFun`).
-/

open MeasureTheory ProbabilityTheory Complex Finset Filter Topology
open scoped NNReal

namespace MartingaleCLT

theorem charFun_uniformOn_map {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) (t : ℝ) :
    charFun ((uniformOn (Set.univ : Set Ω)).map f) t
      = (∑ ω, Complex.exp (((t * f ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ) := by
  rw [charFun_apply_real, integral_map (Measurable.of_discrete.aemeasurable)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [integral_fintype (Integrable.of_finite)]
  rw [sum_div]
  refine sum_congr rfl (fun ω _ => ?_)
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  ring

/-- **Martingale CLT** (finite uniform spaces, bounded increments). -/
theorem tendstoInDistribution_sum {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (X : ∀ n, ℕ → Ω n → ℝ) (K : ℕ → ℕ)
    (hmart : ∀ n, ∀ k < K n, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X n j ω) * (X n k ω : ℂ) = 0)
    (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hc : ∀ n, ∀ k < K n, ∀ ω, |X n k ω| ≤ c n)
    (hcl : Tendsto c atTop (𝓝 0)) (C : ℝ) (hC : ∀ n ω, ∑ k ∈ range (K n), X n k ω ^ 2 ≤ C)
    (σ2 : ℝ≥0)
    (hQ : Tendsto (fun n => (∑ ω, |∑ k ∈ range (K n), X n k ω ^ 2 - (σ2 : ℝ)|)
      / (Fintype.card (Ω n) : ℝ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ k ∈ range (K n), X n k ω) atTop (id : ℝ → ℝ)
      (fun n => uniformOn (Set.univ : Set (Ω n))) (gaussianReal 0 σ2) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable (fun t => ?_)
  rw [Measure.map_id, charFun_gaussianReal]
  have htarget : Complex.exp (↑t * ↑(0 : ℝ) * I - ↑(σ2 : ℝ) * ↑t ^ 2 / 2)
      = ((Real.exp (-(t ^ 2 * (σ2 : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [htarget, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (?_ : Tendsto (fun n =>
    2 * |t| ^ 3 * c n * C + Real.exp (t ^ 2 * C / 2) * (t ^ 2 / 2)
      * ((∑ ω, |∑ k ∈ range (K n), X n k ω ^ 2 - (σ2 : ℝ)|) / (Fintype.card (Ω n) : ℝ))) atTop (𝓝 0))
  · rw [charFun_uniformOn_map]
    have := charFun_bound (X n) (K n) (hmart n) t (c n) C σ2 σ2.2 (hc0 n) (hc n) (hC n)
    convert this using 3
  · have h1 : Tendsto (fun n => 2 * |t| ^ 3 * c n * C) atTop (𝓝 0) := by
      have := (hcl.const_mul (2 * |t| ^ 3)).mul_const C
      simpa using this
    have h2 := hQ.const_mul (Real.exp (t ^ 2 * C / 2) * (t ^ 2 / 2))
    simpa using h1.add h2

end MartingaleCLT
