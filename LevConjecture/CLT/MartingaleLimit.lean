import LevConjecture.CLT.MartingalePart
import MartingaleCLT.Distribution

/-!
# CLT, part 7: the martingale part converges to `𝒩(0, σ²)`

Proposition M of the notes: `M / √n → 𝒩(0, e⁻¹ - 2e⁻²)` in distribution, for any sequence of
finite abelian groups whose orders tend to infinity. This applies the reusable library
`MartingaleCLT.tendstoInDistribution_sum` to the increments `X_k = w_k (xi_k - piK_k) / √n`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- Orderings carry the discrete σ-algebra. -/
instance instMeasurableSpaceOrderings {n : ℕ} {G : Type*} : MeasurableSpace (Fin n ≃ G) := ⊤

instance {n : ℕ} {G : Type*} : MeasurableSingletonClass (Fin n ≃ G) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance instNonemptyOrderings (G : Type*) [Fintype G] : Nonempty (Fin (Fintype.card G) ≃ G) :=
  ⟨(Fintype.equivFin G).symm⟩

/-- `σ² = e⁻¹ - 2e⁻²` as a nonnegative real. -/
noncomputable def sig2nn : ℝ≥0 := ⟨sig2, sig2_nonneg⟩

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The normalized martingale increments. -/
noncomputable def Xm (σ : Fin n ≃ G) (k : ℕ) : ℝ := w n (k + 1) * inc (σ : Fin n → G) k / Real.sqrt n

theorem sum_Xm (σ : Fin n ≃ G) : ∑ k ∈ range n, Xm σ k = Mpart (σ : Fin n → G) / Real.sqrt n := by
  unfold Xm Mpart inc
  rw [sum_div]

theorem sum_Xm_sq (σ : Fin n ≃ G) : ∑ k ∈ range n, Xm σ k ^ 2 = Qv (σ : Fin n → G) := by
  unfold Xm Qv
  rw [sum_div]
  refine sum_congr rfl (fun k _ => ?_)
  rw [div_pow, Real.sq_sqrt (n.cast_nonneg)]
  ring

theorem abs_Xm_le (σ : Fin n ≃ G) (k : ℕ) (hk : k < n) : |Xm σ k| ≤ 1 / Real.sqrt n := by
  unfold Xm
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hw := w_nonneg_le n (k + 1)
  calc |w n (k + 1)| * |inc (σ : Fin n → G) k| ≤ 1 * 1 :=
        mul_le_mul (by rw [abs_of_nonneg hw.1]; exact hw.2) (abs_inc_le _ k hk) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem Qv_le_one (σ : Fin n ≃ G) : Qv (σ : Fin n → G) ≤ 1 := by
  unfold Qv
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  rw [div_le_one hn]
  calc ∑ i ∈ range n, w n (i + 1) ^ 2 * inc (σ : Fin n → G) i ^ 2 ≤ ∑ _i ∈ range n, (1 : ℝ) := by
        refine sum_le_sum (fun i hi => ?_)
        have hw := w_nonneg_le n (i + 1)
        have h1 : w n (i + 1) ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
        have h2 : inc (σ : Fin n → G) i ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_inc_le _ i (mem_range.mp hi))
        calc w n (i + 1) ^ 2 * inc (σ : Fin n → G) i ^ 2 ≤ 1 * 1 :=
              mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
    _ = n := by simp

theorem Xm_mart (k : ℕ) (hk : k < n) (φ : (Fin k → ℝ) → ℂ) :
    ∑ σ : Fin n ≃ G, φ (fun j => Xm σ j) * (Xm σ k : ℂ) = 0 := by
  have hinv : ∀ (σ : Fin n ≃ G) (b : Fin n), k ≤ b.val →
      (fun j : Fin k => Xm ((Equiv.swap ⟨k, hk⟩ b).trans σ) j) = (fun j : Fin k => Xm σ j) := by
    intro σ b hb
    funext j
    have hj := j.isLt
    unfold Xm inc
    rw [xi_swap_inv σ ⟨k, hk⟩ b (j.val + 1) j.isLt (by omega),
      piK_swap_inv σ ⟨k, hk⟩ b j.val j.isLt.le (by omega)]
  have hre := martingale_orth' (G := G) k hk (fun σ => (φ (fun j => Xm σ j)).re)
    (fun σ b hb => by simp only [hinv σ b hb])
  have him := martingale_orth' (G := G) k hk (fun σ => (φ (fun j => Xm σ j)).im)
    (fun σ b hb => by simp only [hinv σ b hb])
  have hX : ∀ σ : Fin n ≃ G, Xm σ k
      = (w n (k + 1) / Real.sqrt n) * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
    intro σ; unfold Xm inc; ring
  have hre' : ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).re * Xm σ k = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).re
          * (w n (k + 1) / Real.sqrt n * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)))
        = w n (k + 1) / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).re
            * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [hre, mul_zero]
  have him' : ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).im * Xm σ k = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).im
          * (w n (k + 1) / Real.sqrt n * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)))
        = w n (k + 1) / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => Xm σ j)).im
            * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [him, mul_zero]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact hre'
  · rw [Complex.im_sum, Complex.zero_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact him'

/-- **Proposition M.** For finite abelian groups `G_j` with `|G_j| → ∞`, the martingale part
satisfies `M / √n → 𝒩(0, e⁻¹ - 2e⁻²)` in distribution. -/
theorem martingale_part_clt (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        Mpart (σ : Fin (Fintype.card (Gs j)) → Gs j) / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 sig2nn) := by
  have hcl : Tendsto (fun j => 1 / Real.sqrt (Fintype.card (Gs j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 / Real.sqrt m) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr (fun m => ?_)
      rw [Real.sqrt_div' _ (m.cast_nonneg), Real.sqrt_one]
    exact h1.comp hG
  have hQ : Tendsto (fun j => (∑ σ : Fin (Fintype.card (Gs j)) ≃ Gs j,
      |∑ k ∈ range (Fintype.card (Gs j)), Xm σ k ^ 2 - (sig2nn : ℝ)|)
        / (Fintype.card (Fin (Fintype.card (Gs j)) ≃ Gs j) : ℝ)) atTop (𝓝 0) := by
    simp_rw [sum_Xm_sq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hQ_uniform ε hε
    obtain ⟨J, hJ⟩ := (tendsto_atTop.mp hG) N |>.exists_forall_of_atTop
    refine ⟨J, fun j hj => ?_⟩
    have h := hN (Fintype.card (Gs j)) (hJ j hj) (Gs j) (Fintype.equivFin (Gs j)).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact h
  have key := MartingaleCLT.tendstoInDistribution_sum
    (Ω := fun j => Fin (Fintype.card (Gs j)) ≃ Gs j)
    (fun j k σ => Xm σ k) (fun j => Fintype.card (Gs j))
    (fun j k hk φ => Xm_mart k hk φ)
    (fun j => 1 / Real.sqrt (Fintype.card (Gs j))) (fun j => by positivity)
    (fun j k hk σ => abs_Xm_le σ k hk) hcl 1
    (fun j σ => by rw [sum_Xm_sq]; exact Qv_le_one σ) sig2nn hQ
  simp_rw [sum_Xm] at key
  exact key

end CLT
end LevConjecture

#print axioms LevConjecture.CLT.martingale_part_clt
