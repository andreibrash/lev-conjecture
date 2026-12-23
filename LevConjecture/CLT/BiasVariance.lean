import LevConjecture.CLT.MartingaleLimit

/-!
# CLT, part 8: the bias part, reduced to one covariance estimate

`B = N - n(1 - q^n) - M` (Lemma 5), so
`E B² = Var N - E M² + (E N - n(1-q^n))² - 2 (E[N M] - E[M²])`.
Theorem 3 of the first paper gives `Var N = σ² n + O(log² n)`, Theorem 1 gives `E N - n(1-q^n) = O(log n)`, and
Proposition M gives `E M² = σ² n + o(n)`. What remains is the single estimate
`E[N M] - E[M²] = Σ_k w_k (E[N (ξ_k - π_k)] - w_k E[π_k(1-π_k)]) = o(n)`  (`KeyHyp`).
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem sum_N_mul_Mpart :
    ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * Mpart (σ : Fin n → G)
      = ∑ i ∈ range n, w n (i + 1) * ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i := by
  unfold Mpart inc
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun σ _ => by ring))

/-- The constant `c = n (1 - q^n)`. -/
noncomputable def cN (n : ℕ) : ℝ := n * (1 - (1 - 1 / (n : ℝ)) ^ n)

theorem sum_B_sq (hn : 0 < n) :
    ∑ σ : Fin n ≃ G, Bpart (σ : Fin n → G) ^ 2
      = ∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ) - cN n) ^ 2
        - 2 * ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * Mpart (σ : Fin n → G)
        + ∑ σ : Fin n ≃ G, Mpart (σ : Fin n → G) ^ 2 := by
  have hB : ∀ σ : Fin n ≃ G, Bpart (σ : Fin n → G)
      = ((Ndist (σ : Fin n → G) : ℝ) - cN n) - Mpart (σ : Fin n → G) := by
    intro σ
    have := decomposition (σ : Fin n → G) hn
    unfold cN; linarith
  have hM := sum_Mpart (G := G) (n := n)
  have hexp : ∀ σ : Fin n ≃ G, Bpart (σ : Fin n → G) ^ 2
      = ((Ndist (σ : Fin n → G) : ℝ) - cN n) ^ 2
        - 2 * ((Ndist (σ : Fin n → G) : ℝ) * Mpart (σ : Fin n → G))
        + 2 * cN n * Mpart (σ : Fin n → G) + Mpart (σ : Fin n → G) ^ 2 := by
    intro σ; rw [hB]; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hM]
  ring

/-- The key covariance error `E[N M] - E[M²]`, written per time. -/
noncomputable def keyErr (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ) : ℝ :=
  ∑ i ∈ range n, w n (i + 1) *
    ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
      - w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
          / Fintype.card (Fin n ≃ G))

/-- **The remaining estimate**: `E[N M] - E[M²] = o(n)`, uniformly over groups. -/
def KeyHyp : Prop :=
  ∀ ε > 0, ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    N0 ≤ Fintype.card G → |keyErr G (Fintype.card G)| ≤ ε * Fintype.card G

theorem mean_B_sq (hn : 0 < n) (e : Fin n ≃ G) :
    (∑ σ : Fin n ≃ G, Bpart (σ : Fin n → G) ^ 2) / Fintype.card (Fin n ≃ G)
      = ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G)
          - ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G)) ^ 2)
        - n * ((∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G))
        + ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n) ^ 2
        - 2 * keyErr G n := by
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set Nc := (Fintype.card (Fin n ≃ G) : ℝ)
  have hM2 := sum_Mpart_sq (G := G) (n := n)
  have hVc : ∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)
      = (∑ i ∈ range n, w n (i + 1) ^ 2 *
          ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1))) / n := by
    unfold Vc
    rw [← sum_div, sum_comm]
    simp_rw [mul_sum]
  have hkey : keyErr G n * Nc
      = ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * Mpart (σ : Fin n → G)
        - ∑ σ : Fin n ≃ G, Mpart (σ : Fin n → G) ^ 2 := by
    rw [sum_N_mul_Mpart, hM2]
    unfold keyErr
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have hc0 : (Fintype.card (Fin n ≃ G) : ℝ) ≠ 0 := hord.ne'
    simp only [Nc]
    field_simp
  rw [sum_B_sq hn, hVc]
  have hsq : ∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ) - cN n) ^ 2
      = ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2
        - 2 * cN n * ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) + Nc * cN n ^ 2 := by
    have : ∀ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ) - cN n) ^ 2
        = (Ndist (σ : Fin n → G) : ℝ) ^ 2 - 2 * cN n * (Ndist (σ : Fin n → G) : ℝ) + cN n ^ 2 := by
      intro σ; ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [hsq]
  have hk : keyErr G n = (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * Mpart (σ : Fin n → G)
        - ∑ σ : Fin n ≃ G, Mpart (σ : Fin n → G) ^ 2) / Nc := by
    rw [← hkey]; field_simp
  rw [hk, hM2]
  field_simp
  ring

end CLT
end LevConjecture
