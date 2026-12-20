import LevConjecture.Variance2

/-!
# The specification

This file contains everything a reader needs to check that the formal results say what the paper
claims: the definitions of the problem (orderings, partial sums, the number `N` of distinct partial
sums, its mean and variance) and the headline theorems. The proofs live in `Lemma1Full.lean`,
`Variance.lean` and `Variance2.lean`; each headline theorem here is a one-line consequence of a
result proved there, connected by `rfl` identities between these definitions and the internal ones.

* `lev_conjecture`, `lev_conjecture_tendsto`: `E(N)/n → 1 - 1/e` (Lev's conjecture).
* `main_theorem`: Theorem 1, `E(N) = n(1 - (1-1/n)^n) + O(log n)`.
* `second_order`: Theorem 2, the second-order term `(|G[2]| - 1)/(e(n-1))`.
* `variance`: Theorem 3, `Var(N) = V_occ(n) + O(log² n) = (e^{-1} - 2e^{-2}) n + O(log² n)`.
-/

open Finset

namespace LevConjecture

namespace Statement

/-- An ordering of `G`: a bijection from positions `0, …, n-1` onto the elements of `G`. -/
abbrev Ordering (G : Type*) [Fintype G] := Fin (Fintype.card G) ≃ G

/-- The `(k+1)`-st partial sum `σ 0 + ⋯ + σ k`; as `k` runs over `Fin n` these are the paper's
`S₁, …, Sₙ` (no empty sum). -/
def partialSum {G : Type*} [AddCommGroup G] [Fintype G] (σ : Ordering G)
    (k : Fin (Fintype.card G)) : G :=
  ∑ i ∈ univ.filter (fun i : Fin (Fintype.card G) => i ≤ k), σ i

/-- `N`: the number of distinct partial sums of the ordering `σ`. -/
def numDistinct {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (σ : Ordering G) : ℕ :=
  (univ.image (partialSum σ)).card

/-- `E(N)`: the average of `N` over all `n!` orderings. -/
noncomputable def expectedN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℝ :=
  (∑ σ : Ordering G, (numDistinct σ : ℝ)) / (Fintype.card (Ordering G) : ℝ)

/-- Link to the internal definition used in the proofs. -/
theorem expectedN_eq_EN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    expectedN G = EN G (Fintype.card G) := rfl

/-- **Lev's conjecture** (E(N) = (1 − 1/e + o(1))·n), uniformly over finite abelian groups. -/
theorem lev_conjecture :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      n₀ ≤ Fintype.card H →
        |expectedN H / Fintype.card H - (1 - Real.exp (-1))| < ε := by
  intro ε hε
  obtain ⟨n₀, h⟩ := LevConjecture.lev_conjecture ε hε
  exact ⟨n₀, fun H _ _ _ hn => by rw [expectedN_eq_EN]; exact h H hn⟩

/-- Equivalent limit form. -/
theorem lev_conjecture_tendsto (Gs : ℕ → Type) [∀ m, AddCommGroup (Gs m)]
    [∀ m, Fintype (Gs m)] [∀ m, DecidableEq (Gs m)]
    (hG : Filter.Tendsto (fun m => Fintype.card (Gs m)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => expectedN (Gs m) / Fintype.card (Gs m))
      Filter.atTop (nhds (1 - Real.exp (-1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, h⟩ := lev_conjecture ε hε
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hG n₀
  exact ⟨M, fun m hm => by rw [Real.dist_eq]; exact h (Gs m) (hM m hm)⟩

/-- The occupancy value `n(1 - (1-1/n)^n)`. -/
noncomputable def occupancy (n : ℕ) : ℝ := n * (1 - (1 - 1 / (n : ℝ)) ^ n)

/-- `t = |G[2]|`: the number of `x` with `x + x = 0` (including `0`). -/
def twoTorsionCard (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ :=
  (univ.filter (fun x : G => x + x = 0)).card

/-- **Theorem 1.** `E(N) = n(1 - (1-1/n)^n) + O(log n)`. -/
theorem main_theorem :
    ∃ C : ℝ, ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      |expectedN H - occupancy (Fintype.card H)| ≤ C * Real.log (Fintype.card H + 1) + C := by
  obtain ⟨C, hC⟩ := LevConjecture.main_theorem
  exact ⟨C, fun H _ _ _ => by rw [expectedN_eq_EN, occupancy]; exact hC H⟩

/-- **Theorem 2.** `E(N) = n(1-(1-1/n)^n) + (|G[2]| - 1)/(e(n-1)) + O(log² n / n)`. -/
theorem second_order :
    ∃ C : ℝ, ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H],
      2 ≤ Fintype.card H →
      |expectedN H - occupancy (Fintype.card H)
          - ((twoTorsionCard H : ℝ) - 1) / (Real.exp 1 * ((Fintype.card H : ℝ) - 1))|
        ≤ C * Real.log (Fintype.card H + 1) ^ 2 / Fintype.card H := by
  obtain ⟨C, hC⟩ := LevConjecture.second_order_thm
  exact ⟨C, fun H _ _ _ hn => by
    rw [expectedN_eq_EN, occupancy, show twoTorsionCard H = tcount H from rfl]; exact hC H hn⟩

/-- The variance of the number of distinct partial sums of a uniformly random ordering. -/
noncomputable def varianceN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℝ :=
  (∑ σ : Ordering G, (numDistinct σ : ℝ) ^ 2) / (Fintype.card (Ordering G) : ℝ) - expectedN G ^ 2

/-- Link to the internal definition used in the proofs. -/
theorem varianceN_eq_VarN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    varianceN G = VarN G (Fintype.card G) := rfl

/-- **Theorem 3.** `Var(N) = V_occ(n) + O(log² n) = (e^{-1} - 2e^{-2}) n + O(log² n)`. -/
theorem variance :
    ∃ C : ℝ, ∀ (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H], 2 ≤ Fintype.card H →
      |varianceN H - ((Fintype.card H : ℝ) * (1 - 1 / (Fintype.card H : ℝ)) ^ Fintype.card H
          + (Fintype.card H : ℝ) * ((Fintype.card H : ℝ) - 1)
              * (1 - 2 / (Fintype.card H : ℝ)) ^ Fintype.card H
          - (Fintype.card H : ℝ) ^ 2 * (1 - 1 / (Fintype.card H : ℝ)) ^ (2 * Fintype.card H))|
        ≤ C * Real.log (Fintype.card H + 1) ^ 2 ∧
      |varianceN H - (Real.exp (-1) - 2 * Real.exp (-2)) * Fintype.card H|
        ≤ C * Real.log (Fintype.card H + 1) ^ 2 := by
  obtain ⟨C, hC⟩ := variance_thm
  exact ⟨C, fun H _ _ _ hn => by rw [varianceN_eq_VarN]; exact hC H hn⟩

end Statement

end LevConjecture
