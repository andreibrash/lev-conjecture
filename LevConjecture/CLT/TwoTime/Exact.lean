import LevConjecture.CLT.Statement

/-!
# Two-time estimate, part 1: exact reductions of `KeyHyp`

* `keyErr_eq`: `keyErr = -Σ_i w_i Θ_i` with `Θ_i = E[Z inc_i] + w_i E[π(1-π)]`, `Z = n - N` (unvisited values).
* `abs_mean_N_inc_le`: the tail bound `|E[N inc_i]| ≤ n - i`.
* `sum_Z_inc_swap`: `Σ_σ Z (ξ - π) = (1/r) Σ_{j ≥ i} Σ_σ ξ (Z - Z ∘ τ_j)` (swap identity).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The number of unvisited values. -/
noncomputable def Zc (σ : Fin n → G) : ℝ := (n : ℝ) - Ndist σ

theorem sum_inc_zero (i : ℕ) (hi : i < n) :
    ∑ σ : Fin n ≃ G, inc (σ : Fin n → G) i = 0 := by
  unfold inc; exact sum_inc i hi

theorem keyErr_eq (e : Fin n ≃ G) :
    keyErr G n = -∑ i ∈ range n, w n (i + 1) *
      ((∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
        + w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
          / Fintype.card (Fin n ≃ G)) := by
  unfold keyErr
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  have hin := mem_range.mp hi
  have hN : ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i
      = -∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i := by
    have h0 := sum_inc_zero (G := G) i hin
    unfold Zc
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, h0]; ring
  rw [hN]; ring

theorem card_V_le_add (σ : Fin n → G) (i m : ℕ) : (V σ (i + m)).card ≤ (V σ i).card + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, V_succ]
    exact (card_insert_le _ _).trans (by omega)

theorem card_V_mono (σ : Fin n → G) (i m : ℕ) : (V σ i).card ≤ (V σ (i + m)).card := by
  apply card_le_card
  intro x hx
  unfold V at hx ⊢
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a, mem_range.mpr (by have := mem_range.mp ha; omega), rfl⟩

/-- `|E[N inc_i]| ≤ n - i`: only the future can correlate with the innovation at time `i+1`. -/
theorem abs_mean_N_inc_le (e : Fin n ≃ G) (i : ℕ) (hi : i < n) :
    |(∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)|
      ≤ (n : ℝ) - i := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have horth := martingale_orth (G := G) i hi (fun σ => ((V (σ : Fin n → G) i).card : ℝ))
    (fun σ τ h => by
      congr 2
      unfold V
      refine image_congr (fun a ha => ?_)
      have ha' := mem_range.mp ha
      unfold S
      exact sum_congr rfl (fun q hq => h q (by have := (mem_filter.mp hq).2; omega)))
  have hsplit : ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i
      = ∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ) - (V (σ : Fin n → G) i).card)
          * inc (σ : Fin n → G) i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib]
    unfold inc
    rw [horth, sub_zero]
  rw [hsplit, abs_div, abs_of_pos hord, div_le_iff₀ hord]
  calc |∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ) - (V (σ : Fin n → G) i).card) * inc (σ : Fin n → G) i|
      ≤ ∑ σ : Fin n ≃ G, |((Ndist (σ : Fin n → G) : ℝ) - (V (σ : Fin n → G) i).card) * inc (σ : Fin n → G) i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin n ≃ G, ((n : ℝ) - i) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        have h1 := card_V_le_add (σ : Fin n → G) i (n - i)
        have h2 := card_V_mono (σ : Fin n → G) i (n - i)
        rw [show i + (n - i) = n by omega, card_V_eq_Ndist] at h1 h2
        have h1' : ((Ndist (σ : Fin n → G) : ℕ) : ℝ) ≤ ((V (σ : Fin n → G) i).card : ℝ) + (n - i : ℕ) := by
          exact_mod_cast h1
        have h2' : ((V (σ : Fin n → G) i).card : ℝ) ≤ (Ndist (σ : Fin n → G) : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_sub hi.le] at h1'
        have habs : |(Ndist (σ : Fin n → G) : ℝ) - (V (σ : Fin n → G) i).card| ≤ (n : ℝ) - i := by
          rw [abs_le]; constructor <;> linarith
        calc |(Ndist (σ : Fin n → G) : ℝ) - (V (σ : Fin n → G) i).card| * |inc (σ : Fin n → G) i|
            ≤ ((n : ℝ) - i) * 1 := mul_le_mul habs (abs_inc_le _ i hi) (abs_nonneg _)
                (by have : (i : ℝ) ≤ n := by exact_mod_cast hi.le
                    linarith)
          _ = (n : ℝ) - i := mul_one _
    _ = ((n : ℝ) - i) * Fintype.card (Fin n ≃ G) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **Swap identity for `Z`.** -/
theorem sum_Z_inc_swap (i : ℕ) (hi : i < n) :
    ∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i
      = (∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
          xi (σ : Fin n → G) (i + 1) * (Zc (σ : Fin n → G)
            - Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G)))
        / ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) := by
  have hr : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    push_cast at this ⊢; linarith
  have hcard : ((univ.filter (fun j : Fin n => i ≤ j.val)).card : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by
    rw [show univ.filter (fun j : Fin n => i ≤ j.val) = Finset.Ici ⟨i, hi⟩ by
      ext j; simp [Fin.le_def], Fin.card_Ici, Nat.cast_sub hi.le]
    push_cast; ring
  have hpi := sum_piK_mul (G := G) i hi (fun σ => Zc (σ : Fin n → G))
  have hmove : ∀ j : Fin n, ∑ σ : Fin n ≃ G,
      xi (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (i + 1) * Zc (σ : Fin n → G)
      = ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1)
          * Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G) := by
    intro j
    rw [← sum_swap ⟨i, hi⟩ j (fun σ => xi (σ : Fin n → G) (i + 1)
      * Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G))]
    refine sum_congr rfl (fun σ _ => ?_)
    have hinv : (Equiv.swap (⟨i, hi⟩ : Fin n) j).trans ((Equiv.swap ⟨i, hi⟩ j).trans σ) = σ := by
      refine Equiv.ext (fun q => ?_)
      simp only [Equiv.trans_apply, Equiv.swap_apply_self]
    rw [hinv]
  have h1 : ∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i
      = ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * Zc (σ : Fin n → G)
        - ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * Zc (σ : Fin n → G) := by
    unfold inc; rw [← sum_sub_distrib]; exact sum_congr rfl (fun σ _ => by ring)
  have h2 : ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * Zc (σ : Fin n → G)
      = (∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1)
          * Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G))
        / ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) := by
    rw [hpi]; simp_rw [hmove]
  have h3 : ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
      xi (σ : Fin n → G) (i + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G))
      = ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)
          * ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * Zc (σ : Fin n → G)
        - ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
          xi (σ : Fin n → G) (i + 1) * Zc (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G) := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [sum_const, nsmul_eq_mul, hcard]
  rw [h1, h2, h3]
  field_simp

end CLT
end LevConjecture
