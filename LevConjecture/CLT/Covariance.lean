import LevConjecture.CLT.Decomposition

/-!
# CLT, part 2: covariance identities (exact, finite)

* `martingale_orth'`: the martingale property for any `f` invariant under the transpositions `(m j)`,
  `j ≥ m` (this covers `piK`, `xi` and `U` at earlier times).
* `sum_Mpart`: `E M = 0`.
* `sum_inc_mul_inc`: increments of `M` are orthogonal.
* `sum_Mpart_sq`: `E M² = ∑ w_k² E[piK_k (1 - piK_k)]`.
* `sum_piK_mul`: the swap identity `E[piK_k X] = (1/r) ∑_{j ≥ k-1} E[xi_k(σ∘(k-1 j)) X]`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {n : ℕ}

/-- The martingale property, for `f` invariant under the transpositions `(m j)`, `j ≥ m`. -/
theorem martingale_orth' (m : ℕ) (hm : m < n) (f : (Fin n ≃ G) → ℝ)
    (hf : ∀ (σ : Fin n ≃ G) (j : Fin n), m ≤ j.val → f ((Equiv.swap ⟨m, hm⟩ j).trans σ) = f σ) :
    ∑ σ : Fin n ≃ G, f σ * (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1)) = 0 := by
  set T := univ.filter (fun j : Fin n => m ≤ j.val) with hT
  have hr : (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have hj_sum : ∀ j ∈ T, ∑ σ : Fin n ≃ G,
      f σ * xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1)
      = ∑ σ : Fin n ≃ G, f σ * xi (σ : Fin n → G) (m + 1) := by
    intro j hj
    rw [← sum_swap ⟨m, hm⟩ j (fun σ => f σ * xi (σ : Fin n → G) (m + 1))]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [hf σ j (mem_filter.mp hj).2]
  have key : ∑ σ : Fin n ≃ G, f σ * piK (σ : Fin n → G) (m + 1)
      = ∑ σ : Fin n ≃ G, f σ * xi (σ : Fin n → G) (m + 1) := by
    have e1 : ∀ σ : Fin n ≃ G, f σ * piK (σ : Fin n → G) (m + 1)
        = (∑ j ∈ T, f σ * xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1))
          / ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
      intro σ
      rw [piK_eq_avg_swap σ m hm, mul_div_assoc', mul_sum]
    simp_rw [e1]
    rw [← sum_div, sum_comm, sum_congr rfl hj_sum, sum_const, nsmul_eq_mul, hT, card_tail_real m hm]
    field_simp
  simp_rw [mul_sub, sum_sub_distrib, key, sub_self]

/-! ### Invariance of earlier quantities under late transpositions -/

/-- A transposition of two positions `≥ i` preserves `xi_i`. -/
theorem xi_swap_inv (σ : Fin n ≃ G) (a b : Fin n) (i : ℕ) (ha : i ≤ a.val) (hb : i ≤ b.val) :
    xi (((Equiv.swap a b).trans σ : Fin n ≃ G) : Fin n → G) i = xi (σ : Fin n → G) i := by
  unfold xi
  rw [S_swap_of_le σ a b i ha hb, V_swap_of_le σ a b (i - 1) (by omega) (by omega)]

/-- A transposition of two positions `≥ i` preserves `U_i`. -/
theorem U_swap_inv (σ : Fin n ≃ G) (a b : Fin n) (i : ℕ) (ha : i ≤ a.val) (hb : i ≤ b.val) :
    U (((Equiv.swap a b).trans σ : Fin n ≃ G) : Fin n → G) i = U (σ : Fin n → G) i := by
  unfold U
  rw [V_swap_of_le σ a b i ha hb]

/-- A transposition of two positions `≥ i` preserves `piK_{i+1}`: it permutes the positions `≥ i`. -/
theorem piK_swap_inv (σ : Fin n ≃ G) (a b : Fin n) (i : ℕ) (ha : i ≤ a.val) (hb : i ≤ b.val) :
    piK (((Equiv.swap a b).trans σ : Fin n ≃ G) : Fin n → G) (i + 1) = piK (σ : Fin n → G) (i + 1) := by
  unfold piK
  simp only [Nat.add_sub_cancel]
  rw [S_swap_of_le σ a b i ha hb, V_swap_of_le σ a b i ha hb]
  congr 2
  refine card_bij (fun j _ => Equiv.swap a b j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne j a with h | h
      · subst h; simp [Equiv.swap_apply_left]; exact hb
      · rcases eq_or_ne j b with h' | h'
        · subst h'; simp [Equiv.swap_apply_right]; exact ha
        · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hj.1
    · simpa [Equiv.swap_apply_self] using hj.2
  · intro j₁ _ j₂ _ h
    exact (Equiv.swap a b).injective h
  · intro j hj
    refine ⟨Equiv.swap a b j, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne j a with h | h
      · subst h; simp [Equiv.swap_apply_left]; exact hb
      · rcases eq_or_ne j b with h' | h'
        · subst h'; simp [Equiv.swap_apply_right]; exact ha
        · rw [Equiv.swap_apply_of_ne_of_ne h h']; exact hj.1
    · simpa using hj.2

/-! ### Consequences -/

/-- `E[xi_{m+1} - piK_{m+1}] = 0`. -/
theorem sum_inc (m : ℕ) (hm : m < n) :
    ∑ σ : Fin n ≃ G, (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1)) = 0 := by
  have := martingale_orth' (G := G) m hm (fun _ => 1) (fun _ _ _ => rfl)
  simpa using this

/-- `E M = 0`. -/
theorem sum_Mpart : ∑ σ : Fin n ≃ G, Mpart (σ : Fin n → G) = 0 := by
  unfold Mpart
  rw [sum_comm]
  refine sum_eq_zero (fun i hi => ?_)
  rw [← mul_sum, sum_inc i (mem_range.mp hi), mul_zero]

/-- Increments of `M` at different times are orthogonal. -/
theorem sum_inc_mul_inc (i j : ℕ) (hij : i < j) (hj : j < n) :
    ∑ σ : Fin n ≃ G, (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
      * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1)) = 0 := by
  refine martingale_orth' j hj _ (fun σ b hb => ?_)
  rw [xi_swap_inv σ _ b (i + 1) (by simp; omega) (by omega),
    piK_swap_inv σ _ b i (by simp; omega) (by omega)]

/-- `E[xi_{m+1} piK_{m+1}] = E[piK_{m+1}²]`. -/
theorem sum_xi_mul_piK (m : ℕ) (hm : m < n) :
    ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (m + 1) * piK (σ : Fin n → G) (m + 1)
      = ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (m + 1) ^ 2 := by
  have h := martingale_orth' m hm (fun σ => piK (σ : Fin n → G) (m + 1))
    (fun σ b hb => piK_swap_inv σ _ b m (le_refl _) hb)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [← h]
  refine sum_congr rfl (fun σ _ => ?_)
  ring

theorem xi_sq (σ : Fin n → G) (k : ℕ) : xi σ k ^ 2 = xi σ k := by
  unfold xi; split_ifs <;> norm_num

/-- `E[(xi - piK)²] = E[piK (1 - piK)]`. -/
theorem sum_inc_sq (m : ℕ) (hm : m < n) :
    ∑ σ : Fin n ≃ G, (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1)) ^ 2
      = ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (m + 1) * (1 - piK (σ : Fin n → G) (m + 1)) := by
  have h1 := sum_inc (G := G) m hm
  have h2 := sum_xi_mul_piK (G := G) m hm
  have e : ∀ σ : Fin n ≃ G, (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1)) ^ 2
      = (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1))
        - 2 * (xi (σ : Fin n → G) (m + 1) * piK (σ : Fin n → G) (m + 1))
        + piK (σ : Fin n → G) (m + 1) ^ 2 + piK (σ : Fin n → G) (m + 1)
        - piK (σ : Fin n → G) (m + 1) * (1 - piK (σ : Fin n → G) (m + 1)) * 0
        - piK (σ : Fin n → G) (m + 1) ^ 2 * 0 := by
    intro σ
    have := xi_sq (σ : Fin n → G) (m + 1)
    nlinarith [this]
  have e2 : ∀ σ : Fin n ≃ G, piK (σ : Fin n → G) (m + 1) * (1 - piK (σ : Fin n → G) (m + 1))
      = piK (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1) ^ 2 := fun σ => by ring
  simp_rw [e, e2]
  simp only [mul_zero, sub_zero, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
  ring

/-- **Variance of `M`**: `E M² = ∑_k w_k² E[piK_k (1 - piK_k)]`. -/
theorem sum_Mpart_sq :
    ∑ σ : Fin n ≃ G, Mpart (σ : Fin n → G) ^ 2
      = ∑ i ∈ range n, w n (i + 1) ^ 2 *
          ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) := by
  unfold Mpart
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  have hcross : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j →
      ∑ σ : Fin n ≃ G, w n (i + 1) * (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
        * (w n (j + 1) * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1))) = 0 := by
    intro i hi j hj hne
    have e : ∀ σ : Fin n ≃ G,
        w n (i + 1) * (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
          * (w n (j + 1) * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1)))
        = w n (i + 1) * w n (j + 1) * ((xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
          * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1))) := fun σ => by ring
    simp_rw [e, ← mul_sum]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [sum_inc_mul_inc i j h (mem_range.mp hj), mul_zero]
    · have := sum_inc_mul_inc (G := G) j i h (mem_range.mp hi)
      rw [← mul_zero (w n (i + 1) * w n (j + 1)), ← this]
      congr 1
      refine sum_congr rfl (fun σ _ => ?_)
      ring
  refine sum_congr rfl (fun i hi => ?_)
  rw [sum_comm]
  rw [sum_eq_single_of_mem i hi (fun j hj hne => hcross i hi j hj (Ne.symm hne))]
  rw [← sum_inc_sq i (mem_range.mp hi), mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  ring

/-- **Swap identity** (Lemma 12, ghost form): for any `X`,
`E[piK_{m+1} X] = (1/r) ∑_{j ≥ m} E[xi_{m+1}(σ∘(m j)) X]`. -/
theorem sum_piK_mul (m : ℕ) (hm : m < n) (X : (Fin n ≃ G) → ℝ) :
    ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (m + 1) * X σ
      = (∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.val), ∑ σ : Fin n ≃ G,
          xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1) * X σ)
        / ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
  simp_rw [piK_eq_avg_swap _ m hm, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]

end CLT
end LevConjecture
