import LevConjecture.CLT.TwoTime.Bonferroni

/-!
# Two-time estimate, part 3: the transposition and the exact cancellations

`τ = (κ j)` with `κ < j` adds `δ = σ j - σ κ` to the partial sums at times in the window `W = [κ, j)` and fixes
the others (`psum_swap`). Hence a configuration contributes to `Γ_j = Σ_σ ξ (Z - Z ∘ τ)` only if its set `A₂`
straddles the window (`Wt_sub_eq_zero`); in particular the configurations with `A₂ = ∅` cancel.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem psum_swap (σ : Fin n ≃ G) (κ j t : Fin n) (hκj : κ < j) :
    psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) t
      = psum (σ : Fin n → G) t + (if κ ≤ t ∧ t < j then σ j - σ κ else 0) := by
  unfold psum
  simp only [Equiv.coe_trans, Function.comp_apply]
  set S := univ.filter (fun q : Fin n => q ≤ t)
  have hne : κ ≠ j := ne_of_lt hκj
  by_cases h1 : t < κ
  · rw [if_neg (by intro h; exact absurd h.1 (not_le.mpr h1))]
    rw [add_zero]
    refine sum_congr rfl (fun q hq => ?_)
    have hq' : q ≤ t := (mem_filter.mp hq).2
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt (lt_of_le_of_lt hq' h1))
      (ne_of_lt (lt_of_le_of_lt hq' (lt_trans h1 hκj)))]
  · push Not at h1
    have hκS : κ ∈ S := mem_filter.mpr ⟨mem_univ _, h1⟩
    by_cases h2 : t < j
    · rw [if_pos ⟨h1, h2⟩]
      have hjS : j ∉ S := by simp [S]; exact h2
      rw [← add_sum_erase _ _ hκS, ← add_sum_erase S (fun q => σ q) hκS, Equiv.swap_apply_left]
      have : ∑ q ∈ S.erase κ, σ (Equiv.swap κ j q) = ∑ q ∈ S.erase κ, σ q := by
        refine sum_congr rfl (fun q hq => ?_)
        have hqκ := ne_of_mem_erase hq
        have hqj : q ≠ j := fun h => hjS (h ▸ mem_of_mem_erase hq)
        rw [Equiv.swap_apply_of_ne_of_ne hqκ hqj]
      rw [this]; abel
    · push Not at h2
      rw [if_neg (by intro h; exact absurd h.2 (not_lt.mpr h2)), add_zero]
      have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, h2⟩
      refine Equiv.Perm.sum_comp (Equiv.swap κ j) S (fun q => σ q) (fun x hx => ?_)
      have := Equiv.swap_apply_ne_self_iff.mp hx
      rcases this.2 with rfl | rfl
      · exact hκS
      · exact hjS

/-- The window `[κ, j)`. -/
def win (κ j : Fin n) : Finset (Fin n) := univ.filter (fun t => κ ≤ t ∧ t < j)

/-- `A` meets both the window and its complement. -/
def straddles (κ j : Fin n) (A : Finset (Fin n)) : Prop := (A ∩ win κ j).Nonempty ∧ (A \ win κ j).Nonempty

instance (κ j : Fin n) (A : Finset (Fin n)) : Decidable (straddles κ j A) := by
  unfold straddles; infer_instance

theorem Ccon_swap_of_not_straddles (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (A : Finset (Fin n))
    (h : ¬ straddles κ j A) :
    Ccon (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) A ↔ Ccon (σ : Fin n → G) A := by
  unfold straddles at h
  rw [not_and_or] at h
  unfold Ccon
  simp_rw [psum_swap σ κ j _ hκj]
  rcases h with h | h
  · -- `A` misses the window
    have hA : ∀ t ∈ A, ¬ (κ ≤ t ∧ t < j) := by
      intro t ht hw
      exact h ⟨t, mem_inter.mpr ⟨ht, mem_filter.mpr ⟨mem_univ _, hw⟩⟩⟩
    constructor
    · intro H s hs t ht
      have := H s hs t ht
      rwa [if_neg (hA s hs), if_neg (hA t ht), add_zero, add_zero] at this
    · intro H s hs t ht
      rw [if_neg (hA s hs), if_neg (hA t ht), add_zero, add_zero]
      exact H s hs t ht
  · -- `A` lies in the window
    have hA : ∀ t ∈ A, κ ≤ t ∧ t < j := by
      intro t ht
      by_contra hw
      exact h ⟨t, mem_sdiff.mpr ⟨ht, fun hm => hw (mem_filter.mp hm).2⟩⟩
    constructor
    · intro H s hs t ht
      have := H s hs t ht
      rw [if_pos (hA s hs), if_pos (hA t ht)] at this
      exact add_right_cancel this
    · intro H s hs t ht
      rw [if_pos (hA s hs), if_pos (hA t ht), H s hs t ht]

theorem Wt_sub_eq_zero (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (A1 A2 : Finset (Fin n))
    (h : ¬ straddles κ j A2) :
    Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
      - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2 = 0 := by
  unfold Wt
  rw [sub_eq_zero]
  congr 1
  by_cases hA : A2 = ∅
  · simp [hA]
  · rw [if_neg hA, if_neg hA]
    have := Ccon_swap_of_not_straddles σ κ j hκj A2 h
    by_cases hc : Ccon (σ : Fin n → G) A2
    · rw [if_pos hc, if_pos (this.mpr hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (this.mp h'))]

/-- The straddling part of the configuration sums. -/
noncomputable def stradSum (κ j : Fin n) (a : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard p.1,
    ∑ A2 ∈ ((univ : Finset (Fin n)).powersetCard p.2).filter (fun A => straddles κ j A),
      ∑ σ : Fin n ≃ G, (Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
        - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2)

theorem sum_cfgSum_sub (κ j : Fin n) (hκj : κ < j) (a : ℕ) :
    ∑ σ : Fin n ≃ G, (cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a
      - cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a)
      = stradSum (G := G) κ j a := by
  unfold cfgSum stradSum
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A1 _ => ?_)
  rw [sum_comm, sum_filter]
  refine sum_congr rfl (fun A2 _ => ?_)
  split_ifs with h
  · rfl
  · exact sum_eq_zero (fun σ _ => Wt_sub_eq_zero σ κ j hκj A1 A2 h)

/-- **Expansion of `Γ_j`.** Only straddling configurations remain. -/
theorem Gamma_expand (e : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (R : ℕ) :
    |∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))
      - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSum (G := G) κ j a|
      ≤ ∑ σ : Fin n ≃ G, (cfgSum (σ : Fin n → G) (σ : Fin n → G) κ (R + 1)
          + cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ (R + 1)) := by
  have hexp : ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSum (G := G) κ j a
      = ∑ σ : Fin n ≃ G, (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a
        - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a) := by
    simp_rw [← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_sum, sum_cfgSum_sub κ j hκj a]
  rw [hexp, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => ?_))
  have h1 := pointwise_cfg e (σ : Fin n → G) (σ : Fin n → G) κ R
  have h2 := pointwise_cfg e (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ R
  have : xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))
      - (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a
        - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a)
      = (xi (σ : Fin n → G) (κ.val + 1) * Zc (σ : Fin n → G)
          - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a)
        - (xi (σ : Fin n → G) (κ.val + 1) * Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G)
          - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
            * cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a) := by ring
  rw [this]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end CLT
end LevConjecture
