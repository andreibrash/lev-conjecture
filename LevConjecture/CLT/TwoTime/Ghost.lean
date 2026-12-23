import LevConjecture.CLT.TwoTime.Symmetry
import LevConjecture.CLT.TwoTime.Straddle

/-!
# Two-time estimate, part 7: transporting the swapped term to the ghost event

`Σ_σ T(σ, A1) · C(τσ, A2) = Σ_σ Gh(σ, A1) · C(σ, A2)` where `τ = swap κ j` and
`Gh(σ, A1)`: `psum σ s = psum σ κ + (σ j − σ κ)` for `s ∈ A1` (`A1` lies before `κ`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The ghost weight. -/
noncomputable def WtG (σ : Fin n → G) (κ j : Fin n) (A1 A2 : Finset (Fin n)) : ℝ :=
  (if ∀ s ∈ A1, psum σ s = psum σ κ + (σ j - σ κ) then (1 : ℝ) else 0)
    * (if A2 = ∅ then (n : ℝ) else (if Ccon σ A2 then 1 else 0))

/-- Left composition with a fixed permutation, as an equivalence of orderings. -/
def preSwap (κ j : Fin n) : (Fin n ≃ G) ≃ (Fin n ≃ G) where
  toFun σ := (Equiv.swap κ j).trans σ
  invFun σ := (Equiv.swap κ j).trans σ
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

theorem sum_Wt_swap (κ j : Fin n) (hκj : κ < j) (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) :
    ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2
      = ∑ σ : Fin n ≃ G, WtG (σ : Fin n → G) κ j A1 A2 := by
  rw [← (preSwap (G := G) κ j).sum_comp]
  refine sum_congr rfl (fun σ _ => ?_)
  have hinv : (Equiv.swap κ j).trans ((preSwap (G := G) κ j) σ) = σ := by
    ext x; simp [preSwap]
  unfold Wt WtG
  rw [hinv]
  congr 1
  have hps : ∀ t, psum (((preSwap (G := G) κ j) σ : Fin n ≃ G) : Fin n → G) t
      = psum (σ : Fin n → G) t + (if κ ≤ t ∧ t < j then σ j - σ κ else 0) := by
    intro t; exact psum_swap σ κ j t hκj
  have hκ : psum (((preSwap (G := G) κ j) σ : Fin n ≃ G) : Fin n → G) κ
      = psum (σ : Fin n → G) κ + (σ j - σ κ) := by
    rw [hps, if_pos ⟨le_refl _, hκj⟩]
  have hs : ∀ s ∈ A1, psum (((preSwap (G := G) κ j) σ : Fin n ≃ G) : Fin n → G) s
      = psum (σ : Fin n → G) s := by
    intro s hs
    have : s < κ := by
      have := hA1 hs; unfold before at this; simpa using this
    rw [hps, if_neg (by intro h; exact absurd h.1 (not_le.mpr this)), add_zero]
  have hiff : (∀ s ∈ A1, psum (((preSwap (G := G) κ j) σ : Fin n ≃ G) : Fin n → G) s
      = psum (((preSwap (G := G) κ j) σ : Fin n ≃ G) : Fin n → G) κ)
      ↔ (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + (σ j - σ κ)) := by
    constructor
    · intro h s hs'; rw [← hs s hs', h s hs', hκ]
    · intro h s hs'; rw [hs s hs', h s hs', hκ]
  by_cases h : ∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + (σ j - σ κ)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

end CLT
end LevConjecture
