import LevConjecture.CLT.TwoTime.Exact

/-!
# Two-time estimate, part 2: Bonferroni over configurations for `E[ξ_k Z]`

For orderings (as functions) `ρ₁, ρ₂` and the time `κ` (psum index of `S_k`):
`ξ(ρ₁) · Z(ρ₂) = Σ_g 1[H₁(ρ₁) + H₂(ρ₂, g) = 0]`, expanded by Bonferroni and Vandermonde into configurations
`(A₁, A₂)`: `A₁ ⊆ [0, κ)` with `psum ρ₁ s = psum ρ₁ κ`, and `A₂` a set of times on which `ρ₂`'s partial sums are
constant (weight `n` when `A₂ = ∅`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Times before `κ` whose partial sum equals `psum κ`. -/
def hit1 (ρ : Fin n → G) (κ : Fin n) : Finset (Fin n) :=
  (before κ).filter (fun t => psum ρ t = psum ρ κ)

theorem mem_V_lt_iff (ρ : Fin n → G) (κ : Fin n) (x : G) :
    x ∈ V ρ κ.val ↔ ∃ t : Fin n, t < κ ∧ psum ρ t = x := by
  unfold V
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_range] at ha
    exact ⟨⟨a, by omega⟩, by rw [Fin.lt_def]; simpa using ha, by rw [← S_succ_eq_psum]⟩
  · rintro ⟨t, ht, rfl⟩
    rw [Fin.lt_def] at ht
    exact ⟨t.val, mem_range.mpr ht, S_succ_eq_psum ρ t⟩

theorem xi_eq_ite (ρ : Fin n → G) (κ : Fin n) :
    xi ρ (κ.val + 1) = if (hit1 ρ κ).card = 0 then 1 else 0 := by
  unfold xi
  rw [Nat.add_sub_cancel, S_succ_eq_psum]
  have key : (∃ t : Fin n, t < κ ∧ psum ρ t = psum ρ κ) ↔ (hit1 ρ κ).card ≠ 0 := by
    rw [Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨t, ht, he⟩; exact ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, he⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨ht1, he⟩ := mem_filter.mp ht
      exact ⟨t, (mem_filter.mp ht1).2, he⟩
  by_cases hm : psum ρ κ ∈ V ρ κ.val
  · rw [if_pos hm, if_neg (key.mp ((mem_V_lt_iff ρ κ _).mp hm))]
  · rw [if_neg hm, if_pos (not_not.mp (fun h => hm ((mem_V_lt_iff ρ κ _).mpr (key.mpr h))))]

theorem Zc_eq_sum (e : Fin n ≃ G) (ρ : Fin n → G) :
    Zc ρ = ∑ g : G, (if Hcount ρ g = 0 then (1 : ℝ) else 0) := by
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  have h := Zfree_add_Ndist ρ
  rw [hcardG] at h
  unfold Zc
  rw [sum_boole]
  have : ((univ.filter (fun g => Hcount ρ g = 0)).card : ℝ) = Zfree ρ := rfl
  rw [this]
  have h' : ((Zfree ρ : ℕ) : ℝ) + (Ndist ρ : ℝ) = n := by exact_mod_cast h
  linarith

theorem choose_hit1 (ρ : Fin n → G) (κ : Fin n) (b : ℕ) :
    (((hit1 ρ κ).card.choose b : ℕ) : ℝ)
      = ∑ A1 ∈ (before κ).powersetCard b, (if ∀ s ∈ A1, psum ρ s = psum ρ κ then (1 : ℝ) else 0) := by
  rw [sum_boole, ← card_powersetCard]
  congr 2
  ext A
  simp only [mem_filter, mem_powersetCard, hit1]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs.trans (filter_subset _ _), hc⟩, fun s hs' => (mem_filter.mp (hs hs')).2⟩
  · rintro ⟨⟨hs, hc⟩, h⟩
    exact ⟨fun s hs' => mem_filter.mpr ⟨hs hs', h s hs'⟩, hc⟩

theorem choose_Hcount (ρ : Fin n → G) (g : G) (c : ℕ) :
    (((Hcount ρ g).choose c : ℕ) : ℝ)
      = ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard c, (if ∀ t ∈ A2, psum ρ t = g then (1 : ℝ) else 0) := by
  rw [sum_boole, Hcount, ← card_powersetCard]
  congr 2
  ext A
  simp only [mem_filter, mem_powersetCard, mem_univ, true_and, subset_univ]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨hc, fun t ht => (mem_filter.mp (hs ht)).2⟩
  · rintro ⟨hc, h⟩
    exact ⟨fun t ht => mem_filter.mpr ⟨mem_univ _, h t ht⟩, hc⟩

/-- Partial sums constant on `A`. -/
def Ccon (ρ : Fin n → G) (A : Finset (Fin n)) : Prop := ∀ s ∈ A, ∀ t ∈ A, psum ρ s = psum ρ t

instance (ρ : Fin n → G) (A : Finset (Fin n)) : Decidable (Ccon ρ A) := by unfold Ccon; infer_instance

theorem sum_g_const (e : Fin n ≃ G) (ρ : Fin n → G) (A : Finset (Fin n)) :
    ∑ g : G, (if ∀ t ∈ A, psum ρ t = g then (1 : ℝ) else 0)
      = if A = ∅ then (n : ℝ) else (if Ccon ρ A then 1 else 0) := by
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  by_cases hA : A = ∅
  · subst hA; simp [hcardG]
  · rw [if_neg hA]
    obtain ⟨t0, ht0⟩ := nonempty_iff_ne_empty.mpr hA
    rw [sum_boole]
    by_cases hc : Ccon ρ A
    · rw [if_pos hc]
      have : univ.filter (fun g : G => ∀ t ∈ A, psum ρ t = g) = {psum ρ t0} := by
        ext g
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h; exact (h t0 ht0).symm
        · rintro rfl t ht; exact hc t ht t0 ht0
      rw [this]; simp
    · rw [if_neg hc]
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro g _ h
      exact hc (fun s hs t ht => by rw [h s hs, h t ht])

/-- Weight of a configuration. -/
noncomputable def Wt (ρ1 ρ2 : Fin n → G) (κ : Fin n) (A1 A2 : Finset (Fin n)) : ℝ :=
  (if ∀ s ∈ A1, psum ρ1 s = psum ρ1 κ then (1 : ℝ) else 0)
    * (if A2 = ∅ then (n : ℝ) else (if Ccon ρ2 A2 then 1 else 0))

/-- Configuration sum of total size `a`. -/
noncomputable def cfgSum (ρ1 ρ2 : Fin n → G) (κ : Fin n) (a : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard p.1,
    ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard p.2, Wt ρ1 ρ2 κ A1 A2

theorem cfgSum_eq (e : Fin n ≃ G) (ρ1 ρ2 : Fin n → G) (κ : Fin n) (a : ℕ) :
    ∑ g : G, ((((hit1 ρ1 κ).card + Hcount ρ2 g).choose a : ℕ) : ℝ) = cfgSum ρ1 ρ2 κ a := by
  unfold cfgSum
  simp_rw [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, choose_hit1, choose_Hcount, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A1 _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A2 _ => ?_)
  unfold Wt
  rw [← mul_sum, sum_g_const e]

theorem card_add_eq_zero_ite (H1 H2 : ℕ) :
    ((if H1 = 0 then (1 : ℝ) else 0) * (if H2 = 0 then (1 : ℝ) else 0))
      = if H1 + H2 = 0 then (1 : ℝ) else 0 := by
  by_cases h1 : H1 = 0 <;> by_cases h2 : H2 = 0 <;> simp [h1, h2]

/-- **Pointwise Bonferroni over configurations.** -/
theorem pointwise_cfg (e : Fin n ≃ G) (ρ1 ρ2 : Fin n → G) (κ : Fin n) (R : ℕ) :
    |xi ρ1 (κ.val + 1) * Zc ρ2 - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSum ρ1 ρ2 κ a|
      ≤ cfgSum ρ1 ρ2 κ (R + 1) := by
  rw [xi_eq_ite, Zc_eq_sum e, mul_sum]
  simp_rw [card_add_eq_zero_ite]
  rw [← cfgSum_eq e]
  have hsw : ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSum ρ1 ρ2 κ a
      = ∑ g : G, ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * ((((hit1 ρ1 κ).card + Hcount ρ2 g).choose a : ℕ) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← cfgSum_eq e, mul_sum]
  rw [hsw, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun g _ => ?_))
  exact bonf_err _ R

end CLT
end LevConjecture
