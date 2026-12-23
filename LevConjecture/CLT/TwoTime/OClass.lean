import LevConjecture.CLT.TwoTime.OIdentity

/-!
# Two-time estimate, part 22: the O-class probabilities

For an O-configuration (`A1 ∩ A2 ≠ ∅`, `κ ∈ A2`) the straddle term is the pure collision probability of
`A1 ∪ A2` (`dO_eq`). Collision probabilities are `n^(1−|B|)` up to a tiny error for spread `B`
(`Pcoll_spread`) and at most `2^|B| n^(1−|B|)` always (`Pcoll_crude`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Collision probability of a set of times. -/
noncomputable def Pcoll (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (B : Finset (Fin n)) : ℝ :=
  ((univ.filter (fun σ : Fin n ≃ G => ∀ s ∈ B, ∀ t ∈ B, psum (σ : Fin n → G) s = psum (σ : Fin n → G) t)).card : ℝ)
    / Fintype.card (Fin n ≃ G)

theorem Pcoll_nonneg (B : Finset (Fin n)) : 0 ≤ Pcoll G B := by unfold Pcoll; positivity

/-- O-class straddle term. -/
theorem dO_eq (κ j : Fin n) (hκj : κ < j) (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ)
    (hov : (A1 ∩ A2).Nonempty) (hκ2 : κ ∈ A2) :
    (∑ σ : Fin n ≃ G, (Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
        - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2))
        / Fintype.card (Fin n ≃ G) = Pcoll G (A1 ∪ A2) := by
  have hA2 : A2.Nonempty := ⟨κ, hκ2⟩
  have hiff : ∀ σ : Fin n ≃ G, ((∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2) ↔ (∀ s ∈ A1 ∪ A2, ∀ t ∈ A1 ∪ A2,
          psum (σ : Fin n → G) s = psum (σ : Fin n → G) t) := by
    intro σ
    constructor
    · rintro ⟨h1, h2⟩
      have hall : ∀ s ∈ A1 ∪ A2, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ := by
        intro s hs
        rcases mem_union.mp hs with h | h
        · exact h1 s h
        · exact h2 s h κ hκ2
      intro s hs t ht
      rw [hall s hs, hall t ht]
    · intro h
      exact ⟨fun s hs => h s (mem_union_left _ hs) κ (mem_union_right _ hκ2),
        fun s hs t ht => h s (mem_union_right _ hs) t (mem_union_right _ ht)⟩
  rw [sum_sub_distrib, sum_Wt_swap κ j hκj A1 A2 hA1, sum_Wt_self κ A1 A2 hA2]
  have hz : ∑ σ : Fin n ≃ G, WtG (σ : Fin n → G) κ j A1 A2 = 0 := by
    obtain ⟨s, hs⟩ := hov
    rw [mem_inter] at hs
    exact sum_eq_zero (fun σ _ => WtG_O_zero σ κ j (ne_of_lt hκj) A1 A2 s hs.1 hs.2 hκ2)
  rw [hz, sub_zero]
  unfold Pcoll
  have hev : univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2)
      = univ.filter (fun σ : Fin n ≃ G => ∀ s ∈ A1 ∪ A2, ∀ t ∈ A1 ∪ A2,
          psum (σ : Fin n → G) s = psum (σ : Fin n → G) t) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact hiff σ
  rw [hev]

theorem Pcoll_eq_ratio (e : Fin n ≃ G) {k : ℕ} (B : Finset (Fin n)) (hB : B.card = k + 1) :
    Pcoll G B = (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf (Llab (k := k) B))).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 1) (typeOf (Llab (k := k) B)) := collision_prob e B hB

/-- Spread sets: collision probability is `n^(1−|B|)` up to a tiny error. -/
theorem Pcoll_spread (e : Fin n ≃ G) (hn0 : 0 < n) {k L : ℕ} (B : Finset (Fin n)) (hB : B.card = k + 2)
    (hs : Spread B L) :
    |Pcoll G B - 1 / (n : ℝ) ^ (k + 1)| ≤ ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) := by
  have hcard : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  rw [Pcoll_eq_ratio e B hB]
  exact collision_spread hn0 hcard e B hB hs

/-- Crude collision bound. -/
theorem Pcoll_crude (e : Fin n ≃ G) {k Lp : ℕ} (B : Finset (Fin n)) (hB : B.card = k + 1)
    (hn : 4 * ((k + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    Pcoll G B ≤ 2 ^ (k + 1) / (n : ℝ) ^ k := by
  rw [Pcoll_eq_ratio e B hB]
  exact lemma3_paper e _ (typeOf_sum _) (Llab_classes_nonempty B hB) hn hL

def TO2 (κ : Fin n) (L : ℕ) : Finset (Finset (Fin n)) :=
  ((univ.filter (fun x : Fin n => x ≠ κ ∧ Close L κ x) ∪ Rbot L).image
    (fun x => ({κ, x} : Finset (Fin n)))).filter (fun t => t.card = 2)

def TO3 (κ : Fin n) (L : ℕ) : Finset (Finset (Fin n)) :=
  (((univ ×ˢ univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ Close L p.1 p.2)).image
    (fun p => ({κ, p.1, p.2} : Finset (Fin n)))).filter (fun t => t.card = 3)

/-- Pointwise O-class error for a union `U ∋ κ`. -/
theorem Pcoll_err (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ : Fin n) (L : ℕ) (hκL : L ≤ κ.val)
    (U : Finset (Fin n)) (hκU : κ ∈ U) (hU2 : 2 ≤ U.card)
    (hn : 4 * (U.card * (Lp + 1)) ≤ n) (hLp : 6 * (U.card : ℝ) * Real.log (n + 1) ≤ Lp) :
    |Pcoll G U - (n : ℝ) / (n : ℝ) ^ U.card|
      ≤ ((n : ℝ) + 1) ^ U.card * Real.exp (-(L : ℝ) / 2)
        + 2 ^ (U.card + 1) * ((n : ℝ) / (n : ℝ) ^ U.card)
          * (indP (∃ t ∈ TO2 κ L, t ⊆ U) + indP (∃ t ∈ TO3 κ L, t ⊆ U)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set u := U.card with hu
  have h2 := indP_nonneg (∃ t ∈ TO2 κ L, t ⊆ U)
  have h3 := indP_nonneg (∃ t ∈ TO3 κ L, t ⊆ U)
  have hnu : (n : ℝ) / (n : ℝ) ^ u = 1 / (n : ℝ) ^ (u - 1) := by
    rw [div_pow_sub hn0 1 u 1 (by omega), one_mul, pow_one]
  by_cases hsp : Spread U L
  · obtain ⟨k, hk⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
    have := Pcoll_spread (G := G) e hn0 U hk hsp
    rw [hnu, show u - 1 = k + 1 by omega, hk]
    have : (0 : ℝ) ≤ 2 ^ (k + 2 + 1) * (1 / (n : ℝ) ^ (k + 1))
        * (indP (∃ t ∈ TO2 κ L, t ⊆ U) + indP (∃ t ∈ TO3 κ L, t ⊆ U)) := by positivity
    linarith
  · -- non-spread: a pattern is present
    have hind : 1 ≤ indP (∃ t ∈ TO2 κ L, t ⊆ U) + indP (∃ t ∈ TO3 κ L, t ⊆ U) := by
      unfold Spread at hsp
      rw [not_and_or] at hsp
      push_neg at hsp
      have pair2 : ∀ x ∈ U, x ≠ κ → (Close L κ x ∨ x.val < L) → indP (∃ t ∈ TO2 κ L, t ⊆ U) = 1 := by
        intro x hx hxk hc
        refine indP_of _ ⟨{κ, x}, mem_filter.mpr ⟨mem_image.mpr ⟨x, ?_, rfl⟩, card_pair (Ne.symm hxk)⟩, ?_⟩
        · rcases hc with hc | hc
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxk, hc⟩)
          · exact mem_union_right _ (by simp only [Rbot, mem_filter, mem_univ, true_and]; exact hc)
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rcases hsp with ⟨a, ha, b, hb, hab, hlt⟩ | ⟨a, ha, hlt⟩
      · have hab' := Fin.lt_def.mp hab
        by_cases hak : a = κ
        · have := pair2 b hb (by intro h; rw [h, ← hak] at hab; exact lt_irrefl _ hab)
            (Or.inl (by unfold Close; have e := congrArg Fin.val hak; omega))
          linarith
        · by_cases hbk : b = κ
          · have := pair2 a ha hak (Or.inl (by unfold Close; have e := congrArg Fin.val hbk; omega))
            linarith
          · have hcard : ({κ, a, b} : Finset (Fin n)).card = 3 := by
              rw [card_insert_of_notMem (by simp [Ne.symm hak, Ne.symm hbk]), card_pair (ne_of_lt hab)]
            have : indP (∃ t ∈ TO3 κ L, t ⊆ U) = 1 := by
              refine indP_of _ ⟨{κ, a, b}, mem_filter.mpr ⟨mem_image.mpr ⟨(a, b),
                mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ne_of_lt hab,
                  by show Close L a b; unfold Close; omega⟩, rfl⟩, hcard⟩, ?_⟩
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            linarith
      · have hak : a ≠ κ := by intro h; rw [h] at hlt; omega
        have := pair2 a ha hak (Or.inr hlt)
        linarith
    have hcr : Pcoll G U ≤ 2 ^ u * ((n : ℝ) / (n : ℝ) ^ u) := by
      obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
      have := Pcoll_crude (G := G) e U hk (Lp := Lp) (by rw [← hk]; exact hn) (by
        have : ((k : ℝ) + 1) = u := by rw [hk]; push_cast; ring
        rw [this]; exact hLp)
      rw [hnu, show u - 1 = k by omega, hk]
      calc Pcoll G U ≤ 2 ^ (k + 1) / (n : ℝ) ^ k := this
        _ = 2 ^ (k + 1) * (1 / (n : ℝ) ^ k) := by ring
    have hP0 := Pcoll_nonneg (G := G) U
    have hq0 : 0 ≤ (n : ℝ) / (n : ℝ) ^ u := by positivity
    have habs : |Pcoll G U - (n : ℝ) / (n : ℝ) ^ u| ≤ 2 ^ (u + 1) * ((n : ℝ) / (n : ℝ) ^ u) := by
      rw [abs_le]; constructor
      · have : (1 : ℝ) ≤ 2 ^ (u + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      · rw [pow_succ]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) u]
    have hsp0 : 0 ≤ ((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2) := by positivity
    have : 2 ^ (u + 1) * ((n : ℝ) / (n : ℝ) ^ u)
        ≤ 2 ^ (u + 1) * ((n : ℝ) / (n : ℝ) ^ u) * (indP (∃ t ∈ TO2 κ L, t ⊆ U) + indP (∃ t ∈ TO3 κ L, t ⊆ U)) :=
      le_mul_of_one_le_right (by positivity) hind
    linarith

end CLT
end LevConjecture
