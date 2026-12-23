import LevConjecture.CLT.TwoTime.Families

/-!
# Two-time estimate, part 18: sharp per-configuration bounds and the leftover configurations
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem crude_to_rank (hn0 : 0 < n) (a r : ℕ) (hr : r ≤ a) (X : ℝ) (hX : X ≤ (n : ℝ) ^ (a - r)) :
    X * (2 ^ (a + 1) / (n : ℝ) ^ a) ≤ 2 ^ (a + 1) / (n : ℝ) ^ r := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  calc X * (2 ^ (a + 1) / (n : ℝ) ^ a) ≤ (n : ℝ) ^ (a - r) * (2 ^ (a + 1) / (n : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ = 2 ^ (a + 1) / (n : ℝ) ^ r := by
        have : (n : ℝ) ^ a = (n : ℝ) ^ (a - r) * (n : ℝ) ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
        rw [this]; field_simp

/-- Sharp time-event bound on any cut set containing `A1 ∪ A2 ∪ {κ}`. -/
theorem P1_sharp (e : Fin n ≃ G) (hn0 : 0 < n) {a Lp : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (κ : Fin n) (A1 A2 : Finset (Fin n)) (hκK : κ ∈ K) (hA1 : κ ∉ A1) (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K)
    (hA2 : A2.Nonempty)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G) ≤ 2 ^ (a + 1) / (n : ℝ) ^ rank1 κ A1 A2 := by
  have hne : K.Nonempty := ⟨κ, hκK⟩
  have hcr := prob_atoms_crude e (Llab (k := a) K) (Llab_classes_nonempty K hK) hn hL (H1set K κ A1 A2)
  refine hcr.trans (crude_to_rank hn0 a _ ?_ _ ?_)
  · -- rank ≤ a
    have hsub : A1 ∪ A2 ∪ {κ} ⊆ K := union_subset (union_subset hA1K hA2K) (singleton_subset_iff.mpr hκK)
    have h1 := card_le_card hsub
    have h2 : (A1 ∪ A2).card ≤ (A1 ∪ A2 ∪ {κ}).card := card_le_card subset_union_left
    unfold rank1
    split_ifs with h
    · have h3 : (A1 ∪ A2 ∪ {κ}).card = (A1 ∪ A2).card + 1 := by
        rw [card_union_of_disjoint]; · simp
        rw [disjoint_singleton_right]; simp [hA1, h.2]
      have : 1 ≤ (A1 ∪ A2).card := card_pos.mpr (hA2.mono subset_union_right)
      omega
    · omega
  · exact_mod_cast card_H1set_sharp e K hK (K.min' hne) (K.min'_mem hne) (cntBelow_min' K hne) κ A1 A2
      hκK hA1 hA1K hA2K hA2

/-- Sharp ghost-event bound when a pivot exists. -/
theorem P2_sharp (e : Fin n ≃ G) (hn0 : 0 < n) {a Lp : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) (hβK : β ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K)
    (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    (hβj' : β ≠ j') (hβj : β ≠ j) (hj'j : j' ≠ j)
    (z : Fin n) (hz : z = β ∨ z = j' ∨ z = j) (hzA1 : z ∉ A1) (hzA2 : z ∉ A2)
    (hzk : z ≠ K.min' ⟨β, hβK⟩)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G) ≤ 2 ^ (a + 1) / (n : ℝ) ^ rank2 A1 A2 := by
  have hne : K.Nonempty := ⟨β, hβK⟩
  have hcr := prob_atoms_crude e (Llab (k := a) K) (Llab_classes_nonempty K hK) hn hL (H2set K β κ j' j A1 A2)
  refine hcr.trans (crude_to_rank hn0 a _ ?_ _ ?_)
  · have hzK : z ∈ K := by rcases hz with h | h | h <;> rw [h] <;> assumption
    have hsub : insert z (A1 ∪ A2) ⊆ K := insert_subset hzK (union_subset hA1K hA2K)
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hzA1, hzA2]), hK] at h1
    have hr : rank2 A1 A2 ≤ (A1 ∪ A2).card := by
      unfold rank2
      by_cases h : (A1 ∩ A2).Nonempty
      · rw [if_pos h]; have : 1 ≤ (A1 ∪ A2).card := card_pos.mpr (hA2.mono subset_union_right); omega
      · rw [if_neg h]; omega
    omega
  · exact_mod_cast card_H2set_sharp e K hK (K.min' hne) (K.min'_mem hne) (cntBelow_min' K hne) β κ j' j A1 A2
      hβK hj'K hjK hA1K hA2K hA1 hA2 hβj' hβj hj'j z hz hzA1 hzA2 hzk

/-- Ghost-event bound without a pivot (all `A1` points share one value). -/
theorem P2_nopivot (e : Fin n ≃ G) (hn0 : 0 < n) {a Lp : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K)
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (hu : (A1 ∪ A2).card ≤ a + 2) (hu2 : 2 ≤ (A1 ∪ A2).card)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G) ≤ 2 ^ (a + 1) / (n : ℝ) ^ ((A1 ∪ A2).card - 2) := by
  obtain ⟨s1, hs1⟩ := hA1
  have hne : K.Nonempty := ⟨s1, hA1K hs1⟩
  have hcr := prob_atoms_crude e (Llab (k := a) K) (Llab_classes_nonempty K hK) hn hL (H2set K β κ j' j A1 A2)
  refine hcr.trans (crude_to_rank hn0 a _ (by omega) _ ?_)
  have hH : ∀ y ∈ H2set (G := G) (a := a) K β κ j' j A1 A2,
      (∀ s ∈ A1, ∀ t ∈ A1, pre K y s = pre K y t) ∧ (∀ s ∈ A2, ∀ t ∈ A2, pre K y s = pre K y t) := by
    intro y hy
    unfold H2set at hy
    rw [mem_filter] at hy
    exact ⟨fun s hs t ht => by rw [hy.2.1 s hs, hy.2.1 t ht], hy.2.2⟩
  have := card_twoblock_sharp e K hK (K.min' hne) (K.min'_mem hne) (cntBelow_min' K hne) A1 A2 hA1K hA2K
    ⟨s1, hs1⟩ hA2 _ hH
  have heq : a + 2 - (A1 ∪ A2).card = a - ((A1 ∪ A2).card - 2) := by omega
  rw [heq] at this
  exact_mod_cast this

end CLT
end LevConjecture
