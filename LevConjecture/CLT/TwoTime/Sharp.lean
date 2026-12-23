import LevConjecture.CLT.TwoTime.Truncation

/-!
# Two-time estimate, part 15: sharp-rank sizes of the target sets

`|H1| ≤ n^(|K| − 1 − rank)`, `rank = |A1 ∪ A2| − 1 + [A1 ∩ A2 ≠ ∅ ∧ κ ∉ A2]` (`card_H1set_sharp`): one
representative per block of tied cut points, none for the block containing the first cut point.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem card_H1set_rep (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk00 : cntBelow K k0 = 0) (κ : Fin n) (A1 A2 : Finset (Fin n))
    (hκK : κ ∈ K) (hA1 : κ ∉ A1) (t2 : Fin n) (ht2 : t2 ∈ A2) (ht2K : t2 ∈ K)
    (ht2κ : κ ∈ A2 → t2 = κ) (E : Finset (Fin n)) (hE : E ⊆ {κ})
    (hEκ : κ ∈ E → k0 ∈ A1 ∨ (k0 ∈ A2 ∧ (κ ∈ A2 ∨ ∃ s ∈ A1, s ∈ A2))) :
    (H1set (G := G) (a := a) K κ A1 A2).card ≤ n ^ ((K \ insert k0 (A1 ∪ A2.erase t2)) \ E).card := by
  refine card_le_of_determined e K hK k0 _ _ ?_
  intro y hy y' hy' hR
  unfold H1set at hy hy'
  rw [mem_filter] at hy hy'
  obtain ⟨_, h1, h2⟩ := hy
  obtain ⟨_, h1', h2'⟩ := hy'
  have hk0 : pre K y k0 = pre K y' k0 := by rw [pre_k0 K y k0 hk00, pre_k0 K y' k0 hk00]
  have hgen : ∀ x ∈ K, x ∉ A1 → x ∉ A2.erase t2 → x ∉ E → pre K y x = pre K y' x := by
    intro x hx h1x h2x hEx
    by_cases hx0 : x = k0
    · rw [hx0]; exact hk0
    · exact hR x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, by simp [hx0, h1x, h2x]⟩, hEx⟩)
  have hκ : pre K y κ = pre K y' κ := by
    by_cases hκE : κ ∈ E
    · rcases hEκ hκE with h | ⟨h, h'⟩
      · rw [← h1 k0 h, ← h1' k0 h, hk0]
      · rcases h' with h' | ⟨s, hs1, hs2⟩
        · rw [h2 κ h' k0 h, h2' κ h' k0 h, hk0]
        · rw [← h1 s hs1, ← h1' s hs1, h2 s hs2 k0 h, h2' s hs2 k0 h, hk0]
    · refine hgen κ hκK hA1 (fun h => ?_) hκE
      have := mem_erase.mp h
      exact this.1 (ht2κ this.2).symm
  have hpt2 : pre K y t2 = pre K y' t2 := by
    by_cases ht1 : t2 ∈ A1
    · rw [h1 t2 ht1, h1' t2 ht1, hκ]
    · by_cases htE : t2 ∈ E
      · rw [mem_singleton.mp (hE htE)]; exact hκ
      · exact hgen t2 ht2K ht1 (by simp) htE
  intro x hx
  by_cases hx1 : x ∈ A1
  · rw [h1 x hx1, h1' x hx1, hκ]
  · by_cases hx2 : x ∈ A2.erase t2
    · have hx2' := (mem_erase.mp hx2).2
      rw [h2 x hx2' t2 ht2, h2' x hx2' t2 ht2, hpt2]
    · by_cases hxE : x ∈ E
      · rw [mem_singleton.mp (hE hxE)]; exact hκ
      · exact hgen x hx hx1 hx2 hxE

/-- The rank of the time event. -/
def rank1 (κ : Fin n) (A1 A2 : Finset (Fin n)) : ℕ :=
  (A1 ∪ A2).card - 1 + (if (A1 ∩ A2).Nonempty ∧ κ ∉ A2 then 1 else 0)

theorem card_H1set_sharp (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk0 : k0 ∈ K) (hk00 : cntBelow K k0 = 0) (κ : Fin n) (A1 A2 : Finset (Fin n))
    (hκK : κ ∈ K) (hA1 : κ ∉ A1) (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hA2 : A2.Nonempty) :
    (H1set (G := G) (a := a) K κ A1 A2).card ≤ n ^ (a - rank1 κ A1 A2) := by
  classical
  -- choice of t2
  obtain ⟨t2, ht2, ht2κ, ht2k0, ht2ov⟩ : ∃ t2 ∈ A2, (κ ∈ A2 → t2 = κ) ∧ (κ ∉ A2 → k0 ∈ A2 → t2 = k0)
      ∧ (κ ∉ A2 → k0 ∉ A2 → (A1 ∩ A2).Nonempty → t2 ∈ A1) := by
    by_cases hκ2 : κ ∈ A2
    · exact ⟨κ, hκ2, fun _ => rfl, fun h => absurd hκ2 h, fun h => absurd hκ2 h⟩
    · by_cases hk2 : k0 ∈ A2
      · exact ⟨k0, hk2, fun h => absurd h hκ2, fun _ _ => rfl, fun _ h => absurd hk2 h⟩
      · by_cases hov : (A1 ∩ A2).Nonempty
        · obtain ⟨s, hs⟩ := hov
          rw [mem_inter] at hs
          exact ⟨s, hs.2, fun h => absurd h hκ2, fun _ h => absurd h hk2, fun _ _ _ => hs.1⟩
        · obtain ⟨t, ht⟩ := hA2
          exact ⟨t, ht, fun h => absurd h hκ2, fun _ h => absurd h hk2, fun _ _ h => absurd h hov⟩
  set C : Prop := κ ≠ k0 ∧ (k0 ∈ A1 ∨ (k0 ∈ A2 ∧ (κ ∈ A2 ∨ ∃ s ∈ A1, s ∈ A2))) with hC
  set E : Finset (Fin n) := if C then {κ} else ∅ with hEdef
  have hE : E ⊆ {κ} := by rw [hEdef]; split_ifs <;> simp
  have hEκ : κ ∈ E → k0 ∈ A1 ∨ (k0 ∈ A2 ∧ (κ ∈ A2 ∨ ∃ s ∈ A1, s ∈ A2)) := by
    intro h; rw [hEdef] at h; split_ifs at h with hc
    · exact hc.2
    · simp at h
  have hrep := card_H1set_rep e K hK k0 hk00 κ A1 A2 hκK hA1 t2 ht2 (hA2K ht2) ht2κ E hE hEκ
  refine hrep.trans (Nat.pow_le_pow_right (by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; have := k0.isLt; omega
    · exact h) ?_)
  -- cardinality bookkeeping
  set X := insert k0 (A1 ∪ A2.erase t2) with hX
  have hu1 : 1 ≤ (A1 ∪ A2).card := card_pos.mpr (hA2.mono subset_union_right)
  have hXK : X ⊆ K := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact hk0
    · rcases mem_union.mp h with h | h
      · exact hA1K h
      · exact hA2K (mem_of_mem_erase h)
  have hcardKX : (K \ X).card = a + 1 - X.card := by rw [card_sdiff_of_subset hXK, hK]
  have hXle : X.card ≤ a + 1 := hK ▸ card_le_card hXK
  have hsdE : ((K \ X) \ E).card ≤ (K \ X).card := card_le_card sdiff_subset
  have hU : (A1 ∪ A2).card = (A1 ∪ A2.erase t2).card + (if t2 ∈ A1 then 0 else 1) := by
    split_ifs with h
    · congr 1; ext x; simp only [mem_union, mem_erase]
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · by_cases hxt : x = t2
          · rw [hxt]; exact Or.inl h
          · exact Or.inr ⟨hxt, hx⟩
      · rintro (hx | ⟨_, hx⟩)
        · exact Or.inl hx
        · exact Or.inr hx
    · have : A1 ∪ A2 = insert t2 (A1 ∪ A2.erase t2) := by
        ext x; simp only [mem_union, mem_erase, mem_insert]
        constructor
        · rintro (hx | hx)
          · exact Or.inr (Or.inl hx)
          · by_cases hxt : x = t2
            · exact Or.inl hxt
            · exact Or.inr (Or.inr ⟨hxt, hx⟩)
        · rintro (hx | hx | ⟨_, hx⟩)
          · rw [hx]; exact Or.inr ht2
          · exact Or.inl hx
          · exact Or.inr hx
      rw [this, card_insert_of_notMem (by simp [h])]
  unfold rank1
  have hκX : κ ∈ E → κ ∉ X := by
    intro hκE hκX
    rw [hEdef] at hκE; split_ifs at hκE with hc
    · rcases mem_insert.mp hκX with h | h
      · exact hc.1 h
      · rcases mem_union.mp h with h | h
        · exact hA1 h
        · have := mem_erase.mp h; exact this.1 (ht2κ this.2).symm
    · simp at hκE
  have hsdE' : κ ∈ E → ((K \ X) \ E).card + 1 ≤ (K \ X).card := by
    intro hκE
    have hEeq : E = {κ} := by
      rw [hEdef] at hκE ⊢; split_ifs at hκE ⊢ <;> simp_all
    rw [hEeq]
    have hmem : κ ∈ K \ X := mem_sdiff.mpr ⟨hκK, hκX hκE⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hmem), card_singleton]
    have : 1 ≤ (K \ X).card := card_pos.mpr ⟨κ, hmem⟩
    omega
  -- case analysis
  by_cases hκ2 : κ ∈ A2
  · have ht : t2 = κ := ht2κ hκ2
    have hnt : t2 ∉ A1 := by rw [ht]; exact hA1
    rw [if_neg hnt] at hU
    simp only [hκ2, not_true_eq_false, and_false, if_false, add_zero]
    by_cases hk0in : k0 ∈ A1 ∪ A2.erase t2
    · have hXc : X.card = (A1 ∪ A2.erase t2).card := by rw [hX, insert_eq_of_mem hk0in]
      have hκk0 : κ ≠ k0 := by
        intro h; rw [← h] at hk0in
        rcases mem_union.mp hk0in with h' | h'
        · exact hA1 h'
        · exact (mem_erase.mp h').1 ht.symm
      have hCt : C := by
        refine ⟨hκk0, ?_⟩
        rcases mem_union.mp hk0in with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨(mem_erase.mp h').2, Or.inl hκ2⟩
      have hκE : κ ∈ E := by rw [hEdef, if_pos hCt]; simp
      have := hsdE' hκE
      omega
    · have hXc : X.card = (A1 ∪ A2.erase t2).card + 1 := by rw [hX, card_insert_of_notMem hk0in]
      omega
  · by_cases hk2 : k0 ∈ A2
    · have ht : t2 = k0 := ht2k0 hκ2 hk2
      by_cases hov : (A1 ∩ A2).Nonempty
      · simp only [hov, hκ2, not_false_eq_true, and_self, if_true]
        obtain ⟨s, hs⟩ := hov
        rw [mem_inter] at hs
        have hκk0 : κ ≠ k0 := fun h => hκ2 (h ▸ hk2)
        have hCt : C := ⟨hκk0, Or.inr ⟨hk2, Or.inr ⟨s, hs.1, hs.2⟩⟩⟩
        have hκE : κ ∈ E := by rw [hEdef, if_pos hCt]; simp
        have := hsdE' hκE
        by_cases hk1 : k0 ∈ A1
        · rw [ht, if_pos hk1] at hU
          have hXc : X.card = (A1 ∪ A2.erase t2).card := by
            rw [hX, insert_eq_of_mem (mem_union_left _ (ht ▸ hk1))]
          rw [ht] at hXc; omega
        · rw [ht, if_neg hk1] at hU
          have hXc : X.card = (A1 ∪ A2.erase t2).card + 1 := by
            rw [hX, card_insert_of_notMem]; rw [ht]; simp [hk1]
          rw [ht] at hXc; omega
      · simp only [hov, false_and, if_false, add_zero]
        have hk1 : k0 ∉ A1 := fun h => hov ⟨k0, mem_inter.mpr ⟨h, hk2⟩⟩
        rw [ht, if_neg hk1] at hU
        have hXc : X.card = (A1 ∪ A2.erase t2).card + 1 := by
          rw [hX, card_insert_of_notMem]; rw [ht]; simp [hk1]
        rw [ht] at hXc; omega
    · by_cases hov : (A1 ∩ A2).Nonempty
      · simp only [hov, hκ2, not_false_eq_true, and_self, if_true]
        have ht1 : t2 ∈ A1 := ht2ov hκ2 hk2 hov
        rw [if_pos ht1] at hU
        by_cases hk1 : k0 ∈ A1
        · have hκk0 : κ ≠ k0 := fun h => hA1 (h ▸ hk1)
          have hCt : C := ⟨hκk0, Or.inl hk1⟩
          have hκE : κ ∈ E := by rw [hEdef, if_pos hCt]; simp
          have := hsdE' hκE
          have hXc : X.card = (A1 ∪ A2.erase t2).card := by rw [hX, insert_eq_of_mem (mem_union_left _ hk1)]
          omega
        · have hXc : X.card = (A1 ∪ A2.erase t2).card + 1 := by
            rw [hX, card_insert_of_notMem]; simp [hk1, hk2]
          omega
      · simp only [hov, false_and, if_false, add_zero]
        by_cases hk1 : k0 ∈ A1
        · have hκk0 : κ ≠ k0 := fun h => hA1 (h ▸ hk1)
          have hCt : C := ⟨hκk0, Or.inl hk1⟩
          have hκE : κ ∈ E := by rw [hEdef, if_pos hCt]; simp
          have := hsdE' hκE
          have hXc : X.card = (A1 ∪ A2.erase t2).card := by rw [hX, insert_eq_of_mem (mem_union_left _ hk1)]
          have : (A1 ∪ A2).card ≤ (A1 ∪ A2.erase t2).card + 1 := by split_ifs at hU <;> omega
          omega
        · have hXc : X.card = (A1 ∪ A2.erase t2).card + 1 := by
            rw [hX, card_insert_of_notMem]; simp [hk1, hk2]
          have : (A1 ∪ A2).card ≤ (A1 ∪ A2.erase t2).card + 1 := by split_ifs at hU <;> omega
          omega

theorem card_H2set_rep (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk00 : cntBelow K k0 = 0) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (hβK : β ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K)
    (s0 t2 : Fin n) (hs0 : s0 ∈ A1) (ht2 : t2 ∈ A2) (hs0K : s0 ∈ K) (ht2K : t2 ∈ K)
    (hnc : s0 = t2 ∨ s0 = k0 ∨ t2 = k0 ∨ (s0 ∉ A2 ∧ t2 ∉ A1))
    (hβj' : β ≠ j') (hβj : β ≠ j) (hj'j : j' ≠ j)
    (z : Fin n) (hz : z = β ∨ z = j' ∨ z = j) (hzA1 : z ∉ A1) (hzA2 : z ∉ A2) (hzk : z ≠ k0) :
    (H2set (G := G) (a := a) K β κ j' j A1 A2).card
      ≤ n ^ (K \ insert z (insert k0 (A1.erase s0 ∪ A2.erase t2))).card := by
  refine card_le_of_determined e K hK k0 _ _ ?_
  intro y hy y' hy' hR
  unfold H2set at hy hy'
  rw [mem_filter] at hy hy'
  obtain ⟨_, h1, h2⟩ := hy
  obtain ⟨_, h1', h2'⟩ := hy'
  -- all A1 points share the value pre β + pre j − pre j'
  have hV : ∀ s ∈ A1, pre K y s = pre K y β + pre K y j - pre K y j' := by
    intro s hs; rw [h1 s hs]; abel
  have hV' : ∀ s ∈ A1, pre K y' s = pre K y' β + pre K y' j - pre K y' j' := by
    intro s hs; rw [h1' s hs]; abel
  have hk0 : pre K y k0 = pre K y' k0 := by rw [pre_k0 K y k0 hk00, pre_k0 K y' k0 hk00]
  have hgen : ∀ x ∈ K, x ≠ z → x ∉ A1.erase s0 → x ∉ A2.erase t2 → pre K y x = pre K y' x := by
    intro x hx hxz h1x h2x
    by_cases hx0 : x = k0
    · rw [hx0]; exact hk0
    · exact hR x (mem_sdiff.mpr ⟨hx, by simp [hx0, h1x, h2x, hxz]⟩)
  have hs0t2 : pre K y s0 = pre K y' s0 ∧ pre K y t2 = pre K y' t2 := by
    have eA1 : pre K y s0 = pre K y' s0 → ∀ x ∈ A1, pre K y x = pre K y' x := by
      intro h x hx; rw [hV x hx, ← hV s0 hs0, h, hV' s0 hs0, ← hV' x hx]
    have eA2 : pre K y t2 = pre K y' t2 → ∀ x ∈ A2, pre K y x = pre K y' x := by
      intro h x hx; rw [h2 x hx t2 ht2, h2' x hx t2 ht2, h]
    have hzs0 : s0 ≠ z := fun h => hzA1 (h ▸ hs0)
    have hzt2 : t2 ≠ z := fun h => hzA2 (h ▸ ht2)
    rcases hnc with h | h | h | ⟨hs, ht⟩
    · have : pre K y s0 = pre K y' s0 := hgen s0 hs0K hzs0 (by simp) (by rw [h]; simp)
      exact ⟨this, h ▸ this⟩
    · have hs : pre K y s0 = pre K y' s0 := by rw [h]; exact hk0
      refine ⟨hs, ?_⟩
      by_cases ht1 : t2 ∈ A1
      · exact eA1 hs t2 ht1
      · exact hgen t2 ht2K hzt2 (fun hh => ht1 (mem_of_mem_erase hh)) (by simp)
    · have ht : pre K y t2 = pre K y' t2 := by rw [h]; exact hk0
      refine ⟨?_, ht⟩
      by_cases hs2 : s0 ∈ A2
      · exact eA2 ht s0 hs2
      · exact hgen s0 hs0K hzs0 (by simp) (fun hh => hs2 (mem_of_mem_erase hh))
    · exact ⟨hgen s0 hs0K hzs0 (by simp) (fun hh => hs (mem_of_mem_erase hh)),
        hgen t2 ht2K hzt2 (fun hh => ht (mem_of_mem_erase hh)) (by simp)⟩
  have hA1 : ∀ x ∈ A1, pre K y x = pre K y' x := by
    intro x hx; rw [hV x hx, ← hV s0 hs0, hs0t2.1, hV' s0 hs0, ← hV' x hx]
  have hA2 : ∀ x ∈ A2, pre K y x = pre K y' x := by
    intro x hx; rw [h2 x hx t2 ht2, h2' x hx t2 ht2, hs0t2.2]
  have hnz : ∀ x ∈ K, x ≠ z → pre K y x = pre K y' x := by
    intro x hx hxz
    by_cases h1x : x ∈ A1.erase s0
    · exact hA1 x (mem_of_mem_erase h1x)
    · by_cases h2x : x ∈ A2.erase t2
      · exact hA2 x (mem_of_mem_erase h2x)
      · exact hgen x hx hxz h1x h2x
  have hzval : pre K y z = pre K y' z := by
    have e0 := hV s0 hs0
    have e0' := hV' s0 hs0
    have hs := hA1 s0 hs0
    rcases hz with hz | hz | hz
    · subst hz
      have hj := hnz j hjK (Ne.symm hβj)
      have hj' := hnz j' hj'K (Ne.symm hβj')
      have r : pre K y z = pre K y s0 - pre K y j + pre K y j' := by rw [e0]; abel
      have r' : pre K y' z = pre K y' s0 - pre K y' j + pre K y' j' := by rw [e0']; abel
      rw [r, r', hs, hj, hj']
    · subst hz
      have hj := hnz j hjK (Ne.symm hj'j)
      have hb := hnz β hβK hβj'
      have r : pre K y z = pre K y β + pre K y j - pre K y s0 := by rw [e0]; abel
      have r' : pre K y' z = pre K y' β + pre K y' j - pre K y' s0 := by rw [e0']; abel
      rw [r, r', hs, hj, hb]
    · subst hz
      have hj' := hnz j' hj'K hj'j
      have hb := hnz β hβK hβj
      have r : pre K y z = pre K y s0 - pre K y β + pre K y j' := by rw [e0]; abel
      have r' : pre K y' z = pre K y' s0 - pre K y' β + pre K y' j' := by rw [e0']; abel
      rw [r, r', hs, hj', hb]
  intro x hx
  by_cases hxz : x = z
  · rw [hxz]; exact hzval
  · exact hnz x hx hxz

theorem base_card (A1 A2 : Finset (Fin n)) (s0 t2 : Fin n) (hs0 : s0 ∈ A1) (ht2 : t2 ∈ A2) :
    (A1 ∪ A2).card ≤ (A1.erase s0 ∪ A2.erase t2).card + 2
    ∧ ((s0 = t2 ∨ s0 ∈ A2.erase t2 ∨ t2 ∈ A1.erase s0) →
        (A1 ∪ A2).card ≤ (A1.erase s0 ∪ A2.erase t2).card + 1) := by
  set W := A1.erase s0 ∪ A2.erase t2
  have hsub : A1 ∪ A2 ⊆ insert s0 (insert t2 W) := by
    intro x hx
    simp only [W, mem_insert, mem_union, mem_erase]
    by_cases h1 : x = s0
    · exact Or.inl h1
    · by_cases h2 : x = t2
      · exact Or.inr (Or.inl h2)
      · rcases mem_union.mp hx with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h⟩))
  refine ⟨(card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))), ?_⟩
  intro hc
  rcases hc with h | h | h
  · have : insert s0 (insert t2 W) = insert s0 W := by rw [h, insert_idem]
    rw [this] at hsub
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · have : insert s0 (insert t2 W) ⊆ insert t2 W := by
      intro x hx
      rcases mem_insert.mp hx with hx | hx
      · rw [hx]; exact mem_insert_of_mem (mem_union_right _ h)
      · exact hx
    exact (card_le_card (hsub.trans this)).trans (card_insert_le _ _)
  · have : insert s0 (insert t2 W) ⊆ insert s0 W := by
      intro x hx
      rcases mem_insert.mp hx with hx | hx
      · rw [hx]; exact mem_insert_self _ _
      · rcases mem_insert.mp hx with hx | hx
        · rw [hx]; exact mem_insert_of_mem (mem_union_left _ h)
        · exact mem_insert_of_mem hx
    exact (card_le_card (hsub.trans this)).trans (card_insert_le _ _)

/-- The rank of the ghost event (when a pivot among `β, j', j` is available). -/
def rank2 (A1 A2 : Finset (Fin n)) : ℕ :=
  (A1 ∪ A2).card - 1 + (if (A1 ∩ A2).Nonempty then 1 else 0)

theorem card_H2set_sharp (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk0 : k0 ∈ K) (hk00 : cntBelow K k0 = 0) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (hβK : β ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K) (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K)
    (hA1 : A1.Nonempty) (hA2 : A2.Nonempty)
    (hβj' : β ≠ j') (hβj : β ≠ j) (hj'j : j' ≠ j)
    (z : Fin n) (hz : z = β ∨ z = j' ∨ z = j) (hzA1 : z ∉ A1) (hzA2 : z ∉ A2) (hzk : z ≠ k0) :
    (H2set (G := G) (a := a) K β κ j' j A1 A2).card ≤ n ^ (a - rank2 A1 A2) := by
  classical
  have hnpos : 0 < n := by have := k0.isLt; omega
  have key : ∀ s0 t2, s0 ∈ A1 → t2 ∈ A2 → (s0 = t2 ∨ s0 = k0 ∨ t2 = k0 ∨ (s0 ∉ A2 ∧ t2 ∉ A1)) →
      rank2 A1 A2 + 1 ≤ (insert z (insert k0 (A1.erase s0 ∪ A2.erase t2))).card →
      (H2set (G := G) (a := a) K β κ j' j A1 A2).card ≤ n ^ (a - rank2 A1 A2) := by
    intro s0 t2 hs0 ht2 hnc hY
    refine (card_H2set_rep e K hK k0 hk00 β κ j' j A1 A2 hβK hj'K hjK s0 t2 hs0 ht2 (hA1K hs0) (hA2K ht2)
      hnc hβj' hβj hj'j z hz hzA1 hzA2 hzk).trans (Nat.pow_le_pow_right hnpos ?_)
    have hYK : insert z (insert k0 (A1.erase s0 ∪ A2.erase t2)) ⊆ K := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]; rcases hz with h' | h' | h' <;> rw [h'] <;> assumption
      · rcases mem_insert.mp h with h | h
        · rw [h]; exact hk0
        · rcases mem_union.mp h with h | h
          · exact hA1K (mem_of_mem_erase h)
          · exact hA2K (mem_of_mem_erase h)
    rw [card_sdiff_of_subset hYK, hK]; omega
  have hzW : ∀ s0 t2, z ∉ insert k0 (A1.erase s0 ∪ A2.erase t2) := by
    intro s0 t2 h
    rcases mem_insert.mp h with h | h
    · exact hzk h
    · rcases mem_union.mp h with h | h
      · exact hzA1 (mem_of_mem_erase h)
      · exact hzA2 (mem_of_mem_erase h)
  have hu1 : 1 ≤ (A1 ∪ A2).card := card_pos.mpr (hA2.mono subset_union_right)
  by_cases hov : (A1 ∩ A2).Nonempty
  · have hr : rank2 A1 A2 = (A1 ∪ A2).card := by unfold rank2; rw [if_pos hov]; omega
    obtain ⟨w, hw⟩ := hov
    rw [mem_inter] at hw
    -- choose s0, t2
    obtain ⟨s0, t2, hs0, ht2, hnc, hbase, hk0n⟩ : ∃ s0 t2, s0 ∈ A1 ∧ t2 ∈ A2
        ∧ (s0 = t2 ∨ s0 = k0 ∨ t2 = k0 ∨ (s0 ∉ A2 ∧ t2 ∉ A1))
        ∧ (s0 = t2 ∨ s0 ∈ A2.erase t2 ∨ t2 ∈ A1.erase s0)
        ∧ k0 ∉ A1.erase s0 ∪ A2.erase t2 := by
      by_cases hk1 : k0 ∈ A1
      · by_cases hk2 : k0 ∈ A2
        · exact ⟨k0, k0, hk1, hk2, Or.inl rfl, Or.inl rfl, by simp⟩
        · by_cases hwk : w = k0
          · exact absurd (hwk ▸ hw.2) hk2
          · exact ⟨k0, w, hk1, hw.2, Or.inr (Or.inl rfl), Or.inr (Or.inr (mem_erase.mpr ⟨hwk, hw.1⟩)),
              by simp [hk2]⟩
      · by_cases hk2 : k0 ∈ A2
        · by_cases hwk : w = k0
          · exact absurd (hwk ▸ hw.1) hk1
          · exact ⟨w, k0, hw.1, hk2, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl (mem_erase.mpr ⟨hwk, hw.2⟩)),
              by simp [hk1]⟩
        · exact ⟨w, w, hw.1, hw.2, Or.inl rfl, Or.inl rfl, by simp [hk1, hk2]⟩
    refine key s0 t2 hs0 ht2 hnc ?_
    rw [card_insert_of_notMem (hzW s0 t2), card_insert_of_notMem hk0n]
    have := (base_card A1 A2 s0 t2 hs0 ht2).2 hbase
    omega
  · have hr : rank2 A1 A2 = (A1 ∪ A2).card - 1 := by unfold rank2; rw [if_neg hov]; omega
    have hdis : ∀ x, x ∈ A1 → x ∉ A2 := fun x h1 h2 => hov ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩
    obtain ⟨s0, hs0, hs0k⟩ : ∃ s0 ∈ A1, k0 ∈ A1 → s0 = k0 := by
      by_cases hk1 : k0 ∈ A1
      · exact ⟨k0, hk1, fun _ => rfl⟩
      · obtain ⟨s, hs⟩ := hA1; exact ⟨s, hs, fun h => absurd h hk1⟩
    obtain ⟨t2, ht2, ht2k⟩ : ∃ t2 ∈ A2, k0 ∈ A2 → t2 = k0 := by
      by_cases hk2 : k0 ∈ A2
      · exact ⟨k0, hk2, fun _ => rfl⟩
      · obtain ⟨t, ht⟩ := hA2; exact ⟨t, ht, fun h => absurd h hk2⟩
    have hk0n : k0 ∉ A1.erase s0 ∪ A2.erase t2 := by
      intro h
      rcases mem_union.mp h with h | h
      · exact (mem_erase.mp h).1 (hs0k (mem_of_mem_erase h)).symm
      · exact (mem_erase.mp h).1 (ht2k (mem_of_mem_erase h)).symm
    refine key s0 t2 hs0 ht2 (Or.inr (Or.inr (Or.inr ⟨hdis s0 hs0,
      fun h => hdis t2 h ht2⟩))) ?_
    rw [card_insert_of_notMem (hzW s0 t2), card_insert_of_notMem hk0n]
    have := (base_card A1 A2 s0 t2 hs0 ht2).1
    omega

/-- **Two-block bound.** Any set of atom vectors whose profiles are constant on `A1` and on `A2`. -/
theorem card_twoblock (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk00 : cntBelow K k0 = 0) (A1 A2 : Finset (Fin n)) (H : Finset (Fin a → G))
    (hH : ∀ y ∈ H, (∀ s ∈ A1, ∀ t ∈ A1, pre K y s = pre K y t) ∧ (∀ s ∈ A2, ∀ t ∈ A2, pre K y s = pre K y t))
    (s0 t2 : Fin n) (hs0 : s0 ∈ A1) (ht2 : t2 ∈ A2) (hs0K : s0 ∈ K) (ht2K : t2 ∈ K)
    (hnc : s0 ∉ A2.erase t2 ∨ t2 ∉ A1.erase s0) :
    H.card ≤ n ^ (K \ insert k0 (A1.erase s0 ∪ A2.erase t2)).card := by
  refine card_le_of_determined e K hK k0 _ _ ?_
  intro y hy y' hy' hR
  obtain ⟨h1, h2⟩ := hH y hy
  obtain ⟨h1', h2'⟩ := hH y' hy'
  have hk0 : pre K y k0 = pre K y' k0 := by rw [pre_k0 K y k0 hk00, pre_k0 K y' k0 hk00]
  have hgen : ∀ x ∈ K, x ∉ A1.erase s0 → x ∉ A2.erase t2 → pre K y x = pre K y' x := by
    intro x hx h1x h2x
    by_cases hx0 : x = k0
    · rw [hx0]; exact hk0
    · exact hR x (mem_sdiff.mpr ⟨hx, by simp [hx0, h1x, h2x]⟩)
  have hboth : pre K y s0 = pre K y' s0 ∧ pre K y t2 = pre K y' t2 := by
    rcases hnc with h | h
    · have hs : pre K y s0 = pre K y' s0 := hgen s0 hs0K (by simp) h
      refine ⟨hs, ?_⟩
      by_cases ht : t2 ∈ A1.erase s0
      · rw [h1 t2 (mem_of_mem_erase ht) s0 hs0, h1' t2 (mem_of_mem_erase ht) s0 hs0, hs]
      · exact hgen t2 ht2K ht (by simp)
    · have ht : pre K y t2 = pre K y' t2 := hgen t2 ht2K h (by simp)
      refine ⟨?_, ht⟩
      by_cases hs : s0 ∈ A2.erase t2
      · rw [h2 s0 (mem_of_mem_erase hs) t2 ht2, h2' s0 (mem_of_mem_erase hs) t2 ht2, ht]
      · exact hgen s0 hs0K (by simp) hs
  intro x hx
  by_cases hx1 : x ∈ A1.erase s0
  · rw [h1 x (mem_of_mem_erase hx1) s0 hs0, h1' x (mem_of_mem_erase hx1) s0 hs0, hboth.1]
  · by_cases hx2 : x ∈ A2.erase t2
    · rw [h2 x (mem_of_mem_erase hx2) t2 ht2, h2' x (mem_of_mem_erase hx2) t2 ht2, hboth.2]
    · exact hgen x hx hx1 hx2

/-- Two-block bound with the sharp count `|K| − |A1 ∪ A2| + 1`. -/
theorem card_twoblock_sharp (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk0 : k0 ∈ K) (hk00 : cntBelow K k0 = 0) (A1 A2 : Finset (Fin n))
    (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hA1 : A1.Nonempty) (hA2 : A2.Nonempty) (H : Finset (Fin a → G))
    (hH : ∀ y ∈ H, (∀ s ∈ A1, ∀ t ∈ A1, pre K y s = pre K y t) ∧ (∀ s ∈ A2, ∀ t ∈ A2, pre K y s = pre K y t)) :
    H.card ≤ n ^ (a + 2 - (A1 ∪ A2).card) := by
  classical
  have hnpos : 0 < n := by have := k0.isLt; omega
  obtain ⟨s0, hs0, hs0k⟩ : ∃ s0 ∈ A1, k0 ∈ A1 → s0 = k0 := by
    by_cases hk1 : k0 ∈ A1
    · exact ⟨k0, hk1, fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := hA1; exact ⟨s, hs, fun h => absurd h hk1⟩
  obtain ⟨t2, ht2, ht2k, ht2s⟩ : ∃ t2 ∈ A2, (k0 ∈ A2 → t2 = k0) ∧ (k0 ∉ A2 → s0 ∈ A2 → t2 = s0) := by
    by_cases hk2 : k0 ∈ A2
    · exact ⟨k0, hk2, fun _ => rfl, fun h => absurd hk2 h⟩
    · by_cases hs2 : s0 ∈ A2
      · exact ⟨s0, hs2, fun h => absurd h hk2, fun _ _ => rfl⟩
      · obtain ⟨t, ht⟩ := hA2; exact ⟨t, ht, fun h => absurd h hk2, fun _ h => absurd h hs2⟩
  have hnc : s0 ∉ A2.erase t2 ∨ t2 ∉ A1.erase s0 := by
    by_cases hk2 : k0 ∈ A2
    · -- t2 = k0
      have ht : t2 = k0 := ht2k hk2
      by_cases hk1 : k0 ∈ A1
      · left; rw [hs0k hk1, ht]; simp
      · right; rw [ht]; intro h; exact hk1 (mem_of_mem_erase h)
    · by_cases hs2 : s0 ∈ A2
      · left; rw [ht2s hk2 hs2]; simp
      · left; intro h; exact hs2 (mem_of_mem_erase h)
  refine (card_twoblock e K hK k0 hk00 A1 A2 H hH s0 t2 hs0 ht2 (hA1K hs0) (hA2K ht2) hnc).trans
    (Nat.pow_le_pow_right hnpos ?_)
  set W := A1.erase s0 ∪ A2.erase t2
  have hWK : insert k0 W ⊆ K := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact hk0
    · rcases mem_union.mp h with h | h
      · exact hA1K (mem_of_mem_erase h)
      · exact hA2K (mem_of_mem_erase h)
  have hWle := card_le_card hWK
  rw [card_sdiff_of_subset hWK, hK]
  have hb : (A1 ∪ A2).card ≤ W.card + 2 := (base_card A1 A2 s0 t2 hs0 ht2).1
  rw [hK] at hWle
  -- if k0 ∈ W the base bound improves by one
  by_cases hkW : k0 ∈ W
  · exfalso
    rcases mem_union.mp hkW with h | h
    · exact (mem_erase.mp h).1 (hs0k (mem_of_mem_erase h)).symm
    · exact (mem_erase.mp h).1 (ht2k (mem_of_mem_erase h)).symm
  · rw [card_insert_of_notMem hkW] at hWle ⊢; omega

end CLT
end LevConjecture
