import LevConjecture.CLT.TwoTime.LeftSum

/-!
# Two-time estimate, part 21: the algebraic main-term identity

`∑_{A, B ⊆ s} (−1)^{|A|+|B|} x^{|A ∪ B|} = (1 − x)^{|s|}` and the disjoint version `(1 − 2x)^{|s|}`;
hence the O-class generating sum `oSum κ x = −x (1−x)^{n−κ−1} ((1−x)^κ − (1−2x)^κ)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {α : Type*} [DecidableEq α]

/-- One induction step for pair sums over `insert a s`. -/
theorem pair_sum_insert (s : Finset α) (a : α) (ha : a ∉ s) (f : Finset α → Finset α → ℝ) :
    ∑ A ∈ (insert a s).powerset, ∑ B ∈ (insert a s).powerset, f A B
      = ∑ A ∈ s.powerset, ∑ B ∈ s.powerset,
          (f A B + f A (insert a B) + (f (insert a A) B + f (insert a A) (insert a B))) := by
  rw [sum_powerset_insert ha]
  simp only [sum_powerset_insert ha]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun A _ => ?_)
  simp only [sum_add_distrib]

theorem pair_sum_all (s : Finset α) (x : ℝ) :
    ∑ A ∈ s.powerset, ∑ B ∈ s.powerset, (-1 : ℝ) ^ (A.card + B.card) * x ^ (A ∪ B).card = (1 - x) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [pair_sum_insert s a ha, card_insert_of_notMem ha, pow_succ, ← ih, mul_comm, mul_sum]
    refine sum_congr rfl (fun A hA => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun B hB => ?_)
    have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
    have haB : a ∉ B := fun h => ha (mem_powerset.mp hB h)
    have haAB : a ∉ A ∪ B := by simp [haA, haB]
    rw [card_insert_of_notMem haA, card_insert_of_notMem haB]
    have e1 : A ∪ insert a B = insert a (A ∪ B) := by ext; simp
    have e2 : insert a A ∪ B = insert a (A ∪ B) := by ext; simp
    have e3 : insert a A ∪ insert a B = insert a (A ∪ B) := by ext; simp
    rw [e1, e2, e3, card_insert_of_notMem haAB]
    ring

theorem pair_sum_disj (s : Finset α) (x : ℝ) :
    ∑ A ∈ s.powerset, ∑ B ∈ s.powerset,
      (if Disjoint A B then (-1 : ℝ) ^ (A.card + B.card) * x ^ (A ∪ B).card else 0) = (1 - 2 * x) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [pair_sum_insert s a ha, card_insert_of_notMem ha, pow_succ, ← ih, mul_comm, mul_sum]
    refine sum_congr rfl (fun A hA => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun B hB => ?_)
    have haA : a ∉ A := fun h => ha (mem_powerset.mp hA h)
    have haB : a ∉ B := fun h => ha (mem_powerset.mp hB h)
    have haAB : a ∉ A ∪ B := by simp [haA, haB]
    have d1 : Disjoint A (insert a B) ↔ Disjoint A B := by
      rw [disjoint_insert_right]; simp [haA]
    have d2 : Disjoint (insert a A) B ↔ Disjoint A B := by
      rw [disjoint_insert_left]; simp [haB]
    have d3 : ¬ Disjoint (insert a A) (insert a B) := by
      rw [disjoint_insert_left]; simp
    rw [card_insert_of_notMem haA, card_insert_of_notMem haB]
    have e1 : A ∪ insert a B = insert a (A ∪ B) := by ext; simp
    have e2 : insert a A ∪ B = insert a (A ∪ B) := by ext; simp
    rw [e1, e2, card_insert_of_notMem haAB, if_neg d3]
    by_cases hd : Disjoint A B
    · rw [if_pos hd, if_pos (d1.mpr hd), if_pos (d2.mpr hd)]; ring
    · rw [if_neg hd, if_neg (fun h => hd (d1.mp h)), if_neg (fun h => hd (d2.mp h))]; ring

theorem sum_powerset_union_disj (s t : Finset α) (h : Disjoint s t) (f : Finset α → ℝ) :
    ∑ A ∈ (s ∪ t).powerset, f A = ∑ B ∈ s.powerset, ∑ C ∈ t.powerset, f (B ∪ C) := by
  induction t using Finset.induction_on generalizing f with
  | empty => simp
  | insert a t ha ih =>
    have has : a ∉ s := fun h' => disjoint_left.mp h h' (mem_insert_self a t)
    have h' : Disjoint s t := disjoint_of_subset_right (subset_insert a t) h
    have hst : a ∉ s ∪ t := by simp [has, ha]
    rw [show s ∪ insert a t = insert a (s ∪ t) by ext; simp, sum_powerset_insert hst, ih h',
      ih h' (fun A => f (insert a A)), ← sum_add_distrib]
    refine sum_congr rfl (fun B _ => ?_)
    rw [sum_powerset_insert ha]
    congr 1
    refine sum_congr rfl (fun C _ => ?_)
    congr 1; ext; simp

theorem sum_neg_pow_card (s : Finset α) (x : ℝ) :
    ∑ A ∈ s.powerset, (-x) ^ A.card = (1 - x) ^ s.card := by
  have := Finset.sum_pow_mul_eq_add_pow (-x) 1 s
  simp only [one_pow, mul_one] at this
  rw [this]; ring

variable {n : ℕ}

/-- The O-class generating sum. -/
noncomputable def oSum (κ : Fin n) (x : ℝ) : ℝ :=
  ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
    (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0)

theorem oSum_eq (κ : Fin n) (x : ℝ) :
    oSum κ x = -x * (1 - x) ^ (n - κ.val - 1) * ((1 - x) ^ κ.val - (1 - 2 * x) ^ κ.val) := by
  classical
  set Bf := before κ with hBf
  set Af := univ.filter (fun t : Fin n => κ < t) with hAf
  have hdisj : Disjoint Bf Af := by
    rw [disjoint_left]; intro t h1 h2
    simp only [hBf, before, hAf, mem_filter, mem_univ, true_and] at h1 h2
    exact absurd (h1.trans h2) (lt_irrefl _)
  have hκB : κ ∉ Bf := by simp [hBf, before]
  have hκA : κ ∉ Af := by simp [hAf]
  have huniv : (univ : Finset (Fin n)) = insert κ (Bf ∪ Af) := by
    ext t; simp only [mem_univ, mem_insert, mem_union, hBf, before, hAf, mem_filter, true_and, true_iff]
    rcases lt_trichotomy t κ with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hcardB : Bf.card = κ.val := card_before κ
  have hcardA : Af.card = n - κ.val - 1 := by
    have h1 := card_insert_of_notMem (show κ ∉ Bf ∪ Af by simp [hκB, hκA])
    rw [← huniv, card_univ, Fintype.card_fin, card_union_of_disjoint hdisj, hcardB] at h1
    omega
  unfold oSum
  rw [← hBf]
  have hinner : ∀ A1 ∈ Bf.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
      (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0)
      = -x * (1 - x) ^ Af.card * ∑ B ∈ Bf.powerset,
          (if (A1 ∩ B).Nonempty then (-1 : ℝ) ^ (A1.card + B.card) * x ^ (A1 ∪ B).card else 0) := by
    intro A1 hA1
    have hA1B : A1 ⊆ Bf := mem_powerset.mp hA1
    rw [huniv, sum_powerset_insert (show κ ∉ Bf ∪ Af by simp [hκB, hκA])]
    have h0 : ∑ A2 ∈ (Bf ∪ Af).powerset,
        (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0) = 0 := by
      refine sum_eq_zero (fun A2 hA2 => ?_)
      have : κ ∉ A2 := fun h => (show κ ∉ Bf ∪ Af by simp [hκB, hκA]) (mem_powerset.mp hA2 h)
      rw [if_neg (fun h => this h.1)]
    rw [h0, zero_add, sum_powerset_union_disj Bf Af hdisj, mul_sum]
    refine sum_congr rfl (fun B hB => ?_)
    have hBB : B ⊆ Bf := mem_powerset.mp hB
    rw [← sum_neg_pow_card Af x, mul_sum, sum_mul]
    refine sum_congr rfl (fun C hC => ?_)
    have hCA : C ⊆ Af := mem_powerset.mp hC
    have hBC : Disjoint B C := disjoint_of_subset_left hBB (disjoint_of_subset_right hCA hdisj)
    have hA1C : Disjoint A1 C := disjoint_of_subset_left hA1B (disjoint_of_subset_right hCA hdisj)
    have hκBC : κ ∉ B ∪ C := by
      simp only [mem_union, not_or]; exact ⟨fun h => hκB (hBB h), fun h => hκA (hCA h)⟩
    have hκ1 : κ ∉ A1 := fun h => hκB (hA1B h)
    have hint : A1 ∩ insert κ (B ∪ C) = A1 ∩ B := by
      ext t; simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨h1, h2 | h2 | h2⟩
        · exact absurd (h2 ▸ h1) hκ1
        · exact ⟨h1, h2⟩
        · exact absurd h2 (disjoint_left.mp hA1C h1)
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inl h2)⟩
    have hcard2 : (insert κ (B ∪ C)).card = B.card + C.card + 1 := by
      rw [card_insert_of_notMem hκBC, card_union_of_disjoint hBC]
    have hU : A1 ∪ insert κ (B ∪ C) = insert κ ((A1 ∪ B) ∪ C) := by ext t; simp
    have hκU : κ ∉ (A1 ∪ B) ∪ C := by simp only [mem_union, not_or]; exact ⟨⟨hκ1, fun h => hκB (hBB h)⟩, fun h => hκA (hCA h)⟩
    have hdisj2 : Disjoint (A1 ∪ B) C := disjoint_union_left.mpr ⟨hA1C, hBC⟩
    have hcardU : (A1 ∪ insert κ (B ∪ C)).card = (A1 ∪ B).card + C.card + 1 := by
      rw [hU, card_insert_of_notMem hκU, card_union_of_disjoint hdisj2]
    rw [hint, hcard2, hcardU]
    simp only [mem_insert_self, true_and]
    split_ifs
    · rw [neg_pow]; ring
    · ring
  rw [sum_congr rfl hinner, ← mul_sum]
  have hov : ∑ A1 ∈ Bf.powerset, ∑ B ∈ Bf.powerset,
      (if (A1 ∩ B).Nonempty then (-1 : ℝ) ^ (A1.card + B.card) * x ^ (A1 ∪ B).card else 0)
      = (1 - x) ^ Bf.card - (1 - 2 * x) ^ Bf.card := by
    rw [← pair_sum_all Bf x, ← pair_sum_disj Bf x, ← sum_sub_distrib]
    refine sum_congr rfl (fun A _ => ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun B _ => ?_)
    by_cases h : (A ∩ B).Nonempty
    · rw [if_pos h, if_neg (fun hd => by
        obtain ⟨t, ht⟩ := h; rw [mem_inter] at ht; exact disjoint_left.mp hd ht.1 ht.2)]; ring
    · rw [if_neg h, if_pos (by rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.mp h)]; ring
  rw [hov, hcardA, hcardB]

end CLT
end LevConjecture
