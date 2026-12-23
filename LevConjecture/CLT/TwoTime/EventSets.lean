import LevConjecture.CLT.TwoTime.Ghost

/-!
# Two-time estimate, part 8: the time and ghost events as atom-sum events

Any translation-invariant predicate of the partial sums that only looks at cut points `K` is the atom-sum
event `pre K (atomSums (Llab K) σ) ∈ ·` (`event_iff_pre`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem cntBelow_min' (K : Finset (Fin n)) (h : K.Nonempty) : cntBelow K (K.min' h) = 0 := by
  unfold cntBelow
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  exact not_lt.mpr (K.min'_le x hx)

/-- Translation-invariant, `K`-local predicates of the partial sums are atom-sum events. -/
theorem event_iff_pre (σ : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (P : (Fin n → G) → Prop) (hP : ∀ f c, P (fun x => c + f x) ↔ P f)
    (hloc : ∀ f f', (∀ x ∈ K, f x = f' x) → (P f ↔ P f')) :
    P (psum (σ : Fin n → G)) ↔ P (pre K (atomSums (Llab (k := a) K) σ)) := by
  have hne : K.Nonempty := by rw [← card_pos, hK]; omega
  have h1 := hloc (psum (σ : Fin n → G))
    (fun x => psum (σ : Fin n → G) (K.min' hne) + pre K (atomSums (Llab (k := a) K) σ) x)
    (fun x hx => psum_eq_pre σ K hK _ (K.min'_mem hne) (cntBelow_min' K hne) x hx)
  rw [h1, hP]

theorem psum_prev (σ : Fin n → G) (x : Fin n) (hx : 0 < x.val) :
    psum σ x = psum σ ⟨x.val - 1, by omega⟩ + σ x := by
  unfold psum
  have : univ.filter (fun q : Fin n => q ≤ x)
      = insert x (univ.filter (fun q : Fin n => q ≤ ⟨x.val - 1, by omega⟩)) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp [Fin.le_def]; omega), add_comm]

/-- Time-event predicate on partial-sum values. -/
def P1f (κ : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) : Prop :=
  (∀ s ∈ A1, f s = f κ) ∧ (∀ s ∈ A2, ∀ t ∈ A2, f s = f t)

/-- Ghost-event predicate on partial-sum values (`β = κ − 1`, `j' = j − 1`). -/
def P2f (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) : Prop :=
  (∀ s ∈ A1, f s = f κ + ((f j - f j') - (f κ - f β))) ∧ (∀ s ∈ A2, ∀ t ∈ A2, f s = f t)

instance (κ : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) : Decidable (P1f κ A1 A2 f) := by
  unfold P1f; infer_instance

instance (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) :
    Decidable (P2f β κ j' j A1 A2 f) := by
  unfold P2f; infer_instance

theorem P1f_shift (κ : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) (c : G) :
    P1f κ A1 A2 (fun x => c + f x) ↔ P1f κ A1 A2 f := by
  unfold P1f; simp only [add_right_inj]

theorem P2f_shift (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) (f : Fin n → G) (c : G) :
    P2f β κ j' j A1 A2 (fun x => c + f x) ↔ P2f β κ j' j A1 A2 f := by
  unfold P2f
  have : ∀ x y z w v : G, (c + x = c + y + ((c + z - (c + w)) - (c + y - (c + v))))
      ↔ (x = y + ((z - w) - (y - v))) := by
    intro x y z w v
    have e : c + y + ((c + z - (c + w)) - (c + y - (c + v))) = c + (y + ((z - w) - (y - v))) := by abel
    rw [e, add_right_inj]
  simp only [this, add_right_inj]

theorem P1f_loc (κ : Fin n) (A1 A2 K : Finset (Fin n)) (hA1 : A1 ⊆ K) (hA2 : A2 ⊆ K) (hκ : κ ∈ K)
    (f f' : Fin n → G) (h : ∀ x ∈ K, f x = f' x) : P1f κ A1 A2 f ↔ P1f κ A1 A2 f' := by
  unfold P1f
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => by rw [← h s (hA1 hs), ← h κ hκ]; exact h1 s hs,
      fun s hs t ht => by rw [← h s (hA2 hs), ← h t (hA2 ht)]; exact h2 s hs t ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => by rw [h s (hA1 hs), h κ hκ]; exact h1 s hs,
      fun s hs t ht => by rw [h s (hA2 hs), h t (hA2 ht)]; exact h2 s hs t ht⟩

theorem P2f_loc (β κ j' j : Fin n) (A1 A2 K : Finset (Fin n)) (hA1 : A1 ⊆ K) (hA2 : A2 ⊆ K)
    (hβ : β ∈ K) (hκ : κ ∈ K) (hj' : j' ∈ K) (hj : j ∈ K)
    (f f' : Fin n → G) (h : ∀ x ∈ K, f x = f' x) : P2f β κ j' j A1 A2 f ↔ P2f β κ j' j A1 A2 f' := by
  unfold P2f
  rw [h β hβ, h κ hκ, h j' hj', h j hj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => by rw [← h s (hA1 hs)]; exact h1 s hs,
      fun s hs t ht => by rw [← h s (hA2 hs), ← h t (hA2 ht)]; exact h2 s hs t ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s hs => by rw [h s (hA1 hs)]; exact h1 s hs,
      fun s hs t ht => by rw [h s (hA2 hs), h t (hA2 ht)]; exact h2 s hs t ht⟩

/-- Atom-sum target sets of the two events on the common cut set `K`. -/
def H1set {a : ℕ} (K : Finset (Fin n)) (κ : Fin n) (A1 A2 : Finset (Fin n)) : Finset (Fin a → G) :=
  univ.filter (fun y => P1f κ A1 A2 (pre K y))

def H2set {a : ℕ} (K : Finset (Fin n)) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n)) :
    Finset (Fin a → G) :=
  univ.filter (fun y => P2f β κ j' j A1 A2 (pre K y))

/-- The straddling summand as a difference of two atom-sum event counts on the common cut set. -/
theorem strad_term_eq (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j) (A1 A2 : Finset (Fin n))
    (hA1 : A1 ⊆ before κ) (hA2 : A2 ≠ ∅) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hβK : (⟨κ.val - 1, by omega⟩ : Fin n) ∈ K) (hκK : κ ∈ K)
    (hj'K : (⟨j.val - 1, by omega⟩ : Fin n) ∈ K) (hjK : j ∈ K) :
    ∑ σ : Fin n ≃ G, (Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
        - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2)
      = ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
        - ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ
            ∈ H2set K ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2)).card : ℝ) := by
  rw [sum_sub_distrib, sum_Wt_swap κ j hκj A1 A2 hA1]
  congr 1
  · rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl (fun σ _ => ?_)
    unfold Wt
    rw [if_neg hA2]
    have hiff := event_iff_pre σ K hK (P1f κ A1 A2) (P1f_shift κ A1 A2)
      (P1f_loc κ A1 A2 K hA1K hA2K hκK)
    have hmem : atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2 ↔ P1f κ A1 A2 (psum (σ : Fin n → G)) := by
      unfold H1set; rw [mem_filter]; exact ⟨fun h => hiff.mpr h.2, fun h => ⟨mem_univ _, hiff.mp h⟩⟩
    by_cases hP : P1f κ A1 A2 (psum (σ : Fin n → G))
    · rw [if_pos (hmem.mpr hP)]
      obtain ⟨h1, h2⟩ := hP
      rw [if_pos h1, if_pos (show Ccon (σ : Fin n → G) A2 from h2)]; norm_num
    · rw [if_neg (fun h => hP (hmem.mp h))]
      unfold P1f at hP
      by_cases h1 : ∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ
      · rw [if_pos h1, if_neg (show ¬ Ccon (σ : Fin n → G) A2 from fun h2 => hP ⟨h1, h2⟩)]; norm_num
      · rw [if_neg h1]; norm_num
  · rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl (fun σ _ => ?_)
    unfold WtG
    rw [if_neg hA2]
    have hiff := event_iff_pre σ K hK (P2f ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2)
      (P2f_shift _ κ _ j A1 A2)
      (P2f_loc _ κ _ j A1 A2 K hA1K hA2K hβK hκK hj'K hjK)
    have hmem : atomSums (Llab (k := a) K) σ ∈ H2set K ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2
        ↔ P2f ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2 (psum (σ : Fin n → G)) := by
      unfold H2set; rw [mem_filter]; exact ⟨fun h => hiff.mpr h.2, fun h => ⟨mem_univ _, hiff.mp h⟩⟩
    have hσj := psum_prev (σ : Fin n → G) j (by have := Fin.lt_def.mp hκj; omega)
    have hσκ := psum_prev (σ : Fin n → G) κ hκ
    have hj : psum (σ : Fin n → G) j - psum (σ : Fin n → G) ⟨j.val - 1, by omega⟩ = (σ : Fin n → G) j := by
      rw [hσj]; abel
    have hk : psum (σ : Fin n → G) κ - psum (σ : Fin n → G) ⟨κ.val - 1, by omega⟩ = (σ : Fin n → G) κ := by
      rw [hσκ]; abel
    have hP2 : P2f ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2 (psum (σ : Fin n → G))
        ↔ (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
          ∧ Ccon (σ : Fin n → G) A2 := by
      unfold P2f Ccon; rw [hj, hk]
    by_cases hP : P2f ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j A1 A2 (psum (σ : Fin n → G))
    · rw [if_pos (hmem.mpr hP)]
      obtain ⟨h1, h2⟩ := hP2.mp hP
      rw [if_pos h1, if_pos h2]; norm_num
    · rw [if_neg (fun h => hP (hmem.mp h))]
      by_cases h1 : ∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ)
      · rw [if_pos h1, if_neg (fun h2 => hP (hP2.mpr ⟨h1, h2⟩))]; norm_num
      · rw [if_neg h1]; norm_num

end CLT
end LevConjecture
