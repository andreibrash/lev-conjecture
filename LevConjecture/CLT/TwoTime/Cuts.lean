import LevConjecture.CLT.TwoTime.Fibres

/-!
# Two-time estimate, part 10: realizing prescribed small-atom sums by cuts

`elt K r` is the `r`-th cut point. Every function on the cut points (normalized at the first one) is the
prefix-sum profile of some atom vector (`pre_surj`). Consequently (`reach_of_cuts`): if for every small atom
`i ∈ S` there is a set `U_i` of positions whose indicator satisfies the constraint and whose boundary meets
the small atoms exactly in `i`, then every value of the small-atom sums is reachable.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The `r`-th cut point (junk beyond the range). -/
noncomputable def elt (K : Finset (Fin n)) (k0 : Fin n) (r : ℕ) : Fin n :=
  if h : r < K.card then Classical.choose (cntBelow_surj K r h) else k0

theorem elt_mem (K : Finset (Fin n)) (k0 : Fin n) (r : ℕ) (h : r < K.card) : elt K k0 r ∈ K := by
  unfold elt; rw [dif_pos h]; exact (Classical.choose_spec (cntBelow_surj K r h)).1

theorem cntBelow_elt (K : Finset (Fin n)) (k0 : Fin n) (r : ℕ) (h : r < K.card) :
    cntBelow K (elt K k0 r) = r := by
  unfold elt; rw [dif_pos h]; exact (Classical.choose_spec (cntBelow_surj K r h)).2

theorem cntBelow_injOn (K : Finset (Fin n)) {x x' : Fin n} (hx : x ∈ K) (hx' : x' ∈ K)
    (h : cntBelow K x = cntBelow K x') : x = x' := by
  rcases lt_trichotomy x x' with h' | h' | h'
  · exact absurd h (ne_of_lt (cntBelow_strictMono K hx hx' h'))
  · exact h'
  · exact absurd h (ne_of_gt (cntBelow_strictMono K hx' hx h'))

theorem elt_cntBelow (K : Finset (Fin n)) (k0 : Fin n) {x : Fin n} (hx : x ∈ K) :
    elt K k0 (cntBelow K x) = x :=
  cntBelow_injOn K (elt_mem K k0 _ (cntBelow_lt K hx)) hx (cntBelow_elt K k0 _ (cntBelow_lt K hx))

theorem sum_filter_lt_fin {a : ℕ} (F : ℕ → G) (r : ℕ) (hr : r ≤ a) :
    ∑ l ∈ univ.filter (fun l : Fin a => l.val < r), F l.val = ∑ i ∈ range r, F i := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < r then F i else 0)]
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range]; omega

/-- Every profile on the cut points, normalized at the first one, is realized by an atom vector. -/
theorem pre_surj {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (f : Fin n → G) :
    ∃ y : Fin a → G, (∀ x ∈ K, pre K y x = f x - f k0)
      ∧ ∀ l : Fin a, y l = f (elt K k0 (l.val + 1)) - f (elt K k0 l.val) := by
  refine ⟨fun l => f (elt K k0 (l.val + 1)) - f (elt K k0 l.val), fun x hx => ?_, fun l => rfl⟩
  unfold pre
  have hr : cntBelow K x ≤ a := by have := cntBelow_lt K hx; omega
  rw [sum_filter_lt_fin (fun i => f (elt K k0 (i + 1)) - f (elt K k0 i)) _ hr,
    sum_range_sub (fun i => f (elt K k0 i)), elt_cntBelow K k0 hx]
  have : elt K k0 0 = k0 := by
    have := elt_cntBelow K k0 hk0; rwa [hk00] at this
  rw [this]

/-- Indicator profile of a set of positions. -/
def ind (U : Finset (Fin n)) (g : G) : Fin n → G := fun x => if x ∈ U then g else 0

/-- **Reachability from cuts.** `Q` is an additive, translation-invariant, `K`-local constraint on profiles.
If each small atom `i ∈ S` has a cut `U i` (not containing the first cut point) satisfying `Q` and whose
boundary meets the small atoms exactly at `i`, then every small-atom value vector is reachable. -/
theorem reach_of_cuts {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (Q : (Fin n → G) → Prop) [DecidablePred Q]
    (hQ0 : Q 0) (hQadd : ∀ f f', Q f → Q f' → Q (f + f'))
    (hQshift : ∀ f c, Q (fun x => f x + c) ↔ Q f)
    (hQloc : ∀ f f', (∀ x ∈ K, f x = f' x) → (Q f ↔ Q f'))
    (S : Finset (Fin a)) (U : Fin a → Finset (Fin n)) (hU0 : ∀ i ∈ S, k0 ∉ U i)
    (hUQ : ∀ i ∈ S, ∀ g : G, Q (ind (U i) g))
    (hUb : ∀ i ∈ S, ∀ l ∈ S, ((elt K k0 (l.val + 1) ∈ U i) ↔ (elt K k0 l.val ∈ U i)) ↔ l ≠ i)
    (hUdir : ∀ i ∈ S, elt K k0 (i.val + 1) ∈ U i)
    (v : Fin a → G) :
    (fib (univ.filter (fun y : Fin a → G => Q (pre K y))) S v).Nonempty := by
  classical
  set f : Fin n → G := fun x => ∑ i ∈ S, ind (U i) (v i) x with hf
  have hQf : Q f := by
    have : ∀ T ⊆ S, Q (fun x => ∑ i ∈ T, ind (U i) (v i) x) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp only [sum_empty]; exact hQ0
      | insert i T hi ih =>
        intro hT
        have h1 := hUQ i (hT (mem_insert_self i T)) (v i)
        have h2 := ih (fun x hx => hT (mem_insert_of_mem hx))
        have := hQadd _ _ h1 h2
        convert this using 1
        funext x; simp [sum_insert hi]
    exact this S (subset_refl _)
  obtain ⟨y, hy, hyl⟩ := pre_surj K hK k0 hk0 hk00 f
  refine ⟨y, ?_⟩
  unfold fib
  rw [mem_filter, mem_filter]
  refine ⟨⟨mem_univ _, ?_⟩, fun l hl => ?_⟩
  · rw [hQloc _ (fun x => f x + (-f k0)) (fun x hx => by rw [hy x hx]; abel), hQshift]
    exact hQf
  · rw [hyl l, hf]
    simp only
    rw [← sum_sub_distrib]
    rw [sum_eq_single l]
    · unfold ind
      have hb := (hUb l hl l hl)
      have hd := hUdir l hl
      have : ¬ (elt K k0 l.val ∈ U l) := by
        intro h; exact (hb.mp ⟨fun _ => h, fun _ => hd⟩) rfl
      rw [if_pos hd, if_neg this, sub_zero]
    · intro i hi hil
      unfold ind
      have hb := (hUb i hi l hl).mpr (Ne.symm hil)
      by_cases h : elt K k0 (l.val + 1) ∈ U i
      · rw [if_pos h, if_pos (hb.mp h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hb.mpr h')), sub_self]
    · intro h; exact absurd hl h


end CLT
end LevConjecture
