import LevConjecture.CLT.TwoTime.Cuts

/-!
# Two-time estimate, part 11: exact fibre comparisons by shifting a cut

`card_fib_shift`: if adding `δ·1_U` to the profile turns constraint `Q` into `Q'` on the fibre over `v`, and
`U` cuts no small atom, then the two fibres have the same size.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem card_fib_shift {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (Q Q' : (Fin n → G) → Prop) [DecidablePred Q] [DecidablePred Q']
    (hQ'shift : ∀ f c, Q' (fun x => f x + c) ↔ Q' f)
    (hQ'loc : ∀ f f', (∀ x ∈ K, f x = f' x) → (Q' f ↔ Q' f'))
    (S : Finset (Fin a)) (v : Fin a → G) (U : Finset (Fin n)) (δ : G)
    (hUS : ∀ l ∈ S, (elt K k0 (l.val + 1) ∈ U ↔ elt K k0 l.val ∈ U))
    (hQQ' : ∀ y : Fin a → G, (∀ i ∈ S, y i = v i) →
      (Q (pre K y) ↔ Q' (fun x => pre K y x + ind U δ x))) :
    (fib (univ.filter (fun y : Fin a → G => Q (pre K y))) S v).card
      = (fib (univ.filter (fun y : Fin a → G => Q' (pre K y))) S v).card := by
  obtain ⟨w, hw, hwl⟩ := pre_surj K hK k0 hk0 hk00 (ind U δ)
  have hwS : ∀ l ∈ S, w l = 0 := by
    intro l hl
    rw [hwl l]
    unfold ind
    by_cases h : elt K k0 (l.val + 1) ∈ U
    · rw [if_pos h, if_pos ((hUS l hl).mp h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h ((hUS l hl).mpr h')), sub_self]
  unfold fib
  refine card_nbij' (fun y => y + w) (fun z => z - w) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨?_, fun i hi => by simp [hy.2 i hi, hwS i hi]⟩
    have h1 := (hQQ' y hy.2).mp hy.1
    rw [hQ'loc _ (fun x => (fun x => pre K y x + ind U δ x) x + (-ind U δ k0))
      (fun x hx => by simp only [pre_add, hw x hx]; abel), hQ'shift]
    exact h1
  · intro z hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    have hS : ∀ i ∈ S, (z - w) i = v i := fun i hi => by simp [hz.2 i hi, hwS i hi]
    refine ⟨?_, hS⟩
    rw [hQQ' (z - w) hS]
    rw [hQ'loc _ (fun x => pre K z x + ind U δ k0) (fun x hx => by simp only [pre_sub, hw x hx]; abel),
      hQ'shift]
    exact hz.1
  · intro y _; simp
  · intro z _; simp

/-- **(M1) closure shift.** If `U` contains `A1`, avoids `β, κ, j', j`, does not split `A2`, and cuts no small
atom, the time and ghost fibres over every `v` have equal size. -/
theorem card_fib_M1 {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hβK : β ∈ K) (hκK : κ ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K)
    (S : Finset (Fin a)) (iκ ij : Fin a) (hiκ : iκ ∈ S) (hij : ij ∈ S)
    (hκ : ∀ y : Fin a → G, pre K y κ = pre K y β + y iκ)
    (hj : ∀ y : Fin a → G, pre K y j = pre K y j' + y ij)
    (U : Finset (Fin n)) (hA1U : A1 ⊆ U) (hβU : β ∉ U) (hκU : κ ∉ U) (hj'U : j' ∉ U) (hjU : j ∉ U)
    (hA2U : ∀ s ∈ A2, ∀ t ∈ A2, (s ∈ U ↔ t ∈ U))
    (hUS : ∀ l ∈ S, (elt K k0 (l.val + 1) ∈ U ↔ elt K k0 l.val ∈ U)) (v : Fin a → G) :
    (fib (H1set K κ A1 A2) S v).card = (fib (H2set K β κ j' j A1 A2) S v).card := by
  unfold H1set H2set
  refine card_fib_shift K hK k0 hk0 hk00 (P1f κ A1 A2) (P2f β κ j' j A1 A2)
    (fun f c => by
      have := P2f_shift β κ j' j A1 A2 f c
      rw [← this]; apply Iff.of_eq; congr 1; funext x; exact add_comm _ _)
    (P2f_loc β κ j' j A1 A2 K hA1K hA2K hβK hκK hj'K hjK) S v U (v ij - v iκ) hUS ?_
  intro y hy
  unfold P1f P2f ind
  simp only []
  rw [if_neg hκU, if_neg hβU, if_neg hj'U, if_neg hjU]
  simp only [add_zero]
  have hd : pre K y j - pre K y j' - (pre K y κ - pre K y β) = v ij - v iκ := by
    rw [hκ y, hj y, hy iκ hiκ, hy ij hij]; abel
  rw [hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
    · rw [if_pos (hA1U hs), h1 s hs]
    · by_cases hsU : s ∈ U
      · rw [if_pos hsU, if_pos ((hA2U s hs t ht).mp hsU), h2 s hs t ht]
      · rw [if_neg hsU, if_neg (fun h => hsU ((hA2U s hs t ht).mpr h)), h2 s hs t ht]
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
    · have := h1 s hs; rw [if_pos (hA1U hs)] at this; exact add_right_cancel this
    · have := h2 s hs t ht
      by_cases hsU : s ∈ U
      · rw [if_pos hsU, if_pos ((hA2U s hs t ht).mp hsU)] at this; exact add_right_cancel this
      · rw [if_neg hsU, if_neg (fun h => hsU ((hA2U s hs t ht).mpr h))] at this; simpa using this

/-- Translating by the atom vector of a profile `g` maps fibres over `v` to fibres over `v + ∂g`. -/
theorem card_fib_prof {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (Q Q' : (Fin n → G) → Prop) [DecidablePred Q] [DecidablePred Q']
    (hQ'shift : ∀ f c, Q' (fun x => f x + c) ↔ Q' f)
    (hQ'loc : ∀ f f', (∀ x ∈ K, f x = f' x) → (Q' f ↔ Q' f'))
    (S : Finset (Fin a)) (v v' : Fin a → G) (g : Fin n → G)
    (hv' : ∀ l ∈ S, v' l = v l + (g (elt K k0 (l.val + 1)) - g (elt K k0 l.val)))
    (hQQ' : ∀ y : Fin a → G, (∀ i ∈ S, y i = v i) →
      (Q (pre K y) ↔ Q' (fun x => pre K y x + g x))) :
    (fib (univ.filter (fun y : Fin a → G => Q (pre K y))) S v).card
      = (fib (univ.filter (fun y : Fin a → G => Q' (pre K y))) S v').card := by
  obtain ⟨w, hw, hwl⟩ := pre_surj K hK k0 hk0 hk00 g
  unfold fib
  refine card_nbij' (fun y => y + w) (fun z => z - w) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨?_, fun i hi => by simp [hy.2 i hi, hwl i, hv' i hi]⟩
    have h1 := (hQQ' y hy.2).mp hy.1
    rw [hQ'loc _ (fun x => (fun x => pre K y x + g x) x + (-g k0))
      (fun x hx => by simp only [pre_add, hw x hx]; abel), hQ'shift]
    exact h1
  · intro z hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    have hS : ∀ i ∈ S, (z - w) i = v i := fun i hi => by
      simp only [Pi.sub_apply, hz.2 i hi, hwl i, hv' i hi]; abel
    refine ⟨?_, hS⟩
    rw [hQQ' (z - w) hS]
    rw [hQ'loc _ (fun x => pre K z x + g k0) (fun x hx => by simp only [pre_sub, hw x hx]; abel),
      hQ'shift]
    exact hz.1
  · intro y _; simp
  · intro z _; simp

/-- **(M2) leaf swap.** If `κ, j ∉ A2` and no small atom other than the `κ`- and `j`-atoms touches `κ` or `j`,
the ghost fibre over `v` equals the time fibre over `v` with the two singleton coordinates exchanged. -/
theorem card_fib_M2 {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (hk0 : k0 ∈ K)
    (hk00 : cntBelow K k0 = 0) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (hA1K : A1 ⊆ K) (hA2K : A2 ⊆ K) (hβK : β ∈ K) (hκK : κ ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K)
    (S : Finset (Fin a)) (iκ ij : Fin a) (hiκ : iκ ∈ S) (hij : ij ∈ S) (hne : iκ ≠ ij)
    (hκ : ∀ y : Fin a → G, pre K y κ = pre K y β + y iκ)
    (hj : ∀ y : Fin a → G, pre K y j = pre K y j' + y ij)
    (hβκ : β ≠ κ) (hβj : β ≠ j) (hj'κ : j' ≠ κ) (hj'j : j' ≠ j) (hκj : κ ≠ j)
    (hA1κ : κ ∉ A1) (hA1j : j ∉ A1) (hA2κ : κ ∉ A2) (hA2j : j ∉ A2)
    (heltκ : elt K k0 (iκ.val + 1) = κ) (heltβ : elt K k0 iκ.val = β)
    (heltj : elt K k0 (ij.val + 1) = j) (heltj' : elt K k0 ij.val = j')
    (hS : ∀ l ∈ S, l ≠ iκ → l ≠ ij → elt K k0 (l.val + 1) ≠ κ ∧ elt K k0 (l.val + 1) ≠ j
      ∧ elt K k0 l.val ≠ κ ∧ elt K k0 l.val ≠ j)
    (v : Fin a → G) :
    (fib (H1set K κ A1 A2) S (fun i => v (Equiv.swap iκ ij i))).card
      = (fib (H2set K β κ j' j A1 A2) S v).card := by
  unfold H1set H2set
  obtain ⟨g, hgκ, hgj, hgo⟩ : ∃ g : Fin n → G, g κ = v iκ - v ij ∧ g j = v ij - v iκ
      ∧ ∀ s, s ≠ κ → s ≠ j → g s = 0 :=
    ⟨fun x => (if x = κ then v iκ - v ij else 0) + (if x = j then v ij - v iκ else 0),
      by simp [hκj], by simp [Ne.symm hκj], fun s h1 h2 => by simp [h1, h2]⟩
  refine card_fib_prof K hK k0 hk0 hk00 (P1f κ A1 A2) (P2f β κ j' j A1 A2)
    (fun f c => by
      have := P2f_shift β κ j' j A1 A2 f c
      rw [← this]; apply Iff.of_eq; congr 1; funext x; exact add_comm _ _)
    (P2f_loc β κ j' j A1 A2 K hA1K hA2K hβK hκK hj'K hjK) S _ v g ?_ ?_
  · intro l hl
    by_cases h1 : l = iκ
    · subst h1
      rw [heltκ, heltβ, Equiv.swap_apply_left, hgκ, hgo β hβκ hβj]; abel
    · by_cases h2 : l = ij
      · subst h2
        rw [heltj, heltj', Equiv.swap_apply_right, hgj, hgo j' hj'κ hj'j]; abel
      · obtain ⟨a1, a2, a3, a4⟩ := hS l hl h1 h2
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hgo _ a1 a2, hgo _ a3 a4]; abel
  · intro y hy
    have hyκ : y iκ = v ij := by rw [hy iκ hiκ, Equiv.swap_apply_left]
    have hyj : y ij = v iκ := by rw [hy ij hij, Equiv.swap_apply_right]
    unfold P1f P2f
    simp only []
    rw [hgo β hβκ hβj, hgo j' hj'κ hj'j, hgκ, hgj]
    have hd : pre K y j + (v ij - v iκ) - (pre K y j' + 0)
        - (pre K y κ + (v iκ - v ij) - (pre K y β + 0)) = v ij - v iκ := by
      rw [hκ y, hj y, hyκ, hyj]; abel
    rw [hd]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
      · rw [hgo s (fun h => hA1κ (h ▸ hs)) (fun h => hA1j (h ▸ hs)), h1 s hs]; abel
      · rw [hgo s (fun h => hA2κ (h ▸ hs)) (fun h => hA2j (h ▸ hs)),
          hgo t (fun h => hA2κ (h ▸ ht)) (fun h => hA2j (h ▸ ht)), h2 s hs t ht]
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs => ?_, fun s hs t ht => ?_⟩
      · have := h1 s hs
        rw [hgo s (fun h => hA1κ (h ▸ hs)) (fun h => hA1j (h ▸ hs))] at this
        rw [← sub_eq_zero] at this ⊢; rw [← this]; abel
      · have := h2 s hs t ht
        rwa [hgo s (fun h => hA2κ (h ▸ hs)) (fun h => hA2j (h ▸ hs)),
          hgo t (fun h => hA2κ (h ▸ ht)) (fun h => hA2j (h ▸ ht)), add_zero, add_zero] at this

theorem Esm_eq_of_fib (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H H' : Finset (Fin k → G)) (h : ∀ v, (fib H S v).card = (fib H' S v).card) :
    Esm e L S H = Esm e L S H' := by
  unfold Esm
  congr 1
  refine sum_congr rfl (fun d _ => ?_)
  exact_mod_cast h (fun i => blockSum e d i.succ)

theorem Esm_eq_of_fib_swap (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H H' : Finset (Fin k → G)) {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S)
    (hw : typeOf L a.succ = typeOf L b.succ)
    (h : ∀ v, (fib H S (fun i => v (Equiv.swap a b i))).card = (fib H' S v).card) :
    Esm e L S H = Esm e L S H' := by
  unfold Esm
  congr 1
  have hw' : mtype L S a.succ = mtype L S b.succ := by
    rw [mtype_succ_of_mem L S ha, mtype_succ_of_mem L S hb, hw]
  rw [sum_typed_swap (mtype L S) a.succ b.succ hw']
  refine sum_congr rfl (fun d _ => ?_)
  have hsucc : ∀ i : Fin k, Equiv.swap a.succ b.succ i.succ = (Equiv.swap a b i).succ := by
    intro i
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
          (fun h => hia (Fin.succ_injective _ h)) (fun h => hib (Fin.succ_injective _ h))]
  have := h (fun i => blockSum e d i.succ)
  have hv : (fun i => blockSum e (fun x => Equiv.swap a.succ b.succ (d x)) i.succ)
      = (fun i => (fun i => blockSum e d i.succ) (Equiv.swap a b i)) := by
    funext i; rw [blockSum_comp_swap, hsucc]
  have hf : ∀ (H : Finset (Fin k → G)) (u : Fin k → G),
      H.filter (fun y => ∀ i ∈ S, y i = u i) = fib H S u := fun _ _ => rfl
  show ((H.filter (fun y => ∀ i ∈ S, y i = blockSum e (fun x => Equiv.swap a.succ b.succ (d x)) i.succ)).card : ℝ)
    = ((H'.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card : ℝ)
  rw [hf H, hf H', hv]
  exact_mod_cast this

/-- **O-class: the ghost event is empty.** -/
theorem WtG_O_zero (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ ≠ j) (A1 A2 : Finset (Fin n)) (s : Fin n)
    (hs1 : s ∈ A1) (hs2 : s ∈ A2) (hκ2 : κ ∈ A2) : WtG (σ : Fin n → G) κ j A1 A2 = 0 := by
  unfold WtG
  have hA2 : A2 ≠ ∅ := ne_empty_of_mem hs2
  by_cases h1 : ∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ)
  · by_cases h2 : Ccon (σ : Fin n → G) A2
    · exfalso
      have e1 := h1 s hs1
      have e2 := h2 s hs2 κ hκ2
      rw [e2] at e1
      have : (σ : Fin n → G) j = (σ : Fin n → G) κ := by
        have := congrArg (fun t => t - psum (σ : Fin n → G) κ) e1
        simp only [sub_self, add_sub_cancel_left] at this
        exact (sub_eq_zero.mp this.symm)
      exact hκj (σ.injective this).symm
    · rw [if_neg hA2, if_neg h2]; simp
  · rw [if_neg h1]; simp

end CLT
end LevConjecture
