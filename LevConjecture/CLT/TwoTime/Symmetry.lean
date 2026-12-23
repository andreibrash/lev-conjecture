import LevConjecture.CLT.TwoTime.Events

/-!
# Two-time estimate, part 6: class-swap symmetry of uniform labelings

Exchanging the names of two classes of equal size is a bijection on the labelings of a type, so expectations
over uniform labelings are invariant (`sum_typed_swap`). Consequence (`Esm_eq_of_fibre`): if the fibres of two
atom-sum sets correspond under the exchange of two singleton small atoms, their `Esm` agree.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem typeOf_comp_swap {K : ℕ} (d : Fin n → Fin K) (a b : Fin K) :
    typeOf (fun x => Equiv.swap a b (d x)) = fun i => typeOf d (Equiv.swap a b i) := by
  funext i
  unfold typeOf
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; rw [← h, Equiv.swap_apply_self]
  · intro h; rw [h, Equiv.swap_apply_self]

theorem blockSum_comp_swap (e : Fin n ≃ G) {K : ℕ} (d : Fin n → Fin K) (a b i : Fin K) :
    blockSum e (fun x => Equiv.swap a b (d x)) i = blockSum e d (Equiv.swap a b i) := by
  unfold blockSum
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; rw [← h, Equiv.swap_apply_self]
  · intro h; rw [h, Equiv.swap_apply_self]

theorem sum_typed_swap {K : ℕ} (w : Fin K → ℕ) (a b : Fin K) (hab : w a = w b)
    (f : (Fin n → Fin K) → ℝ) :
    ∑ d ∈ univ.filter (fun d : Fin n → Fin K => typeOf d = w), f d
      = ∑ d ∈ univ.filter (fun d : Fin n → Fin K => typeOf d = w), f (fun x => Equiv.swap a b (d x)) := by
  have hw : ∀ i, w (Equiv.swap a b i) = w i := by
    intro i
    by_cases hia : i = a
    · subst hia; rw [Equiv.swap_apply_left, hab]
    · by_cases hib : i = b
      · subst hib; rw [Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  refine sum_nbij' (fun d x => Equiv.swap a b (d x)) (fun d x => Equiv.swap a b (d x)) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    rw [typeOf_comp_swap, hd]
    funext i; exact hw i
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    rw [typeOf_comp_swap, hd]
    funext i; exact hw i
  · intro d _; funext x; simp
  · intro d _; funext x; simp
  · intro d _
    congr 1
    funext x; simp


theorem mtype_succ_of_mem {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k)) {a : Fin k}
    (ha : a ∈ S) : mtype L S a.succ = typeOf L a.succ := by
  simp [mtype, mergedType, ha]

/-- **Class-swap symmetry of `Esm`.** Exchanging two small atoms of equal size (and the corresponding
coordinates of the target set) leaves the expected fibre unchanged. -/
theorem Esm_swap (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H : Finset (Fin k → G)) {a b : Fin k} (ha : a ∈ S) (hb : b ∈ S)
    (hw : typeOf L a.succ = typeOf L b.succ) :
    Esm e L S (H.image (fun y => fun i => y (Equiv.swap a b i))) = Esm e L S H := by
  unfold Esm
  congr 1
  have hw' : mtype L S a.succ = mtype L S b.succ := by
    rw [mtype_succ_of_mem L S ha, mtype_succ_of_mem L S hb, hw]
  rw [sum_typed_swap (mtype L S) a.succ b.succ hw']
  refine sum_congr rfl (fun d _ => ?_)
  congr 1
  have hS : ∀ i, i ∈ S ↔ Equiv.swap a b i ∈ S := by
    intro i
    by_cases hia : i = a
    · subst hia; simp [ha, hb]
    · by_cases hib : i = b
      · subst hib; simp [ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hsucc : ∀ i : Fin k, Equiv.swap a.succ b.succ i.succ = (Equiv.swap a b i).succ := by
    intro i
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
          (fun h => hia (Fin.succ_injective _ h)) (fun h => hib (Fin.succ_injective _ h))]
  refine card_nbij' (fun y i => y (Equiv.swap a b i)) (fun y i => y (Equiv.swap a b i)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_image] at hy ⊢
    obtain ⟨⟨z, hz, rfl⟩, hy2⟩ := hy
    refine ⟨by simpa using hz, fun i hi => ?_⟩
    have := hy2 (Equiv.swap a b i) ((hS i).mp hi)
    simp only [Equiv.swap_apply_self] at this ⊢
    rw [this, blockSum_comp_swap, hsucc, Equiv.swap_apply_self]
  · intro y hy
    simp only [mem_coe, mem_filter, mem_image] at hy ⊢
    refine ⟨⟨y, hy.1, rfl⟩, fun i hi => ?_⟩
    rw [hy.2 _ ((hS i).mp hi), blockSum_comp_swap, hsucc]
  · intro y _; funext i; simp
  · intro y _; funext i; simp

end CLT
end LevConjecture
