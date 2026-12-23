import LevConjecture.CLT.Covariance

/-!
# CLT, part 3: probabilities of block-sum configurations

`lemma2_set`: summing Lemma 2 over a set `H` of target vectors. For a uniformly random labeling of
type `w` (class `0` free), the probability that the vector of class sums `(σ(A_1), …, σ(A_k))` lies
in `H` is `|H| / n^k` up to `|H|` times the error of Lemma 2. Every configuration of the CLT proof
(collisions of times, ghosts, merged classes) is an event of this form once the atoms are chosen as
classes, with `H` the solution set of the linear system.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The error term of Lemma 2. -/
noncomputable def err2 {G : Type*} [Fintype G] {m : ℕ} (k M s : ℕ) : ℝ :=
  ((Fintype.card G : ℝ) ^ k - 1) / (Fintype.card G : ℝ) ^ k *
    (((m : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / m * ((m : ℝ) - (s : ℝ))) / 2))

theorem lemma2_set {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 0 < m) (g : Fin m → G) (hg : Function.Injective g)
    (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = m) (M : ℕ) (hM : ∀ i, M ≤ w i)
    (hs : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m) (H : Finset (Fin k → G)) :
    |((((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => (fun i : Fin k => blockSum g c i.succ) ∈ H)).card : ℝ) / (cnt m (k + 1) w : ℝ)
        - (H.card : ℝ) / (Fintype.card G : ℝ) ^ k)|
      ≤ (H.card : ℝ) * err2 (G := G) (m := m) k M (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card) := by
  set T := univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)
  -- split the event by the value of the class-sum vector
  set F : (Fin m → Fin (k + 1)) → (Fin k → G) := fun c i => blockSum g c i.succ with hF
  have hsplit : ((T.filter (fun c => F c ∈ H)).card : ℝ)
      = ∑ h ∈ H, ((T.filter (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℝ) := by
    have hfib := card_eq_sum_card_fiberwise (s := T.filter (fun c => F c ∈ H)) (t := H) (f := F)
      (fun c hc => (mem_filter.mp hc).2)
    rw [hfib]
    push_cast
    refine sum_congr rfl (fun h hh => ?_)
    congr 2
    ext c
    simp only [mem_filter, funext_iff, hF]
    constructor
    · rintro ⟨⟨hT, _⟩, he⟩; exact ⟨hT, he⟩
    · rintro ⟨hT, he⟩
      refine ⟨⟨hT, ?_⟩, he⟩
      have : (fun i : Fin k => blockSum g c i.succ) = h := funext he
      rw [this]; exact hh
  have hcnt : (0 : ℝ) < cnt m (k + 1) w := by exact_mod_cast cnt_pos m (k + 1) hm w hw
  rw [hsplit, sum_div, show (H.card : ℝ) / (Fintype.card G : ℝ) ^ k
      = ∑ _h ∈ H, 1 / (Fintype.card G : ℝ) ^ k by rw [sum_const, nsmul_eq_mul]; ring,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun h _ => ?_)
  exact lemma2 hm g hg w hw M hM hs h

end CLT
end LevConjecture

namespace LevConjecture
namespace CLT

/-- The vector of atom sums of an ordering for a position labeling `L` (atom `0` is free). -/
def atomSums {G : Type*} [AddCommGroup G] {n k : ℕ} (L : Fin n → Fin (k + 1)) (σ : Fin n ≃ G) :
    Fin k → G :=
  fun i => ∑ q ∈ univ.filter (fun q => L q = i.succ), σ q

/-- **Spread configurations.** If every atom of `L` (including the free one) has at least `M`
positions, the probability that the atom sums of a uniformly random ordering lie in `H` is
`|H|/n^k`, up to `|H|` times the error of Lemma 2. -/
theorem prob_atoms {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (hn : 0 < n) (e : Fin n ≃ G) (L : Fin n → Fin (k + 1)) (M : ℕ) (hM : ∀ i, M ≤ typeOf L i)
    (H : Finset (Fin k → G)) :
    |((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - (H.card : ℝ) / (Fintype.card G : ℝ) ^ k|
      ≤ (H.card : ℝ) * err2 (G := G) (m := n) k M 0 := by
  have hw : ∑ i, typeOf L i = n := typeOf_sum L
  have hcnt : (0 : ℝ) < cnt n (k + 1) (typeOf L) := by exact_mod_cast cnt_pos n (k + 1) hn _ hw
  have hperm : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hE := ordering_to_labeling e L (fun c => (fun i : Fin k => blockSum e c i.succ) ∈ H)
  have hσ : (univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H))
      = univ.filter (fun σ : Fin n ≃ G => (fun i : Fin k => blockSum e (posLabel e L σ) i.succ) ∈ H) := by
    congr 1; ext σ
    have : (fun i : Fin k => blockSum e (posLabel e L σ) i.succ) = atomSums L σ := by
      funext i; rw [blockSum_posLabel]; rfl
    rw [this]
  have hfrac : ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
      = ((((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf L)).filter
          (fun c => (fun i : Fin k => blockSum e c i.succ) ∈ H)).card : ℝ) / (cnt n (k + 1) (typeOf L) : ℝ)) := by
    rw [hσ, div_eq_div_iff hperm.ne' hcnt.ne']
    exact_mod_cast hE
  rw [hfrac]
  have hs : (((univ : Finset (Fin n)).map ⟨e, e.injective⟩)ᶜ.card : ℝ) = 0 := by
    have : (univ : Finset (Fin n)).map ⟨e, e.injective⟩ = univ := by
      ext x; simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, iff_true]
      exact ⟨e.symm x, by simp⟩
    rw [this, compl_univ, card_empty, Nat.cast_zero]
  have h := lemma2_set hn (e : Fin n → G) e.injective (typeOf L) hw M hM (by rw [hs]; positivity) H
  rw [show (((univ : Finset (Fin n)).map ⟨e, e.injective⟩)ᶜ.card : ℕ) = 0 by exact_mod_cast hs] at h
  exact h

end CLT
end LevConjecture
