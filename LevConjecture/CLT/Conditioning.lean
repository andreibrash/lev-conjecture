import LevConjecture.CLT.Configurations

/-!
# CLT, part 4: conditioning on small classes, for arbitrary events

`fiber_pred` generalises `fiber_exact` of the paper's formalization from "each class sum equals a
prescribed target" to an arbitrary predicate `Pr` on the vector of class sums. Fix the classes in `S`
(the small ones) exactly, merging all other classes into `p`. The labelings with a given merged shape
`d` then correspond bijectively to labelings of the merged part. Class sums are preserved: those in
`S` come from `d`, the others from the labeling of the merged part (`glue`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The vector of all class sums. -/
def fullSums {G : Type*} [AddCommGroup G] {n K : ℕ} (g : Fin n → G) (c : Fin n → Fin K) : Fin K → G :=
  fun i => blockSum g c i

/-- Class sums of a labeling `c'` of the merged part, completed by the fixed sums of `d` on `S`. -/
def glue {G : Type*} [AddCommGroup G] {n K m j : ℕ} (e : Fin n → G) (S : Finset (Fin K)) (p : Fin K)
    (d : Fin n → Fin K) (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c' : Fin m → Fin (j + 1)) : Fin K → G :=
  fun i => if hi : i ∈ S then blockSum e d i else blockSum (fun a => e (eD a).1) c' (eL.symm ⟨i, hi⟩)

theorem fullSums_eq_glue {G : Type*} [AddCommGroup G] {n K m j : ℕ} (e : Fin n → G)
    {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S) {d : Fin n → Fin K}
    (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c : Fin n → Fin K) (hc : mergeL S p c = d) :
    fullSums e c = glue e S p d eD eL (restrictL S p d eD eL c) := by
  funext i
  unfold fullSums glue
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, ← hc, blockSum_mergeL e hp c i hi]
  · rw [dite_eq_right hi, blockSum_restrictL e hp eD eL c hc]
    simp

theorem fiber_pred {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (m' : ℕ) (d : Fin n → Fin (k + 1)) (hd : typeOf d = mergedType S p w m')
    (eD : Fin m' ≃ {x // d x = p})
    (Pr : (Fin (k + 1) → G) → Prop) [DecidablePred Pr] :
    ((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ Pr (fullSums e c))).filter (fun c => mergeL S p c = d)).card
      = ((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
          (fun c => Pr (glue e S p d eD eL c))).card := by
  classical
  have hdout : ∀ x, d x ∉ S → d x = p := by
    intro x hx
    by_contra hxp
    have h0 : typeOf d (d x) = 0 := by
      rw [hd]; simp [mergedType, hx, hxp]
    have : 0 < typeOf d (d x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (restrictL S p d eD eL)
    · intro c hc
      rw [Finset.mem_coe] at hc ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨⟨hcw, hcE⟩, hcd⟩ := hc
      refine ⟨?_, ?_⟩
      · funext b
        rw [typeOf_restrictL hp eD eL c hcd b, hcw]
      · rw [← fullSums_eq_glue (e : Fin n → G) hp eD eL c hcd]; exact hcE
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe] at hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact restrictL_injOn hp eD eL c₁ c₂ hc₁.2 hc₂.2 heq
  · apply Finset.card_le_card_of_injOn (extendL S p d eD eL)
    · intro c' hc'
      rw [Finset.mem_coe] at hc' ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      obtain ⟨hcw, hcE⟩ := hc'
      have hm := mergeL_extendL hp hdout eD eL c'
      have hr := restrictL_extendL eD eL c'
      refine ⟨⟨?_, ?_⟩, hm⟩
      · funext i
        by_cases hi : i ∈ S
        · rw [← typeOf_mergeL_mem hp _ i hi, hm, hd]
          simp [mergedType, hi]
        · set b := eL.symm ⟨i, hi⟩
          have hb : (eL b).1 = i := by simp [b]
          rw [← hb, ← typeOf_restrictL hp eD eL _ hm b, hr, hcw]
      · rw [fullSums_eq_glue (e : Fin n → G) hp eD eL _ hm, hr]; exact hcE
    · intro c₁ _ c₂ _ heq
      have := congrArg (restrictL S p d eD eL) heq
      rwa [restrictL_extendL, restrictL_extendL] at this

/-- The glued class-sum vector as a function of the non-free class sums `y` of the merged part:
class `0` of the merged part carries the remaining sum. -/
def glueVec {G : Type*} [AddCommGroup G] {n K j : ℕ} (e : Fin n → G) (S : Finset (Fin K)) (p : Fin K)
    (d : Fin n → Fin K) (eL : Fin (j + 1) ≃ {i // i ∉ S}) (y : Fin j → G) : Fin K → G :=
  fun i => if hi : i ∈ S then blockSum e d i else
    (Fin.cons ((∑ x ∈ univ.filter (fun x => d x = p), e x) - ∑ a, y a) y : Fin (j + 1) → G)
      (eL.symm ⟨i, hi⟩)

theorem glue_eq_glueVec {G : Type*} [AddCommGroup G] {n K m j : ℕ} (e : Fin n → G)
    (S : Finset (Fin K)) (p : Fin K) (d : Fin n → Fin K) (eD : Fin m ≃ {x // d x = p})
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (c' : Fin m → Fin (j + 1)) :
    glue e S p d eD eL c'
      = glueVec e S p d eL (fun a => blockSum (fun a => e (eD a).1) c' a.succ) := by
  funext i
  unfold glue glueVec
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_right hi]
    generalize eL.symm ⟨i, hi⟩ = b
    refine Fin.cases ?_ (fun a => ?_) b
    · rw [Fin.cons_zero]
      have htot : ∑ x ∈ univ.filter (fun x => d x = p), e x = ∑ a, e (eD a).1 := by
        rw [Finset.sum_subtype (univ.filter (fun x => d x = p)) (p := fun x => d x = p)
          (fun x => by simp) e]
        exact (eD.sum_comp (fun x => e x.1)).symm
      have hb := sum_blockSum (fun a => e (eD a).1) c'
      rw [Fin.sum_univ_succ] at hb
      rw [htot, ← hb]; abel
    · rw [Fin.cons_succ]

/-- **Conditioning on the small classes, one merged shape.** The number of labelings of type `w`
with merged shape `d` whose class-sum vector satisfies `Pr` is `X·|H_d|/|G|^j` up to `X·|H_d|` times
the error of Lemma 2 for the merged part (`X` the number of labelings of the merged part,
`H_d` the admissible non-free class sums of the merged part). -/
theorem fiber_pred_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (Pr : (Fin (k + 1) → G) → Prop) [DecidablePred Pr]
    (d : Fin n → Fin (k + 1)) (hd : typeOf d = mergedType S p w m') :
    |((((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ Pr (fullSums e c))).filter (fun c => mergeL S p c = d)).card : ℝ))
        - (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ)
          * ((univ.filter (fun y : Fin j → G => Pr (glueVec e S p d eL y))).card : ℝ)
          / (Fintype.card G : ℝ) ^ j|
      ≤ (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ)
          * (((univ.filter (fun y : Fin j → G => Pr (glueVec e S p d eL y))).card : ℝ)
            * err2 (G := G) (m := m') j M (n - m')) := by
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  have hDcard : Fintype.card {x // d x = p} = m' := by
    rw [Fintype.card_subtype]
    have := congrFun hd p
    simp only [typeOf, mergedType, if_neg hp] at this
    simpa using this
  let eD : Fin m' ≃ {x // d x = p} := (Fintype.equivFinOfCardEq hDcard).symm
  rw [fiber_pred e w S p hp eL m' d hd eD Pr]
  set Hd := univ.filter (fun y : Fin j → G => Pr (glueVec e S p d eL y)) with hHd
  let g : Fin m' → G := fun a => e (eD a).1
  have hg : Function.Injective g := by
    intro a b hab
    exact eD.injective (Subtype.ext (e.injective hab))
  have hfil : ((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
        (fun c => Pr (glue e S p d eD eL c)))
      = ((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
        (fun c => (fun a : Fin j => blockSum g c a.succ) ∈ Hd)) := by
    apply Finset.filter_congr
    intro c _
    rw [glue_eq_glueVec, hHd, mem_filter]
    simp [g]
  rw [hfil]
  have hsum : ∑ b, w (eL b).1 = m' := by
    rw [eL.sum_comp (fun i : {i // i ∉ S} => w i.1), hm']
    rw [← Finset.sum_subtype Sᶜ (fun i => by simp) w]
  have hMb : ∀ b, M ≤ w (eL b).1 := fun b => hM _ (eL b).2
  have hcomplN : ((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card = n - m' := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, hcardG]
  have hs' : ((((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card : ℕ) : ℝ) ≤ m' := by
    rw [hcomplN]; exact_mod_cast hs
  have L2 := lemma2_set hm0 g hg (fun b => w (eL b).1) hsum M hMb hs' Hd
  rw [hcomplN] at L2
  set X := cnt m' (j + 1) (fun b => w (eL b).1) with hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast cnt_pos m' (j + 1) hm0 _ hsum
  set Y : ℝ := (((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
      (fun c => (fun a : Fin j => blockSum g c a.succ) ∈ Hd)).card : ℝ) with hY
  have h2 : Y - X * (Hd.card : ℝ) / (Fintype.card G : ℝ) ^ j
      = X * (Y / X - (Hd.card : ℝ) / (Fintype.card G : ℝ) ^ j) := by field_simp
  rw [h2, abs_mul, abs_of_pos hXpos]
  exact mul_le_mul_of_nonneg_left L2 hXpos.le

/-- **Conditioning on the small classes.** Summing `fiber_pred_bound` over the merged shapes. -/
theorem cond_pred {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (Pr : (Fin (k + 1) → G) → Prop) [DecidablePred Pr] :
    |((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧ Pr (fullSums e c))).card : ℝ)
        - ∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m'),
          (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ)
            * ((univ.filter (fun y : Fin j → G => Pr (glueVec e S p d eL y))).card : ℝ)
            / (Fintype.card G : ℝ) ^ j|
      ≤ ∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m'),
          (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ)
            * (((univ.filter (fun y : Fin j → G => Pr (glueVec e S p d eL y))).card : ℝ)
              * err2 (G := G) (m := m') j M (n - m')) := by
  have hmaps : ∀ c ∈ univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧ Pr (fullSums e c)),
      mergeL S p c ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m') := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [typeOf_mergeL hp c, hc.1, hm']
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d hd => ?_))
  exact fiber_pred_bound e w S p hp eL M hM m' hm' hm0 hs Pr d (Finset.mem_filter.mp hd).2

end CLT
end LevConjecture

#print axioms LevConjecture.CLT.cond_pred
