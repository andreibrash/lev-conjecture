import LevConjecture.CLT.TwoTime.Engine

/-!
# Two-time estimate, part 5: partial sums at cut points via atom sums

For a set `K` of cut points (labeling `Llab K`), the partial sum at `x ∈ K` is the partial sum at the first
cut point plus the prefix sum of the atom sums up to the rank of `x` (`psum_eq_pre`). Hence every event
"linear relations between partial sums at cut points" is an atom-sum event `atomSums ∈ H`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Prefix sum of an atom-sum vector up to the rank of `x` in `K`. -/
def pre {a : ℕ} (K : Finset (Fin n)) (y : Fin a → G) (x : Fin n) : G :=
  ∑ l ∈ univ.filter (fun l : Fin a => l.val < cntBelow K x), y l

theorem psum_eq_pre (σ : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk0 : k0 ∈ K) (hk00 : cntBelow K k0 = 0) (x : Fin n) (hx : x ∈ K) :
    psum (σ : Fin n → G) x = psum (σ : Fin n → G) k0 + pre K (atomSums (Llab (k := a) K) σ) x := by
  set F : ℕ → G := fun i => ∑ q ∈ univ.filter (fun q => cntBelow K q ≤ i), σ q with hF
  have hpsum : ∀ k ∈ K, psum (σ : Fin n → G) k = F (cntBelow K k) := by
    intro k hk
    simp only [psum, hF]
    exact Finset.sum_congr (Finset.filter_congr (fun q _ => le_iff_cntBelow K hk q)) (fun _ _ => rfl)
  have hstep : ∀ i, F (i + 1) = F i + ∑ q ∈ univ.filter (fun q => cntBelow K q = i + 1), σ q := by
    intro i
    simp only [hF]
    rw [← Finset.sum_union]
    · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  have hatom : ∀ l : Fin a, atomSums (Llab (k := a) K) σ l
      = ∑ q ∈ univ.filter (fun q => cntBelow K q = l.val + 1), σ q := by
    intro l
    unfold atomSums
    exact Finset.sum_congr (Finset.filter_congr (fun q _ => Llab_eq_succ_iff K hK q l)) (fun _ _ => rfl)
  have hind : ∀ i, i ≤ a → F i = F 0 + ∑ l ∈ univ.filter (fun l : Fin a => l.val < i),
      atomSums (Llab (k := a) K) σ l := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [hstep i, ih (by omega)]
      have : univ.filter (fun l : Fin a => l.val < i + 1)
          = insert ⟨i, by omega⟩ (univ.filter (fun l : Fin a => l.val < i)) := by
        ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [this, sum_insert (by simp), hatom ⟨i, by omega⟩]
      abel
  have hxa : cntBelow K x ≤ a := by have := cntBelow_lt K hx; omega
  rw [hpsum x hx, hpsum k0 hk0, hk00, hind _ hxa]
  rfl

end CLT
end LevConjecture
