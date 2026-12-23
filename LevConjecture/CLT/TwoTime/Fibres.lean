import LevConjecture.CLT.TwoTime.EventSets

/-!
# Two-time estimate, part 9: fibres of subgroup events

If `H` is closed under subtraction, the fibre `{y ∈ H : y|_S = v}` is either empty or a translate of the
zero fibre (`card_fib`). The time and ghost target sets are such subgroups (`H1set_sub`, `H2set_sub`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The fibre of `H` over the `S`-coordinates `v`. -/
def fib {a : ℕ} (H : Finset (Fin a → G)) (S : Finset (Fin a)) (v : Fin a → G) : Finset (Fin a → G) :=
  H.filter (fun y => ∀ i ∈ S, y i = v i)

theorem card_fib {a : ℕ} (H : Finset (Fin a → G)) (hsub : ∀ y ∈ H, ∀ z ∈ H, y - z ∈ H)
    (hadd : ∀ y ∈ H, ∀ z ∈ H, y + z ∈ H)
    (S : Finset (Fin a)) (v : Fin a → G) :
    (fib H S v).card = if (fib H S v).Nonempty then (fib H S 0).card else 0 := by
  split_ifs with h
  · obtain ⟨y0, hy0⟩ := h
    unfold fib at hy0 ⊢
    rw [mem_filter] at hy0
    refine card_nbij' (fun y => y - y0) (fun z => z + y0) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_coe, mem_filter] at hy ⊢
      refine ⟨hsub y hy.1 y0 hy0.1, fun i hi => ?_⟩
      simp [hy.2 i hi, hy0.2 i hi]
    · intro z hz
      simp only [mem_coe, mem_filter] at hz ⊢
      refine ⟨hadd z hz.1 y0 hy0.1, fun i hi => ?_⟩
      simp [hz.2 i hi, hy0.2 i hi]
    · intro y _; simp
    · intro z _; simp
  · rw [not_nonempty_iff_eq_empty] at h; rw [h, card_empty]

theorem pre_add {a : ℕ} (K : Finset (Fin n)) (y z : Fin a → G) (x : Fin n) :
    pre K (y + z) x = pre K y x + pre K z x := by
  unfold pre; rw [← sum_add_distrib]; rfl

theorem pre_sub {a : ℕ} (K : Finset (Fin n)) (y z : Fin a → G) (x : Fin n) :
    pre K (y - z) x = pre K y x - pre K z x := by
  unfold pre; rw [← sum_sub_distrib]; rfl

theorem H1set_closed {a : ℕ} (K : Finset (Fin n)) (κ : Fin n) (A1 A2 : Finset (Fin n))
    (y z : Fin a → G) (hy : y ∈ H1set K κ A1 A2) (hz : z ∈ H1set K κ A1 A2) :
    y + z ∈ H1set K κ A1 A2 ∧ y - z ∈ H1set K κ A1 A2 := by
  unfold H1set at *
  rw [mem_filter] at hy hz ⊢
  rw [mem_filter]
  unfold P1f at *
  refine ⟨⟨mem_univ _, fun s hs => ?_, fun s hs t ht => ?_⟩, ⟨mem_univ _, fun s hs => ?_, fun s hs t ht => ?_⟩⟩
  · rw [pre_add, pre_add, hy.2.1 s hs, hz.2.1 s hs]
  · rw [pre_add, pre_add, hy.2.2 s hs t ht, hz.2.2 s hs t ht]
  · rw [pre_sub, pre_sub, hy.2.1 s hs, hz.2.1 s hs]
  · rw [pre_sub, pre_sub, hy.2.2 s hs t ht, hz.2.2 s hs t ht]

theorem H2set_closed {a : ℕ} (K : Finset (Fin n)) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (y z : Fin a → G) (hy : y ∈ H2set K β κ j' j A1 A2) (hz : z ∈ H2set K β κ j' j A1 A2) :
    y + z ∈ H2set K β κ j' j A1 A2 ∧ y - z ∈ H2set K β κ j' j A1 A2 := by
  unfold H2set at *
  rw [mem_filter] at hy hz ⊢
  rw [mem_filter]
  unfold P2f at *
  refine ⟨⟨mem_univ _, fun s hs => ?_, fun s hs t ht => ?_⟩, ⟨mem_univ _, fun s hs => ?_, fun s hs t ht => ?_⟩⟩
  · simp only [pre_add]; rw [hy.2.1 s hs, hz.2.1 s hs]; abel
  · rw [pre_add, pre_add, hy.2.2 s hs t ht, hz.2.2 s hs t ht]
  · simp only [pre_sub]; rw [hy.2.1 s hs, hz.2.1 s hs]; abel
  · rw [pre_sub, pre_sub, hy.2.2 s hs t ht, hz.2.2 s hs t ht]

theorem pre_step {a : ℕ} (K : Finset (Fin n)) (y : Fin a → G) (x x' : Fin n) (i : Fin a)
    (hi : i.val = cntBelow K x) (hx' : cntBelow K x' = cntBelow K x + 1) :
    pre K y x' = pre K y x + y i := by
  unfold pre
  have : univ.filter (fun l : Fin a => l.val < cntBelow K x')
      = insert i (univ.filter (fun l : Fin a => l.val < cntBelow K x)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [this, sum_insert (by simp; omega), add_comm]

/-- With the two singleton atoms pinned to zero, the ghost and time events coincide. -/
theorem fib_H2_zero {a : ℕ} (K : Finset (Fin n)) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (S : Finset (Fin a)) (iκ ij : Fin a) (hiκ : iκ ∈ S) (hij : ij ∈ S)
    (hκ : ∀ y : Fin a → G, pre K y κ = pre K y β + y iκ)
    (hj : ∀ y : Fin a → G, pre K y j = pre K y j' + y ij) :
    fib (H2set K β κ j' j A1 A2) S (0 : Fin a → G) = fib (H1set K κ A1 A2) S 0 := by
  ext y
  unfold fib H1set H2set
  simp only [mem_filter, mem_univ, true_and, Pi.zero_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h0⟩
    refine ⟨⟨fun s hs => ?_, h2⟩, h0⟩
    rw [h1 s hs, hκ y, hj y, h0 iκ hiκ, h0 ij hij]; abel
  · rintro ⟨⟨h1, h2⟩, h0⟩
    refine ⟨⟨fun s hs => ?_, h2⟩, h0⟩
    rw [h1 s hs, hκ y, hj y, h0 iκ hiκ, h0 ij hij]; abel

/-- `Esm` of a subgroup event: zero-fibre size times the probability that the small-atom sums are
reachable. -/
theorem Esm_eq_fib (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H : Finset (Fin k → G)) (hsub : ∀ y ∈ H, ∀ z ∈ H, y - z ∈ H)
    (hadd : ∀ y ∈ H, ∀ z ∈ H, y + z ∈ H) :
    Esm e L S H = ((fib H S 0).card : ℝ)
      * ((∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mtype L S),
          (if (fib H S (fun i => blockSum e d i.succ)).Nonempty then (1 : ℝ) else 0))
        / cnt n (k + 1) (mtype L S)) := by
  unfold Esm
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl (fun d _ => ?_)
  have h := card_fib H hsub hadd S (fun i => blockSum e d i.succ)
  have hf : H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ) = fib H S (fun i => blockSum e d i.succ) := rfl
  rw [hf, h]
  split_ifs <;> simp

end CLT
end LevConjecture
