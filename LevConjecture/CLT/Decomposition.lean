import LevConjecture.Variance2

/-!
# CLT, part 1: the martingale decomposition (exact, finite)

Notation of the CLT notes (`clt_notes.pdf`):
* `S σ k = σ 0 + ⋯ + σ (k-1)` (so `S σ 0 = 0`), `V σ k = {S₁, …, S_k}`, `U σ k = n - |V σ k|`;
* `xi σ k = 1[S_k ∉ V_{k-1}]` (time `k` is new);
* `piK σ k`: the fraction of the not-yet-used elements `y = σ j` (`j ≥ k-1`) with `S_{k-1} + y ∉ V_{k-1}`.
  This is `P(xi_k = 1 | x_1, …, x_{k-1})`, defined pointwise;
* `M = ∑ w_k (xi_k - piK_k)`, `B = ∑ w_k (piK_k - U_{k-1}/n)`, `w_k = (1-1/n)^(n-k)`.

Main results:
* `decomposition` (Lemma 5): `N - n(1 - (1-1/n)^n) = M + B` for every ordering.
* `sum_swap` / `piK_eq_avg_swap`: averaging over the transpositions `(k-1 j)` (`j ≥ k-1`) turns `xi_k` into `piK_k`.
* `martingale_orth`: `∑_σ f σ (xi σ k - piK σ k) = 0` for every `f` depending only on positions `< k-1`
  (the martingale property of `M`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}

/-- `S σ k = σ 0 + ⋯ + σ (k-1)`. -/
def S (σ : Fin n → G) (k : ℕ) : G := ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), σ i

/-- The visited set `{S₁, …, S_k}`. -/
def V (σ : Fin n → G) (k : ℕ) : Finset G := (range k).image (fun j => S σ (j + 1))

/-- `U_k = n - N_k`, the number of unvisited values after `k` steps. -/
def U (σ : Fin n → G) (k : ℕ) : ℝ := (n : ℝ) - (V σ k).card

/-- `xi_k = 1[S_k ∉ V_{k-1}]`. -/
def xi (σ : Fin n → G) (k : ℕ) : ℝ := if S σ k ∈ V σ (k - 1) then 0 else 1

/-- `piK_k`: fraction of positions `j ≥ k-1` with `S_{k-1} + σ j ∉ V_{k-1}`. -/
noncomputable def piK (σ : Fin n → G) (k : ℕ) : ℝ :=
  ((univ.filter (fun j : Fin n => k - 1 ≤ j.val ∧ S σ (k - 1) + σ j ∉ V σ (k - 1))).card : ℝ)
    / ((n : ℝ) - k + 1)

/-- The weight `w_k = (1 - 1/n)^(n-k)`. -/
noncomputable def w (n k : ℕ) : ℝ := (1 - 1 / (n : ℝ)) ^ (n - k)

/-- The martingale part `M`. -/
noncomputable def Mpart (σ : Fin n → G) : ℝ :=
  ∑ i ∈ range n, w n (i + 1) * (xi σ (i + 1) - piK σ (i + 1))

/-- The bias part `B`. -/
noncomputable def Bpart (σ : Fin n → G) : ℝ :=
  ∑ i ∈ range n, w n (i + 1) * (piK σ (i + 1) - U σ i / n)

/-! ### Elementary facts about `S` and `V` -/

theorem S_zero (σ : Fin n → G) : S σ 0 = 0 := by
  simp [S]

theorem S_succ (σ : Fin n → G) (k : ℕ) (hk : k < n) : S σ (k + 1) = S σ k + σ ⟨k, hk⟩ := by
  unfold S
  have : univ.filter (fun i : Fin n => i.val < k + 1)
      = insert ⟨k, hk⟩ (univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases h' : i.val < k
      · exact Or.inr h'
      · left; exact Fin.ext (by show i.val = k; omega)
    · rintro (h | h)
      · subst h; simp
      · omega
  rw [this, sum_insert (by simp)]
  abel

theorem V_zero (σ : Fin n → G) : V σ 0 = ∅ := by simp [V]

theorem V_succ (σ : Fin n → G) (k : ℕ) : V σ (k + 1) = insert (S σ (k + 1)) (V σ k) := by
  simp [V, Finset.range_add_one, Finset.image_insert]

theorem card_V_succ (σ : Fin n → G) (k : ℕ) :
    ((V σ (k + 1)).card : ℝ) = (V σ k).card + xi σ (k + 1) := by
  rw [V_succ, xi, card_insert_eq_ite]
  simp only [Nat.add_sub_cancel]
  split_ifs <;> push_cast <;> ring

theorem U_succ (σ : Fin n → G) (k : ℕ) : U σ (k + 1) = U σ k - xi σ (k + 1) := by
  unfold U; rw [card_V_succ]; ring

/-- `V σ n` is the set of all partial sums, so its size is `N`. -/
theorem card_V_eq_Ndist (σ : Fin n → G) : (V σ n).card = Ndist σ := by
  unfold Ndist V
  congr 1
  ext x
  simp only [mem_image, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    unfold psum S
    congr 1
  · rintro ⟨k, rfl⟩
    refine ⟨k.val, k.isLt, ?_⟩
    unfold psum S
    congr 1

/-! ### Lemma 5: the decomposition -/

/-- `Φ_k = n - U_k (1-1/n)^(n-k)`. -/
noncomputable def Phi (σ : Fin n → G) (k : ℕ) : ℝ := (n : ℝ) - U σ k * (1 - 1 / (n : ℝ)) ^ (n - k)

theorem Phi_step (σ : Fin n → G) (hn : 0 < n) (i : ℕ) (hi : i < n) :
    Phi σ (i + 1) - Phi σ i = w n (i + 1) * (xi σ (i + 1) - U σ i / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : n - i = (n - (i + 1)) + 1 := by omega
  unfold Phi w
  rw [U_succ, hexp, pow_succ]
  field_simp
  ring

/-- **Lemma 5.** For every ordering, `N - n(1 - (1-1/n)^n) = M + B`. -/
theorem decomposition (σ : Fin n → G) (hn : 0 < n) :
    (Ndist σ : ℝ) - n * (1 - (1 - 1 / (n : ℝ)) ^ n) = Mpart σ + Bpart σ := by
  have htel : Phi σ n - Phi σ 0 = ∑ i ∈ range n, (Phi σ (i + 1) - Phi σ i) :=
    (sum_range_sub (Phi σ) n).symm
  have hPn : Phi σ n = Ndist σ := by
    unfold Phi U; rw [card_V_eq_Ndist]; simp only [Nat.sub_self, pow_zero, mul_one]; ring
  have hP0 : Phi σ 0 = n * (1 - (1 - 1 / (n : ℝ)) ^ n) := by
    unfold Phi U; rw [V_zero, card_empty]; simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]; ring
  rw [← hPn, ← hP0, htel, Mpart, Bpart, ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Phi_step σ hn i (mem_range.mp hi)]
  ring

/-! ### Averaging over transpositions -/

variable [Fintype G]

/-- Composing an ordering with a fixed transposition of positions is a bijection of orderings,
so sums over orderings are unchanged. -/
theorem sum_swap (a j : Fin n) (F : (Fin n ≃ G) → ℝ) :
    ∑ σ : Fin n ≃ G, F ((Equiv.swap a j).trans σ) = ∑ σ : Fin n ≃ G, F σ := by
  refine Fintype.sum_bijective (fun σ => (Equiv.swap a j).trans σ) ?_ _ _ (fun _ => rfl)
  refine Function.Involutive.bijective (fun σ => ?_)
  ext i
  simp [Equiv.swap_apply_self]

/-- A transposition of two positions `≥ m` does not change `S` up to time `m`. -/
theorem S_swap_of_le (σ : Fin n ≃ G) (a j : Fin n) (m : ℕ) (ha : m ≤ a.val) (hj : m ≤ j.val) :
    S (((Equiv.swap a j).trans σ : Fin n ≃ G) : Fin n → G) m = S (σ : Fin n → G) m := by
  unfold S
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i.val < m := (mem_filter.mp hi).2
  have h1 : i ≠ a := fun h => by subst h; omega
  have h2 : i ≠ j := fun h => by subst h; omega
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem V_swap_of_le (σ : Fin n ≃ G) (a j : Fin n) (m : ℕ) (ha : m ≤ a.val) (hj : m ≤ j.val) :
    V (((Equiv.swap a j).trans σ : Fin n ≃ G) : Fin n → G) m = V (σ : Fin n → G) m := by
  unfold V
  refine image_congr (fun t ht => ?_)
  have ht' : t < m := by simpa using ht
  exact S_swap_of_le σ a j (t + 1) (by omega) (by omega)

/-- After swapping positions `m` and `j ≥ m`, the partial sum at time `m+1` is the ghost
`S_m + σ j`. -/
theorem S_swap_succ (σ : Fin n ≃ G) (m : ℕ) (hm : m < n) (j : Fin n) (hj : m ≤ j.val) :
    S (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1)
      = S (σ : Fin n → G) m + σ j := by
  rw [S_succ _ m hm, S_swap_of_le σ _ j m (le_refl _) hj]
  simp [Equiv.swap_apply_left]

/-- The ghost indicator: `xi_{m+1}` of the ordering with positions `m` and `j` swapped. -/
theorem xi_swap_succ (σ : Fin n ≃ G) (m : ℕ) (hm : m < n) (j : Fin n) (hj : m ≤ j.val) :
    xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1)
      = if S (σ : Fin n → G) m + σ j ∈ V (σ : Fin n → G) m then 0 else 1 := by
  unfold xi
  simp only [Nat.add_sub_cancel]
  rw [S_swap_succ σ m hm j hj, V_swap_of_le σ _ j m (le_refl _) hj]

/-- The number of positions `j ≥ m` is `n - m`. -/
theorem card_tail (m : ℕ) (_hm : m ≤ n) :
    (univ.filter (fun j : Fin n => m ≤ j.val)).card = n - m := by
  have h : (univ.filter (fun j : Fin n => m ≤ j.val)).image Fin.val = Ico m n := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, h, Nat.card_Ico]

theorem card_tail_real (m : ℕ) (hm : m < n) :
    ((univ.filter (fun j : Fin n => m ≤ j.val)).card : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 := by
  rw [card_tail m hm.le, Nat.cast_sub hm.le]
  push_cast; ring

/-- `piK_{m+1}` is the average of `xi_{m+1}` over the transpositions `(m j)`, `j ≥ m`. -/
theorem piK_eq_avg_swap (σ : Fin n ≃ G) (m : ℕ) (hm : m < n) :
    piK (σ : Fin n → G) (m + 1)
      = (∑ j ∈ univ.filter (fun j : Fin n => m ≤ j.val),
          xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1))
        / ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
  unfold piK
  simp only [Nat.add_sub_cancel]
  congr 1
  rw [sum_congr rfl (fun j hj => xi_swap_succ σ m hm j (mem_filter.mp hj).2)]
  have hite : ∀ j : Fin n, (if S (σ : Fin n → G) m + σ j ∈ V (σ : Fin n → G) m then (0 : ℝ) else 1)
      = if S (σ : Fin n → G) m + σ j ∉ V (σ : Fin n → G) m then 1 else 0 := by
    intro j; split_ifs <;> simp_all
  simp_rw [hite]
  rw [sum_boole, filter_filter]

/-- **Martingale property.** If `f` depends only on positions `< m`, then
`∑_σ f σ (xi_{m+1} σ - piK_{m+1} σ) = 0`. -/
theorem martingale_orth (m : ℕ) (hm : m < n) (f : (Fin n ≃ G) → ℝ)
    (hf : ∀ σ τ : Fin n ≃ G, (∀ i : Fin n, i.val < m → σ i = τ i) → f σ = f τ) :
    ∑ σ : Fin n ≃ G, f σ * (xi (σ : Fin n → G) (m + 1) - piK (σ : Fin n → G) (m + 1)) = 0 := by
  set T := univ.filter (fun j : Fin n => m ≤ j.val) with hT
  have hr : (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have hfs : ∀ (σ : Fin n ≃ G) (j : Fin n), j ∈ T →
      f ((Equiv.swap ⟨m, hm⟩ j).trans σ) = f σ := by
    intro σ j hj
    have hj' : m ≤ j.val := (mem_filter.mp hj).2
    refine hf _ _ (fun i hi => ?_)
    have h1 : i ≠ ⟨m, hm⟩ := fun h => by rw [h] at hi; simp at hi
    have h2 : i ≠ j := fun h => by rw [h] at hi; omega
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hj_sum : ∀ j ∈ T, ∑ σ : Fin n ≃ G,
      f σ * xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1)
      = ∑ σ : Fin n ≃ G, f σ * xi (σ : Fin n → G) (m + 1) := by
    intro j hj
    rw [← sum_swap ⟨m, hm⟩ j (fun σ => f σ * xi (σ : Fin n → G) (m + 1))]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [hfs σ j hj]
  have key : ∑ σ : Fin n ≃ G, f σ * piK (σ : Fin n → G) (m + 1)
      = ∑ σ : Fin n ≃ G, f σ * xi (σ : Fin n → G) (m + 1) := by
    have e1 : ∀ σ : Fin n ≃ G, f σ * piK (σ : Fin n → G) (m + 1)
        = (∑ j ∈ T, f σ * xi (((Equiv.swap ⟨m, hm⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (m + 1))
          / ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
      intro σ
      rw [piK_eq_avg_swap σ m hm, mul_div_assoc', mul_sum]
    simp_rw [e1]
    rw [← sum_div, sum_comm, sum_congr rfl hj_sum, sum_const, nsmul_eq_mul, hT, card_tail_real m hm]
    field_simp
  simp_rw [mul_sub, sum_sub_distrib, key, sub_self]

end CLT
end LevConjecture
