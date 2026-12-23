import LevConjecture.Variance2
import LevConjecture.Prefix.Pairs

/-!
# Prefix, part 4: the variance of `N_m`

**`variance_thmP`.** There is `C` such that for every finite abelian group `G` of order `n` and every
`2 ≤ m ≤ n`,
`|Var N_m - V_occ(n,m)| ≤ C log²(n+1)`, where
`V_occ(n,m) = n(1-1/n)^m + n(n-1)(1-2/n)^m - n²(1-1/n)^{2m}` is the variance of the number of
occupied boxes when `m` balls are thrown into `n` boxes.

The proof follows `Variance2`: the two-variable Bonferroni expansion of `E Z_m(Z_m-1)` is truncated at
`R = 2⌊log₂ n⌋ + 2`, and each entry `(-1)^{a+c} E F_{a,c}^{(m)}` is compared with its occupancy value
`occPP` and the size-2 correction `dPP`. For the prefix the correction double sum is computed exactly:
`Σ_{a,c} dPP = 2 (m-2)/n (1-2/n)^{m-3}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace Prefix

/-! ### Exact double sums -/

/-- Rectangle version of `occ_pair_identity`. -/
theorem occ_rectP (M N1 N2 : ℕ) (h1 : M ≤ N1) (h2 : M ≤ N2) (x : ℝ) :
    ∑ i ∈ range (N1 + 1), ∑ j ∈ range (N2 + 1),
      (M.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * x ^ (i + j) = (1 + 2 * x) ^ M := by
  rw [← occ_pair_identity M x]
  have hin : ∀ i ∈ range (N1 + 1), ∑ j ∈ range (N2 + 1),
      (M.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * x ^ (i + j)
      = ∑ j ∈ range (M + 1), (M.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * x ^ (i + j) := by
    intro i _
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega : M < i + j)]; simp
  rw [Finset.sum_congr rfl hin]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hi'
  simp only [Finset.mem_range] at hi hi'
  apply Finset.sum_eq_zero
  intro j _
  rw [Nat.choose_eq_zero_of_lt (by omega : M < i + j)]; simp

theorem sum_shift_two (f : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ c ∈ range (N + 1), (if 2 ≤ c then f (c - 2) else 0) = ∑ c ∈ range (N - 2 + 1), f c := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
  rw [show K + 2 - 2 + 1 = K + 1 by omega, show K + 2 + 1 = (K + 1) + 1 + 1 by ring,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp

/-- `C(k+2,a+1) = C(k,a+1) + 2 C(k,a) + C(k,a-1)`. -/
theorem choose_two_split (k a : ℕ) :
    (k + 2).choose (a + 1) = k.choose (a + 1) + 2 * k.choose a + (if 1 ≤ a then k.choose (a - 1) else 0) := by
  rcases a with _ | a
  · simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, show ¬ (1 ≤ 0) by omega, if_false]
  · rw [if_pos (by omega), show a + 1 - 1 = a by omega]
    rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ' k (a + 1)]
    ring

/-! ### The occupancy and correction weights -/

/-- `C(M, a+c) C(a+c, a) (-1/n)^{a+c}`. -/
noncomputable def hOP (M a c n : ℕ) : ℝ :=
  (M.choose (a + c) : ℝ) * ((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)

theorem hOP_bound (M n a c : ℕ) (hM : M ≤ n) (hn : 1 ≤ n) :
    |hOP M a c n| ≤ 200000000 * ((1 : ℝ) / 4) ^ (a + c) := by
  have h := occ_term_bound n (a + c) a hn
  have hc : (M.choose (a + c) : ℝ) ≤ (n.choose (a + c) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (a + c) hM
  have e1 : hOP M a c n = (M.choose (a + c) : ℝ) * (((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)) := by
    unfold hOP; ring
  have e2 : (n.choose (a + c) : ℝ) * ((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)
      = (n.choose (a + c) : ℝ) * (((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)) := by ring
  rw [e2, abs_mul, abs_of_nonneg (by positivity)] at h
  rw [e1, abs_mul, abs_of_nonneg (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) h

/-- The occupancy value of `F^{(m)}_{a,c}`, with its sign. -/
noncomputable def occPP (n m a c : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) * hOP m a c n

/-- The size-2 correction, with its sign: `(-1)^q [C(q-2,a) + C(q-2,a-2)] (m-2) C(m-3,q-2) / n^{q-1}`. -/
noncomputable def dPP (n m a c : ℕ) : ℝ :=
  ((m - 2 : ℕ) : ℝ) / (n : ℝ) * ((if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0)
    + (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0))

/-- The entry error. -/
noncomputable def gPP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m a c : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a + c) * EFP G (Fintype.card G) m a c - occPP (Fintype.card G) m a c
    + ((tcount G : ℝ) - 1) * dPP (Fintype.card G) m a c

theorem EFP_eq_gPP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m a c : ℕ) :
    (-1 : ℝ) ^ (a + c) * EFP G (Fintype.card G) m a c
      = gPP G m a c + occPP (Fintype.card G) m a c - ((tcount G : ℝ) - 1) * dPP (Fintype.card G) m a c := by
  unfold gPP; ring

theorem dPP_bound (n m a c : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) :
    |dPP n m a c| ≤ 6400000000 * ((1 : ℝ) / 4) ^ (a + c) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hf0 : 0 ≤ ((m - 2 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hf1 : ((m - 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast (show m - 2 ≤ n by omega)
  have t1 : |(if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0)| ≤ 3200000000 * ((1 : ℝ) / 4) ^ (a + c) := by
    split_ifs with hc
    · have h := hOP_bound (m - 3) n a (c - 2) (by omega) hn
      have e : ((1 : ℝ) / 4) ^ (a + (c - 2)) = 16 * ((1 : ℝ) / 4) ^ (a + c) := by
        rw [show a + c = a + (c - 2) + 2 by omega, pow_add]; ring
      rw [e] at h; linarith
    · rw [abs_zero]; positivity
  have t2 : |(if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0)| ≤ 3200000000 * ((1 : ℝ) / 4) ^ (a + c) := by
    split_ifs with ha
    · have h := hOP_bound (m - 3) n (a - 2) c (by omega) hn
      have e : ((1 : ℝ) / 4) ^ (a - 2 + c) = 16 * ((1 : ℝ) / 4) ^ (a + c) := by
        rw [show a + c = a - 2 + c + 2 by omega, pow_add]; ring
      rw [e] at h; linarith
    · rw [abs_zero]; positivity
  unfold dPP
  rw [abs_mul, abs_of_nonneg hf0]
  calc _ ≤ 1 * |(if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0) + (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0)| :=
        mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact le_trans (abs_add_le _ _) (by linarith)

/-- `Σ_{a,c ≤ N} dPP = 2 (m-2)/n (1-2/n)^{m-3}` once `N ≥ m`. -/
theorem dPP_full (n m N : ℕ) (hmN : m ≤ N) (hN : 2 ≤ N) :
    ∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1), dPP n m a c
      = 2 * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * (1 - 2 / (n : ℝ)) ^ (m - 3)) := by
  have hx : 1 + 2 * (-1 / (n : ℝ)) = 1 - 2 / (n : ℝ) := by ring
  have h1 : ∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1), (if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0)
      = (1 - 2 / (n : ℝ)) ^ (m - 3) := by
    have h := occ_rectP (m - 3) N (N - 2) (by omega) (by omega) (-1 / (n : ℝ))
    rw [hx] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact sum_shift_two (fun c => hOP (m - 3) a c n) N hN
  have h2 : ∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1), (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0)
      = (1 - 2 / (n : ℝ)) ^ (m - 3) := by
    have h := occ_rectP (m - 3) (N - 2) N (by omega) (by omega) (-1 / (n : ℝ))
    rw [hx] at h
    rw [← h]
    have e : ∀ a, ∑ c ∈ range (N + 1), (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0)
        = if 2 ≤ a then ∑ c ∈ range (N + 1), hOP (m - 3) (a - 2) c n else 0 := by
      intro a; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun a _ => e a)]
    exact sum_shift_two (fun a => ∑ c ∈ range (N + 1), hOP (m - 3) a c n) N hN
  unfold dPP
  have hsplit : ∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1),
      ((m - 2 : ℕ) : ℝ) / (n : ℝ) * ((if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0)
        + (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0))
      = ((m - 2 : ℕ) : ℝ) / (n : ℝ) *
        (∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1), (if 2 ≤ c then hOP (m - 3) a (c - 2) n else 0)
          + ∑ a ∈ range (N + 1), ∑ c ∈ range (N + 1), (if 2 ≤ a then hOP (m - 3) (a - 2) c n else 0)) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit, h1, h2]; ring

theorem occ_squareP (n m R : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) :
    |∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), hOP m a c n - (1 - 2 / (n : ℝ)) ^ m|
      ≤ 8 * 200000000 * ((1 : ℝ) / 2) ^ (R + 1) := by
  have hid := occ_rectP m (n + R) (n + R) (by omega) (by omega) (-1 / (n : ℝ))
  rw [show 1 + 2 * (-1 / (n : ℝ)) = 1 - 2 / (n : ℝ) by ring] at hid
  rw [← hid, abs_sub_comm]
  exact square_tail (fun a c => hOP m a c n) R (n + R) (by omega) 200000000 (by norm_num)
    (fun i j => hOP_bound m n i j hm hn)

theorem dPP_squareP (n m R : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) :
    |∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), dPP n m a c
        - 2 * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * (1 - 2 / (n : ℝ)) ^ (m - 3))|
      ≤ 8 * 6400000000 * ((1 : ℝ) / 2) ^ (R + 1) := by
  rw [← dPP_full n m (n + R + 2) (by omega) (by omega), abs_sub_comm]
  exact square_tail (fun a c => dPP n m a c) R (n + R + 2) (by omega) 6400000000 (by norm_num)
    (fun i j => dPP_bound n m i j hm hn)

/-! ### Entries -/

theorem EFP_zero_leftP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m b : ℕ) (hb : 1 ≤ b) :
    EFP G n m 0 b = ((Fintype.card G : ℝ) - 1) * CrP G n m b := by
  unfold EFP CrP
  simp_rw [FabP_zero_left (m := m) _ b hb]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem EFP_zero_rightP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m a : ℕ) (ha : 1 ≤ a) :
    EFP G n m a 0 = ((Fintype.card G : ℝ) - 1) * CrP G n m a := by
  unfold EFP CrP
  simp_rw [FabP_zero_right (m := m) _ a ha]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem EFP_zero_zeroP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ)
    (hne : Nonempty (Fin n ≃ G)) :
    EFP G n m 0 0 = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  unfold EFP
  simp_rw [FabP_zero_zero (m := m)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem gPP_zero_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ) : gPP G m 0 0 = 0 := by
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  unfold gPP occPP dPP hOP
  rw [EFP_zero_zeroP G _ m hne]
  simp

theorem gPP_zero_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ)
    (hm : m ≤ Fintype.card G) (hn : 1 ≤ Fintype.card G) : gPP G m 0 1 = 0 := by
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast hn
  unfold gPP occPP dPP hOP
  rw [EFP_zero_leftP G _ m 1 le_rfl, CrP_one G _ m hm hne]
  simp only [zero_add, pow_one, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one,
    show ¬ (2 ≤ 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, add_zero, mul_zero]
  field_simp
  ring

theorem gPP_comm_edge (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m a : ℕ) (ha : 1 ≤ a) :
    gPP G m a 0 = gPP G m 0 a := by
  unfold gPP occPP dPP hOP
  rw [EFP_zero_leftP G _ m a ha, EFP_zero_rightP G _ m a ha]
  simp

/-- Edge entries: `F_{0,k+2} = (n-1) C_{k+2}` and the second-order estimate of `C_{k+2}^{(m)}`. -/
theorem gPP_edge (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m)
    (k : ℕ) (hk : k ≤ 2 * Nat.log 2 (Fintype.card G) + 1) :
    |gPP G m 0 (k + 2)| ≤ 1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
          * Real.log (Fintype.card G + 1) ^ 2 := by
  have hC := CrP_second_large G hlarge m hm hm2 k hk
  set n := Fintype.card G with hndef
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  set E := CrP G n m (k + 2) - (m.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
      + ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ))
        / (n : ℝ) ^ (k + 1) with hE
  have hg : gPP G m 0 (k + 2) = (-1 : ℝ) ^ k * (((n : ℝ) - 1) * E) := by
    unfold gPP occPP dPP hOP
    rw [EFP_zero_leftP G _ m (k + 2) (by omega), ← hndef]
    rw [if_pos (show 2 ≤ k + 2 by omega), if_neg (show ¬ (2 ≤ 0) by omega)]
    simp only [zero_add, add_zero, show k + 2 - 2 = k by omega, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [hE]
    simp only [div_pow]
    field_simp
    ring
  rw [hg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hn1]
  set B := (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
          * Real.log ((n : ℝ) + 1) ^ 2)
  have hB0 : 0 ≤ B := by positivity
  calc ((n : ℝ) - 1) * |E| ≤ ((n : ℝ) - 1) * (B / n) := mul_le_mul_of_nonneg_left hC hn1.le
    _ ≤ (n : ℝ) * (B / n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B := by field_simp

theorem occPP_succ (n m a c : ℕ) (hn : 0 < n) :
    occPP n m (a + 1) (c + 1) = (-1 : ℝ) ^ (a + c) * ((m.choose (a + c + 2) : ℝ) * ((a + c + 2).choose (a + 1) : ℝ)
      * ((n : ℝ) - 1) / (n : ℝ) ^ (a + c + 1)) := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold occPP hOP
  rw [show a + 1 + (c + 1) = a + c + 2 by ring, div_pow]
  field_simp
  ring

theorem dPP_succ (n m a c : ℕ) (hn : 0 < n) :
    dPP n m (a + 1) (c + 1) = (-1 : ℝ) ^ (a + c) * ((((a + c + 2).choose (a + 1) : ℝ) - 2 * ((a + c).choose a : ℝ))
      * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose (a + c) : ℝ)) / (n : ℝ) ^ (a + c + 1)) := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD : ((a + c + 2).choose (a + 1) : ℝ) - 2 * ((a + c).choose a : ℝ)
      = ((a + c).choose (a + 1) : ℝ) + (if 1 ≤ a then ((a + c).choose (a - 1) : ℝ) else 0) := by
    have h := choose_two_split (a + c) a
    have h' : ((a + c + 2).choose (a + 1) : ℝ) = ((a + c).choose (a + 1) : ℝ) + 2 * ((a + c).choose a : ℝ)
        + (if 1 ≤ a then ((a + c).choose (a - 1) : ℝ) else 0) := by
      rw [h]; split_ifs <;> push_cast <;> ring
    rw [h']; ring
  have t1 : (if 2 ≤ c + 1 then hOP (m - 3) (a + 1) (c + 1 - 2) n else 0)
      = ((m - 3).choose (a + c) : ℝ) * ((a + c).choose (a + 1) : ℝ) * (-1 / (n : ℝ)) ^ (a + c) := by
    rcases c with _ | c
    · simp
    · rw [if_pos (show 2 ≤ c + 1 + 1 by omega)]
      unfold hOP
      rw [show c + 1 + 1 - 2 = c by omega, show a + 1 + c = a + (c + 1) by ring]
  have t2 : (if 2 ≤ a + 1 then hOP (m - 3) (a + 1 - 2) (c + 1) n else 0)
      = ((m - 3).choose (a + c) : ℝ) * (if 1 ≤ a then ((a + c).choose (a - 1) : ℝ) else 0)
        * (-1 / (n : ℝ)) ^ (a + c) := by
    rcases a with _ | a
    · simp
    · rw [if_pos (show 2 ≤ a + 1 + 1 by omega), if_pos (show 1 ≤ a + 1 by omega)]
      unfold hOP
      rw [show a + 1 + 1 - 2 = a by omega, show a + 1 - 1 = a by omega, show a + (c + 1) = a + 1 + c by ring]
  unfold dPP
  rw [t1, t2, hD, div_pow]
  field_simp
  ring

/-- Interior entries, in the large regime. -/
theorem gPP_interior (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m)
    (a c : ℕ) (hk : a + c ≤ 4 * Nat.log 2 (Fintype.card G) + 4) :
    |gPP G m (a + 1) (c + 1)| ≤ 288 * 200000000 * ((1 : ℝ) / 4) ^ (a + c) * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set L := ⌈(6 * (((a + c : ℕ) : ℝ) + 2) + 3) * Real.log ((Fintype.card G : ℝ) + 1)⌉₊ with hL
  obtain ⟨H1, H2, H3⟩ := Lk_facts (Fintype.card G) (Nat.log 2 (Fintype.card G)) (a + c) L hb40 hbn hl1 hlb hk hL
  have hE := EFP_second G m a c L hm hm2 H1 H2
  have hn0 : 0 < Fintype.card G := by omega
  have e : gPP G m (a + 1) (c + 1) = (-1 : ℝ) ^ (a + c) * (EFP G (Fintype.card G) m (a + 1) (c + 1)
        - (m.choose (a + c + 2) : ℝ) * ((a + c + 2).choose (a + 1) : ℝ)
            * ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) ^ (a + c + 1)
        + ((tcount G : ℝ) - 1) * (((a + c + 2).choose (a + 1) : ℝ) - 2 * ((a + c).choose a : ℝ))
            * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose (a + c) : ℝ))
            / (Fintype.card G : ℝ) ^ (a + c + 1)) := by
    unfold gPP
    rw [occPP_succ _ _ _ _ hn0, dPP_succ _ _ _ _ hn0, show a + 1 + (c + 1) = a + c + 2 by ring]
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine le_trans hE ?_
  obtain ⟨_, hL3, _⟩ := setup_facts H1 H2
  set k := a + c with hk'
  set lam := Real.log ((Fintype.card G : ℝ) + 1) with hlam
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL2 : (L : ℝ) ^ 2 ≤ 36 * ((k : ℝ) + 3) ^ 2 * lam ^ 2 := by
    have : (L : ℝ) ≤ 6 * ((k : ℝ) + 3) * lam := by
      have := H3; push_cast at this; nlinarith
    have h0 : (0 : ℝ) ≤ L := by positivity
    calc (L : ℝ) ^ 2 ≤ (6 * ((k : ℝ) + 3) * lam) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = _ := by ring
  have hpoly := poly72 (k : ℝ) (L : ℝ) lam hk0 hL1 hL2
  have hCb : ((k + 2).choose (a + 1) : ℝ) ≤ 4 * 2 ^ k := by
    have : ((k + 2).choose (a + 1) : ℝ) ≤ 2 ^ (k + 2) := by exact_mod_cast Nat.choose_le_two_pow _ _
    rw [pow_add] at this; linarith
  have hfd := fact_decay k
  have hP0 : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  calc ((k + 2).choose (a + 1) : ℝ) * ((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ))
      ≤ (4 * 2 ^ k) * (72 * ((k : ℝ) + 3) ^ 5 * lam ^ 2 / (k.factorial : ℝ)) := by
        apply mul_le_mul hCb (div_le_div_of_nonneg_right (by linarith) hf.le) (by positivity) (by positivity)
    _ = 288 * (((k : ℝ) + 3) ^ 5 * 2 ^ k / (k.factorial : ℝ)) * lam ^ 2 := by ring
    _ ≤ 288 * (200000000 * ((1 : ℝ) / 4) ^ k) * lam ^ 2 := by gcongr
    _ = _ := by ring

/-! ### Assembly of `E Z_m(Z_m-1)` -/

theorem sum_gPP_bound (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m) :
    |∑ a ∈ range (2 * Nat.log 2 (Fintype.card G) + 2 + 1), ∑ c ∈ range (2 * Nat.log 2 (Fintype.card G) + 2 + 1),
        gPP G m a c|
      ≤ 2 * ((2 * (Nat.log 2 (Fintype.card G) : ℝ) + 1) + 1440000 * Real.log (Fintype.card G + 1) ^ 2)
        + 512 * 200000000 * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hbb : Nat.log 2 (Fintype.card G) = b := rfl
  rw [square_split, gPP_zero_zero G m, zero_add]
  rw [Finset.sum_congr rfl (fun a _ => gPP_comm_edge G m (a + 1) (by omega))]
  rw [show 2 * b + 2 = (2 * b + 1) + 1 by ring, Finset.sum_range_succ', gPP_zero_one G m hm (by omega), add_zero]
  set E := ∑ k ∈ range (2 * b + 1), gPP G m 0 (k + 1 + 1)
  set I := ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1), gPP G m (a + 1) (c + 1)
  have hl2 : 0 ≤ lam ^ 2 := sq_nonneg _
  have hE : |E| ≤ (2 * (b : ℝ) + 1) + 1440000 * lam ^ 2 := by
    calc |E| ≤ ∑ k ∈ range (2 * b + 1), |gPP G m 0 (k + 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (2 * b + 1), (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) * lam ^ 2) :=
          Finset.sum_le_sum (fun k hk => gPP_edge G hlarge m hm hm2 k (by have := Finset.mem_range.mp hk; omega))
      _ = ((2 * b + 1 : ℕ) : ℝ) + (∑ k ∈ range (2 * b + 1), ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)) * lam ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
      _ ≤ (2 * (b : ℝ) + 1) + 1440000 * lam ^ 2 := by
          have := series_bound (2 * b + 1)
          push_cast; nlinarith
  have hI : |I| ≤ 512 * 200000000 * lam ^ 2 := by
    calc |I| ≤ ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1), |gPP G m (a + 1) (c + 1)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a _ => ?_))
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1),
            288 * 200000000 * lam ^ 2 * (((1 : ℝ) / 4) ^ a * ((1 : ℝ) / 4) ^ c) := by
          refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun c hc => ?_))
          have ha' := Finset.mem_range.mp ha
          have hc' := Finset.mem_range.mp hc
          refine le_trans (gPP_interior G hlarge m hm hm2 a c (by omega)) (le_of_eq ?_)
          rw [pow_add]; ring
      _ = 288 * 200000000 * lam ^ 2 * ((∑ a ∈ range (2 * b + 1 + 1), ((1 : ℝ) / 4) ^ a)
            * (∑ c ∈ range (2 * b + 1 + 1), ((1 : ℝ) / 4) ^ c)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
      _ ≤ 288 * 200000000 * lam ^ 2 * (4 / 3 * (4 / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (geom_quarter_le _) (geom_quarter_le _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      _ ≤ 512 * 200000000 * lam ^ 2 := by nlinarith
  have hsum := abs_add_le (E + E) I
  have h2 := abs_add_le E E
  linarith

set_option maxHeartbeats 1600000 in
theorem trunc_boundP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m) :
    2 * ((Fintype.card G : ℝ) - 1) * CrP G (Fintype.card G) m (2 * Nat.log 2 (Fintype.card G) + 2 + 1)
      + EFP G (Fintype.card G) m (2 * Nat.log 2 (Fintype.card G) + 2 + 1) (2 * Nat.log 2 (Fintype.card G) + 2 + 1)
      ≤ 7000000000 + (2880000 + 288 * 200000000) * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  have hEF0 := EFP_eq_gPP G m (2 * Nat.log 2 (Fintype.card G) + 2 + 1) (2 * Nat.log 2 (Fintype.card G) + 2 + 1)
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  set lam := Real.log ((n : ℝ) + 1) with hlam
  set R := 2 * b + 2 with hR
  have hbb : Nat.log 2 (Fintype.card G) = b := rfl
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  set T := (tcount G : ℝ) - 1 with hT
  have hT0 : 0 ≤ T := by
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hTn : T ≤ n := by
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hnn : n * n ≤ 2 ^ R := by
    have : n * n < 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_lt_mul'' hnb hnb
    have e : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ R := by rw [← pow_add, hR]; ring_nf
    omega
  have hfR1 : (n : ℝ) * n ≤ ((R + 1).factorial : ℝ) := by
    have h := two_pow_le_factorial_succ R
    exact_mod_cast (show n * n ≤ (R + 1).factorial by omega)
  have hfRpos : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (n : ℝ) * n ≤ (4 : ℝ) ^ (b + 1) := by
    have : (n : ℝ) * n ≤ (2 : ℝ) ^ R := by exact_mod_cast hnn
    have e : (2 : ℝ) ^ R = 4 ^ (b + 1) := by
      rw [hR, show 2 * b + 2 = 2 * (b + 1) by ring, pow_mul]; norm_num
    linarith
  have hn4 : (n : ℝ) ≤ (4 : ℝ) ^ (b + 1) := by
    have : (n : ℝ) ≤ n * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    linarith
  have hprod : (4 : ℝ) ^ (b + 1) * ((1 : ℝ) / 4) ^ (b + 1) = 1 := by rw [← mul_pow]; norm_num
  have hq4 : ((1 : ℝ) / 4) ^ (R + 1 + (R + 1)) ≤ ((1 : ℝ) / 4) ^ (b + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the C_{R+1} term
  have hCr : CrP G n m (R + 1) ≤ 2 / n + 1440000 * lam ^ 2 / n := by
    have h := CrP_second_large G hlarge m hm hm2 (2 * b + 1) (by omega)
    rw [show 2 * b + 1 + 2 = R + 1 by omega, show 2 * b + 1 + 1 = R by omega] at h
    have hterm : ((((2 * b + 1 : ℕ) : ℝ) + 3) ^ 3 * (6 * ((2 * b + 1 : ℕ) : ℝ) + 16) ^ 2 / ((2 * b + 1).factorial : ℝ))
        ≤ 1440000 := by
      have hS := series_bound (2 * b + 2)
      refine le_trans (Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))) hS
    have hτ : 0 ≤ ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose (2 * b + 1) : ℝ))
        / (n : ℝ) ^ R := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (div_nonneg hT0 hn1.le) (by positivity)
    have ho : (m.choose (R + 1) : ℝ) / (n : ℝ) ^ R ≤ 1 / n := by
      refine le_trans (choose_div_pow_leP n m R (by omega) hm) ?_
      rw [div_le_div_iff₀ hfRpos hN]; nlinarith
    have hup := (abs_le.mp h).2
    have hB : (1 + (((2 * b + 1 : ℕ) : ℝ) + 3) ^ 3 * (6 * ((2 * b + 1 : ℕ) : ℝ) + 16) ^ 2 / ((2 * b + 1).factorial : ℝ)
        * lam ^ 2) / n ≤ (1 + 1440000 * lam ^ 2) / n := by
      apply div_le_div_of_nonneg_right _ hN.le
      have := mul_le_mul_of_nonneg_right hterm (sq_nonneg lam)
      linarith
    have e : (1 + 1440000 * lam ^ 2) / (n : ℝ) + 1 / n = 2 / n + 1440000 * lam ^ 2 / n := by ring
    linarith
  have hT1 : 2 * ((n : ℝ) - 1) * CrP G n m (R + 1) ≤ 4 + 2880000 * lam ^ 2 := by
    have hCr0 : 0 ≤ CrP G n m (R + 1) := by unfold CrP; positivity
    calc 2 * ((n : ℝ) - 1) * CrP G n m (R + 1) ≤ 2 * (n : ℝ) * (2 / n + 1440000 * lam ^ 2 / n) := by
          apply mul_le_mul (by linarith) hCr hCr0 (by positivity)
      _ = 4 + 2880000 * lam ^ 2 := by field_simp; ring
  -- the F_{R+1,R+1} term
  have he : (-1 : ℝ) ^ (R + 1 + (R + 1)) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hEF : EFP G n m (R + 1) (R + 1) = gPP G m (R + 1) (R + 1) + occPP n m (R + 1) (R + 1)
      - T * dPP n m (R + 1) (R + 1) := by
    rw [he, one_mul] at hEF0; exact hEF0
  have hgb : |gPP G m (R + 1) (R + 1)| ≤ 288 * 200000000 * lam ^ 2 := by
    refine le_trans (gPP_interior G hlarge m hm hm2 R R (by omega)) ?_
    have hq : ((1 : ℝ) / 4) ^ (R + R) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 288 * 200000000 * lam ^ 2 := by positivity
    nlinarith
  have hob : |occPP n m (R + 1) (R + 1)| ≤ 200000000 := by
    unfold occPP
    have h := hOP_bound m n (R + 1) (R + 1) hm (by omega)
    have hnn1 : (n : ℝ) * ((n : ℝ) - 1) ≤ (4 : ℝ) ^ (b + 1) := by nlinarith
    rw [abs_mul, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1))]
    calc (n : ℝ) * ((n : ℝ) - 1) * |hOP m (R + 1) (R + 1) n|
        ≤ (4 : ℝ) ^ (b + 1) * (200000000 * ((1 : ℝ) / 4) ^ (b + 1)) :=
          mul_le_mul hnn1 (le_trans h (mul_le_mul_of_nonneg_left hq4 (by norm_num))) (abs_nonneg _) (by positivity)
      _ = 200000000 * ((4 : ℝ) ^ (b + 1) * ((1 : ℝ) / 4) ^ (b + 1)) := by ring
      _ = 200000000 := by rw [hprod, mul_one]
  have hdb : T * |dPP n m (R + 1) (R + 1)| ≤ 6400000000 := by
    have h := dPP_bound n m (R + 1) (R + 1) hm (by omega)
    calc T * |dPP n m (R + 1) (R + 1)| ≤ (4 : ℝ) ^ (b + 1) * (6400000000 * ((1 : ℝ) / 4) ^ (b + 1)) :=
          mul_le_mul (le_trans hTn hn4) (le_trans h (mul_le_mul_of_nonneg_left hq4 (by norm_num)))
            (abs_nonneg _) (by positivity)
      _ = 6400000000 * ((4 : ℝ) ^ (b + 1) * ((1 : ℝ) / 4) ^ (b + 1)) := by ring
      _ = 6400000000 := by rw [hprod, mul_one]
  have hEFb : EFP G n m (R + 1) (R + 1) ≤ 288 * 200000000 * lam ^ 2 + 200000000 + 6400000000 := by
    rw [hEF]
    have h1 := (abs_le.mp hgb).2
    have h2 := (abs_le.mp hob).2
    have h3 : -(T * dPP n m (R + 1) (R + 1)) ≤ 6400000000 := by
      have := neg_abs_le (dPP n m (R + 1) (R + 1))
      have : -(T * dPP n m (R + 1) (R + 1)) ≤ T * |dPP n m (R + 1) (R + 1)| := by nlinarith
      linarith
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- `E Z_m(Z_m-1) = n(n-1)(1-2/n)^m - 2(t-1)(m-2)/n (1-2/n)^{m-3} + O(log² n)`. -/
theorem EZZP_expansion (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m) :
    |EZZP G (Fintype.card G) m
        - (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) * (1 - 2 / (Fintype.card G : ℝ)) ^ m
        + 2 * ((tcount G : ℝ) - 1)
          * (((m - 2 : ℕ) : ℝ) / (Fintype.card G : ℝ) * (1 - 2 / (Fintype.card G : ℝ)) ^ (m - 3))|
      ≤ 10 ^ 12 * Real.log (Fintype.card G + 1) ^ 2 := by
  have hTB := trunc_boundP G hlarge m hm hm2
  have hGB := sum_gPP_bound G hlarge m hm hm2
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  set lam := Real.log ((n : ℝ) + 1) with hlam
  set R := 2 * b + 2 with hR
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  set T := (tcount G : ℝ) - 1 with hT
  have hT0 : 0 ≤ T := by
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hTn : T ≤ n := by
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hB := averaged_pair_bonferroniP G n m hne R
  set S := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), (-1 : ℝ) ^ (a + c) * EFP G n m a c with hS
  set SO := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), occPP n m a c with hSO
  set SD := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), dPP n m a c with hSD
  set SG := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), gPP G m a c with hSG
  have hdec : SG = S - SO + T * SD := by
    simp only [hSG, hS, hSO, hSD, gPP, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, hT, hndef]
  have hnn : (n : ℝ) * n ≤ (2 : ℝ) ^ R := by
    have : n * n ≤ 2 ^ R := by
      have : n * n < 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_lt_mul'' hnb hnb
      have e : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ R := by rw [← pow_add, hR]; ring_nf
      omega
    exact_mod_cast this
  have hp : (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (R + 1) = 1 / 2 := by
    rw [pow_succ ((1 : ℝ) / 2) R, ← mul_assoc, ← mul_pow]; norm_num
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  -- occupancy
  have hocc : |SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ m| ≤ 4 * 200000000 := by
    have h := occ_squareP n m R hm (by omega)
    have hSO' : SO = (n : ℝ) * ((n : ℝ) - 1) * ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), hOP m a c n := by
      rw [hSO, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      rfl
    rw [hSO', ← mul_sub, abs_mul, abs_of_nonneg (by nlinarith)]
    have hnn' : (n : ℝ) * ((n : ℝ) - 1) ≤ (2 : ℝ) ^ R := by nlinarith
    calc (n : ℝ) * ((n : ℝ) - 1) * |_| ≤ (2 : ℝ) ^ R * (8 * 200000000 * ((1 : ℝ) / 2) ^ (R + 1)) :=
          mul_le_mul hnn' h (abs_nonneg _) (by positivity)
      _ = 8 * 200000000 * ((2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (R + 1)) := by ring
      _ = 4 * 200000000 := by rw [hp]; norm_num
  -- size-2 sum
  have hdp : |T * (SD - 2 * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * (1 - 2 / (n : ℝ)) ^ (m - 3)))| ≤ 4 * 6400000000 := by
    have h := dPP_squareP n m R hm (by omega)
    have hn2R : (n : ℝ) ≤ (2 : ℝ) ^ R := by nlinarith
    rw [abs_mul, abs_of_nonneg hT0]
    calc T * |_| ≤ (2 : ℝ) ^ R * (8 * 6400000000 * ((1 : ℝ) / 2) ^ (R + 1)) :=
          mul_le_mul (le_trans hTn hn2R) h (abs_nonneg _) (by positivity)
      _ = 8 * 6400000000 * ((2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (R + 1)) := by ring
      _ = 4 * 6400000000 := by rw [hp]; norm_num
  -- truncation
  have hBR : |EZZP G n m - S| ≤ 7000000000 + (2880000 + 288 * 200000000) * lam ^ 2 :=
    le_trans hB hTB
  have hSGb : |SG| ≤ 2 * ((2 * (b : ℝ) + 1) + 1440000 * lam ^ 2) + 512 * 200000000 * lam ^ 2 := by
    rw [hSG]; exact hGB
  -- combine
  set Q := (1 - 2 / (n : ℝ)) ^ m
  set D2 := 2 * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * (1 - 2 / (n : ℝ)) ^ (m - 3))
  have key : EZZP G n m - (n : ℝ) * ((n : ℝ) - 1) * Q
        + 2 * T * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * (1 - 2 / (n : ℝ)) ^ (m - 3))
      = (EZZP G n m - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * Q) - T * (SD - D2) + SG := by
    rw [hdec]; ring
  rw [key]
  have h1 := abs_add_le ((EZZP G n m - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * Q) - T * (SD - D2)) SG
  have h2 := abs_sub ((EZZP G n m - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * Q)) (T * (SD - D2))
  have h3 := abs_add_le (EZZP G n m - S) (SO - (n : ℝ) * ((n : ℝ) - 1) * Q)
  have hb' : (b : ℝ) ≤ 2 * lam ^ 2 := by nlinarith
  linarith

/-! ## The variance -/

/-- The occupancy variance for `m` balls in `n` boxes. -/
noncomputable def VoccP (n m : ℕ) : ℝ :=
  (n : ℝ) * (1 - 1 / (n : ℝ)) ^ m + (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ m
    - (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ (2 * m)

/-- The cross term: `(m-2)/n · (n q^m q^{m-3} - (n-1) p^{m-3}) = O(1)`. -/
theorem bracketP (n m : ℕ) (hn : 4 ≤ n) (hm2 : 2 ≤ m) (hm : m ≤ n) :
    |((m - 2 : ℕ) : ℝ) / (n : ℝ) * ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ m * (1 - 1 / (n : ℝ)) ^ (m - 3)
        - ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ (m - 3))| ≤ 3 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have : m - 2 = 0 := by omega
    rw [this]; simp
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  rw [show s + 3 - 3 = s by omega]
  have hf0 : 0 ≤ ((s + 3 - 2 : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hf1 : ((s + 3 - 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast (show s + 3 - 2 ≤ n by omega)
  set q := 1 - 1 / (n : ℝ) with hq
  set p := 1 - 2 / (n : ℝ) with hp
  set y := 1 / ((n : ℝ) * ((n : ℝ) - 2)) with hy
  have hsq : q ^ 2 = p * (1 + y) := by rw [hq, hp, hy]; field_simp; ring
  have hnq : (n : ℝ) * q = (n : ℝ) - 1 := by rw [hq]; field_simp
  have hp0 : 0 ≤ p := by rw [hp, sub_nonneg, div_le_one hN]; linarith
  have hp1 : p ≤ 1 := by have : 0 ≤ 2 / (n : ℝ) := by positivity
                         rw [hp]; linarith
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, div_le_one hN]; linarith
  have hq1 : q ≤ 1 := by have : 0 ≤ 1 / (n : ℝ) := by positivity
                         rw [hq]; linarith
  have hps0 : 0 ≤ p ^ s := pow_nonneg hp0 s
  have hps1 : p ^ s ≤ 1 := pow_le_one₀ hp0 hp1
  have hy0 : 0 ≤ y := by positivity
  set A := (1 + y) ^ s with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by linarith)
  have e2 : (q ^ 2) ^ s = p ^ s * A := by rw [hsq, mul_pow]
  have e3 : q ^ (s + 3) * q ^ s = q ^ 3 * (q ^ 2) ^ s := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hid : (n : ℝ) * q ^ (s + 3) * q ^ s - ((n : ℝ) - 1) * p ^ s = p ^ s * (((n : ℝ) - 1) * (q ^ 2 * A - 1)) := by
    rw [mul_assoc (n : ℝ), e3, e2]
    linear_combination (q ^ 2 * p ^ s * A) * hnq
  -- bounds on A
  set u := (n : ℝ) * y with hu
  have hu' : u = 1 / ((n : ℝ) - 2) := by rw [hu, hy]; field_simp
  have hu0 : 0 ≤ u := by rw [hu']; positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu', div_le_div_iff₀ hn2 (by norm_num)]; linarith
  have hupp : (1 + y) ^ n ≤ 1 + u + u ^ 2 := by
    have h1 : (1 + y) ^ n ≤ Real.exp y ^ n := by
      apply pow_le_pow_left₀ (by linarith)
      have := Real.add_one_le_exp y; linarith
    have h2 : Real.exp y ^ n = Real.exp u := by rw [← Real.exp_nat_mul]
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg hu0]; linarith)
    have h4 := (abs_le.mp h3).2
    linarith
  have hAn : A ≤ (1 + y) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hq2 : 1 - 2 / (n : ℝ) ≤ q ^ 2 := by
    rw [hsq]; nlinarith
  have hq21 : q ^ 2 ≤ 1 := by nlinarith
  have hW1 : -(2 / (n : ℝ)) ≤ q ^ 2 * A - 1 := by nlinarith
  have hW2 : q ^ 2 * A - 1 ≤ u + u ^ 2 := by nlinarith
  have hnu : ((n : ℝ) - 1) * u = 1 + u := by rw [hu']; field_simp; ring
  have hY1 : -2 ≤ ((n : ℝ) - 1) * (q ^ 2 * A - 1) := by
    have h := mul_le_mul_of_nonneg_left hW1 (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
    have e : ((n : ℝ) - 1) * -(2 / (n : ℝ)) = -2 + 2 / n := by field_simp; ring
    have : 0 ≤ 2 / (n : ℝ) := by positivity
    linarith
  have hY2 : ((n : ℝ) - 1) * (q ^ 2 * A - 1) ≤ 9 / 4 := by
    have h := mul_le_mul_of_nonneg_left hW2 (show (0 : ℝ) ≤ (n : ℝ) - 1 by linarith)
    have e' : ((n : ℝ) - 1) * (u + u ^ 2) = (1 + u) * (1 + u) := by
      have : ((n : ℝ) - 1) * (u + u ^ 2) = (((n : ℝ) - 1) * u) * (1 + u) := by ring
      rw [this, hnu]
    nlinarith
  rw [hid, abs_mul, abs_of_nonneg hf0, abs_mul, abs_of_nonneg hps0]
  have hY : |((n : ℝ) - 1) * (q ^ 2 * A - 1)| ≤ 9 / 4 := by rw [abs_le]; constructor <;> linarith
  calc ((s + 3 - 2 : ℕ) : ℝ) / (n : ℝ) * (p ^ s * |((n : ℝ) - 1) * (q ^ 2 * A - 1)|)
      ≤ 1 * (1 * (9 / 4)) :=
        mul_le_mul hf1 (mul_le_mul hps1 hY (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    _ ≤ 3 := by norm_num

set_option maxHeartbeats 1600000 in
/-- **Variance for the first `m` steps**, large regime. -/
theorem variance_largeP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m) :
    |VarNP G (Fintype.card G) m - VoccP (Fintype.card G) m| ≤ 2 * 10 ^ 12 * Real.log (Fintype.card G + 1) ^ 2 := by
  have hZ := EZZP_expansion G hlarge m hm hm2
  have hE := second_orderP_large G hlarge m hm hm2
  have hW := bracketP (Fintype.card G) m (by omega) hm2 hm
  rw [var_identityP G m]
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  set T := (tcount G : ℝ) - 1 with hT
  set τ := T / ((n : ℝ) - 1) with hτ
  have hT0 : 0 ≤ T := by
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hτ0 : 0 ≤ τ := div_nonneg hT0 hn1.le
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hn1]
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hTτ : T = ((n : ℝ) - 1) * τ := by rw [hτ]; field_simp
  set q := 1 - 1 / (n : ℝ) with hq
  set p := 1 - 2 / (n : ℝ) with hp
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, div_le_one hN]; exact_mod_cast (show 1 ≤ n by omega)
  have hq1 : q ≤ 1 := by have : 0 ≤ 1 / (n : ℝ) := by positivity
                         rw [hq]; linarith
  set c1 := ((m - 2 : ℕ) : ℝ) * q ^ (m - 3) / n with hc1
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  have hc11 : c1 ≤ 1 := by
    rw [hc1, div_le_one hN]
    have h1 : q ^ (m - 3) ≤ 1 := pow_le_one₀ hq0 hq1
    have h2 : ((m - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m - 2 ≤ n by omega)
    calc ((m - 2 : ℕ) : ℝ) * q ^ (m - 3) ≤ (n : ℝ) * 1 :=
          mul_le_mul h2 h1 (pow_nonneg hq0 _) hN.le
      _ = n := mul_one _
  set ε := ENP G n m - (n : ℝ) * (1 - q ^ m) - τ * c1 with hε
  have hεb : |ε| ≤ 2880010 * lam ^ 2 / n := hE
  have hε1 : |ε| ≤ 1 := by
    refine le_trans hεb ?_
    rw [div_le_one hN]
    have h1 : (2880010 * ((b : ℝ) + 1) ^ 2) ≤ (n : ℝ) := by
      have := eps_small b hb40
      have : 2880010 * (b + 1) ^ 2 ≤ n := le_trans this hbn
      exact_mod_cast this
    have h2 : lam ^ 2 ≤ ((b : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hlb 2
    nlinarith
  set W := ((m - 2 : ℕ) : ℝ) / (n : ℝ) * ((n : ℝ) * q ^ m * q ^ (m - 3) - ((n : ℝ) - 1) * p ^ (m - 3)) with hWdef
  set η := EZZP G n m - (n : ℝ) * ((n : ℝ) - 1) * p ^ m
      + 2 * T * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * p ^ (m - 3)) with hη
  set z0 := (n : ℝ) * q ^ m with hz0
  have hz00 : 0 ≤ z0 := by rw [hz0]; positivity
  have hzn : z0 ≤ n := by
    rw [hz0]
    calc (n : ℝ) * q ^ m ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hN.le
      _ = n := mul_one _
  set δ := ((n : ℝ) - ENP G n m) - z0 with hδ
  have hδe : δ = -(τ * c1) - ε := by rw [hδ, hε, hz0]; ring
  have hδb : |δ| ≤ 2 := by
    rw [hδe]
    have h1 : |τ * c1| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hτ0 hc10)]; nlinarith
    have := abs_sub (-(τ * c1)) ε
    rw [abs_neg] at this
    linarith
  have key : EZZP G n m + ((n : ℝ) - ENP G n m) - ((n : ℝ) - ENP G n m) ^ 2 - VoccP n m
      = η + 2 * τ * W + 2 * z0 * ε + δ - δ ^ 2 := by
    unfold VoccP
    rw [← hq, ← hp, show q ^ (2 * m) = (q ^ m) ^ 2 by rw [mul_comm, pow_mul]]
    simp only [hη, hWdef, hδ, hε, hc1, hz0]
    linear_combination (-2 * (((m - 2 : ℕ) : ℝ) / (n : ℝ) * p ^ (m - 3))) * hTτ
  rw [key]
  have hA : |2 * τ * W| ≤ 6 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hτ0)]
    calc 2 * τ * |W| ≤ 2 * 1 * 3 := mul_le_mul (by linarith) hW (abs_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  have hB : |2 * z0 * ε| ≤ 2 * 2880010 * lam ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * z0)]
    calc 2 * z0 * |ε| ≤ 2 * (n : ℝ) * (2880010 * lam ^ 2 / n) :=
          mul_le_mul (by linarith) hεb (abs_nonneg _) (by positivity)
      _ = 2 * 2880010 * lam ^ 2 := by field_simp
  have hC : |δ ^ 2| ≤ 4 := by
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδb 2
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hη' : |η| ≤ 10 ^ 12 * lam ^ 2 := hZ
  have t1 := abs_add_le η (2 * τ * W)
  have t2 := abs_add_le (η + 2 * τ * W) (2 * z0 * ε)
  have t3 := abs_add_le (η + 2 * τ * W + 2 * z0 * ε) δ
  have t4 := abs_sub (η + 2 * τ * W + 2 * z0 * ε + δ) (δ ^ 2)
  linarith

theorem VarNP_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ)
    (hm : m ≤ Fintype.card G) :
    |VarNP G (Fintype.card G) m| ≤ (Fintype.card G : ℝ) ^ 2 := by
  set n := Fintype.card G
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hE0, hEm⟩ := ENP_bounds G n m hm hne
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hNd : ∀ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ≤ n := by
    intro σ
    have : NdistP (σ : Fin n → G) m ≤ n := by
      unfold NdistP
      calc _ ≤ (Tm n m).card := Finset.card_image_le
        _ = m := card_Tm hm
        _ ≤ n := hm
    exact_mod_cast this
  have hS0 : 0 ≤ (∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) := by
    positivity
  have hSn : (∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) ≤ (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpos]
    calc ∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ^ 2 ≤ ∑ _σ : Fin n ≃ G, (n : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun σ _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hNd σ) 2)
      _ = (n : ℝ) ^ 2 * Fintype.card (Fin n ≃ G) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hE2 : ENP G n m ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hE0 (le_trans hEm hmn) 2
  have hE20 : 0 ≤ ENP G n m ^ 2 := sq_nonneg _
  unfold VarNP
  rw [abs_le]; constructor <;> linarith

theorem VoccP_bound (n m : ℕ) (hn : 2 ≤ n) : |VoccP n m| ≤ 3 * (n : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 0 ≤ 1 - 1 / (n : ℝ) ∧ 1 - 1 / (n : ℝ) ≤ 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hN]; exact_mod_cast (show 1 ≤ n by omega)
    · have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
  have h2 : 0 ≤ 1 - 2 / (n : ℝ) ∧ 1 - 2 / (n : ℝ) ≤ 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn
    · have : 0 ≤ 2 / (n : ℝ) := by positivity
      linarith
  have a1 : 0 ≤ (1 - 1 / (n : ℝ)) ^ m := pow_nonneg h1.1 _
  have a2 : (1 - 1 / (n : ℝ)) ^ m ≤ 1 := pow_le_one₀ h1.1 h1.2
  have b1 : 0 ≤ (1 - 2 / (n : ℝ)) ^ m := pow_nonneg h2.1 _
  have b2 : (1 - 2 / (n : ℝ)) ^ m ≤ 1 := pow_le_one₀ h2.1 h2.2
  have c1 : 0 ≤ (1 - 1 / (n : ℝ)) ^ (2 * m) := pow_nonneg h1.1 _
  have c2 : (1 - 1 / (n : ℝ)) ^ (2 * m) ≤ 1 := pow_le_one₀ h1.1 h1.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold VoccP
  rw [abs_le]; constructor <;> nlinarith

/-- **Variance for the first `m` steps.** Uniformly over finite abelian groups of order `n` and
    `2 ≤ m ≤ n`, `Var N_m = V_occ(n,m) + O(log² n)`. -/
theorem variance_thmP :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ),
      2 ≤ m → m ≤ Fintype.card G →
      |VarNP G (Fintype.card G) m - VoccP (Fintype.card G) m| ≤ C * Real.log (Fintype.card G + 1) ^ 2 := by
  refine ⟨2 ^ 82, ?_⟩
  intro G _ _ _ m hm2 hm
  set n := Fintype.card G with hndef
  have hn2 : 2 ≤ n := le_trans hm2 hm
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam1 : 1 ≤ Real.log ((n : ℝ) + 1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hl2 : 1 ≤ Real.log ((n : ℝ) + 1) ^ 2 := by nlinarith
  rcases Nat.lt_or_ge n (2 ^ 40) with hsmall | hlarge
  · have hV := VarNP_bounds G m hm
    have hO := VoccP_bound n m hn2
    have hn40 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsmall.le
    have hsq : (n : ℝ) ^ 2 ≤ 2 ^ 80 := by
      calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 40) ^ 2 := pow_le_pow_left₀ hN.le hn40 2
        _ = 2 ^ 80 := by norm_num
    have hBl : (2 : ℝ) ^ 82 ≤ 2 ^ 82 * Real.log ((n : ℝ) + 1) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hl2
    have := abs_sub (VarNP G n m) (VoccP n m)
    have h82 : (4 : ℝ) * 2 ^ 80 = 2 ^ 82 := by norm_num
    linarith
  · have h1 := variance_largeP G hlarge m hm hm2
    have hc : (2 : ℝ) * 10 ^ 12 ≤ 2 ^ 82 := by norm_num
    have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) ^ 2 by positivity)
    linarith

end Prefix
end LevConjecture
