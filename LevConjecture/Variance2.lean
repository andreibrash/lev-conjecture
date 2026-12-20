import LevConjecture.Variance

open Finset Complex

namespace LevConjecture

/-! ## Theorem 3: analytic lemmas -/

theorem pow8_le_factorial (k : ℕ) : (k + 3) ^ 5 * 8 ^ k ≤ 200000000 * k.factorial := by
  rcases Nat.lt_or_ge k 13 with hk | hk
  · interval_cases k <;> norm_num [Nat.factorial]
  · induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      rw [Nat.factorial_succ]
      have h1 : 10 * (k + 4) ≤ 11 * (k + 3) := by omega
      have h2 : (10 * (k + 4)) ^ 5 ≤ (11 * (k + 3)) ^ 5 := Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow] at h2
      have h8 : 13 * (k + 3) ^ 5 ≤ (k + 1) * (k + 3) ^ 5 := Nat.mul_le_mul_right _ (by omega)
      have h5 : 100000 * (8 * (k + 4) ^ 5) ≤ 100000 * ((k + 1) * (k + 3) ^ 5) := by
        calc 100000 * (8 * (k + 4) ^ 5) = 8 * (10 ^ 5 * (k + 4) ^ 5) := by ring
          _ ≤ 8 * (11 ^ 5 * (k + 3) ^ 5) := Nat.mul_le_mul_left _ h2
          _ = (8 * 11 ^ 5) * (k + 3) ^ 5 := by ring
          _ ≤ (100000 * 13) * (k + 3) ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 100000 * (13 * (k + 3) ^ 5) := by ring
          _ ≤ 100000 * ((k + 1) * (k + 3) ^ 5) := Nat.mul_le_mul_left _ h8
      have h4 : 8 * (k + 4) ^ 5 ≤ (k + 1) * (k + 3) ^ 5 := Nat.le_of_mul_le_mul_left h5 (by norm_num)
      calc (k + 1 + 3) ^ 5 * 8 ^ (k + 1) = (8 * (k + 4) ^ 5) * 8 ^ k := by ring
        _ ≤ ((k + 1) * (k + 3) ^ 5) * 8 ^ k := Nat.mul_le_mul_right _ h4
        _ = (k + 1) * ((k + 3) ^ 5 * 8 ^ k) := by ring
        _ ≤ (k + 1) * (200000000 * k.factorial) := Nat.mul_le_mul_left _ ih
        _ = 200000000 * ((k + 1) * k.factorial) := by ring

/-- `2^k (k+3)^5 / k! ≤ M / 4^k`. -/
theorem fact_decay (k : ℕ) :
    ((k : ℝ) + 3) ^ 5 * 2 ^ k / (k.factorial : ℝ) ≤ 200000000 * ((1 : ℝ) / 4) ^ k := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := pow8_le_factorial k
  have hR : ((k : ℝ) + 3) ^ 5 * 8 ^ k ≤ 200000000 * (k.factorial : ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ hf]
  have h4 : ((1 : ℝ) / 4) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ^ k = 2 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
  have : ((k : ℝ) + 3) ^ 5 * 2 ^ k = (((k : ℝ) + 3) ^ 5 * 8 ^ k) * ((1 : ℝ) / 4) ^ k := by
    rw [h8, show ((k : ℝ) + 3) ^ 5 * (2 ^ k * 4 ^ k) * ((1 : ℝ) / 4) ^ k
      = ((k : ℝ) + 3) ^ 5 * 2 ^ k * (((1 : ℝ) / 4) ^ k * 4 ^ k) by ring, h4, mul_one]
  rw [this]
  calc ((k : ℝ) + 3) ^ 5 * 8 ^ k * ((1 : ℝ) / 4) ^ k ≤ 200000000 * (k.factorial : ℝ) * ((1 : ℝ) / 4) ^ k :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

theorem H2_big (b : ℕ) (hb : 40 ≤ b) :
    3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2))) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h2 : b * 40 ≤ b * b := Nat.mul_le_mul_left b hb
    have h1 : b * b * 40 ≤ b * b * b := Nat.mul_le_mul_left (b * b) hb
    have h0 : b * b * b * 40 ≤ b * b * b * b := Nat.mul_le_mul_left (b * b * b) hb
    have hstep : 3 * ((4 * (b + 1) + 6) * ((4 * (b + 1) + 6) * ((24 * (b + 1) + 39) * (b + 1 + 1) + 2)))
        ≤ 2 * (3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2)))) := by
      ring_nf; ring_nf at h0 h1 h2; nlinarith [h0, h1, h2]
    calc _ ≤ 2 * (3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2)))) := hstep
      _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1) := by ring

theorem choose_mul_eq (n i j : ℕ) :
    n.choose (i + j) * (i + j).choose i = n.choose i * (n - i).choose j := by
  by_cases h : i + j ≤ n
  · rw [Nat.choose_mul (n := n) (k := i + j) (s := i) (by omega)]; congr 2; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i + j), zero_mul]
    by_cases hi : i ≤ n
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - i < j), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < i), zero_mul]

theorem binom_sum_ext (m N : ℕ) (hm : m ≤ N) (x : ℝ) :
    ∑ j ∈ range (N + 1), (m.choose j : ℝ) * x ^ j = (1 + x) ^ m := by
  rw [show (1 : ℝ) + x = x + 1 by ring, add_pow]
  have e : ∑ j ∈ range (m + 1), x ^ j * 1 ^ (m - j) * (m.choose j : ℝ)
      = ∑ j ∈ range (m + 1), (m.choose j : ℝ) * x ^ j :=
    Finset.sum_congr rfl (fun j _ => by rw [one_pow]; ring)
  rw [e]
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem occ_pair_identity (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (n.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * x ^ (i + j) = (1 + 2 * x) ^ n := by
  have h1 : ∀ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (n.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) * x ^ (i + j)
      = (n.choose i : ℝ) * x ^ i * (1 + x) ^ (n - i) := by
    intro i hi
    have hin : i ≤ n := by simp at hi; omega
    rw [← binom_sum_ext (n - i) n (by omega) x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := choose_mul_eq n i j
    have h' : (n.choose (i + j) : ℝ) * ((i + j).choose i : ℝ) = (n.choose i : ℝ) * ((n - i).choose j : ℝ) := by
      exact_mod_cast this
    rw [h', pow_add]; ring
  rw [Finset.sum_congr rfl h1, show (1 : ℝ) + 2 * x = x + (1 + x) by ring, add_pow]
  refine Finset.sum_congr rfl (fun i _ => by ring)

#print axioms occ_pair_identity
#print axioms H2_big
#print axioms fact_decay

theorem geom_quarter_le (s : Finset ℕ) : ∑ j ∈ s, ((1 : ℝ) / 4) ^ j ≤ 4 / 3 := by
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ range N := ⟨s.sup id + 1, fun x hx => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  calc ∑ j ∈ s, ((1 : ℝ) / 4) ^ j ≤ ∑ j ∈ range N, ((1 : ℝ) / 4) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)
    _ = (((1 : ℝ) / 4) ^ N - 1) / (1 / 4 - 1) := geom_sum_eq (show (1 : ℝ) / 4 ≠ 1 by norm_num) N
    _ ≤ 4 / 3 := by
        have : 0 ≤ ((1 : ℝ) / 4) ^ N := by positivity
        rw [show (((1 : ℝ) / 4) ^ N - 1) / (1 / 4 - 1) = (4 / 3) * (1 - ((1 : ℝ) / 4) ^ N) by ring]
        nlinarith

theorem geom_half_le (s : Finset ℕ) : ∑ j ∈ s, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ range N := ⟨s.sup id + 1, fun x hx => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩
  calc ∑ j ∈ s, ((1 : ℝ) / 2) ^ j ≤ ∑ j ∈ range N, ((1 : ℝ) / 2) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le N

/-- Splitting a square sum into the corner, the two edges and the interior. -/
theorem square_split (g : ℕ → ℕ → ℝ) (R : ℕ) :
    ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), g a b
      = g 0 0 + ∑ b ∈ range R, g 0 (b + 1) + ∑ a ∈ range R, g (a + 1) 0
        + ∑ a ∈ range R, ∑ b ∈ range R, g (a + 1) (b + 1) := by
  rw [Finset.sum_range_succ']
  simp_rw [Finset.sum_range_succ' (fun b => g _ b)]
  rw [Finset.sum_add_distrib]
  ring

/-- Truncating a double sum to a square: if `|f i j| ≤ M 4^{-(i+j)}`, the part outside
    `[0,R]²` is at most `8 M 2^{-(R+1)}`. -/
theorem square_tail (f : ℕ → ℕ → ℝ) (R N : ℕ) (hRN : R ≤ N) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i j, |f i j| ≤ M * ((1 : ℝ) / 4) ^ (i + j)) :
    |∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i j
      - ∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), f i j| ≤ 8 * M * ((1 : ℝ) / 2) ^ (R + 1) := by
  have hs : ∀ (g : ℕ → ℝ), ∑ i ∈ range (N + 1), g i = ∑ i ∈ range (R + 1), g i + ∑ i ∈ Ico (R + 1) (N + 1), g i :=
    fun g => (Finset.sum_range_add_sum_Ico g (by omega)).symm
  have hsplit : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), f i j
      - ∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), f i j
      = ∑ i ∈ range (R + 1), ∑ j ∈ Ico (R + 1) (N + 1), f i j
        + ∑ i ∈ Ico (R + 1) (N + 1), ∑ j ∈ range (N + 1), f i j := by
    rw [hs (fun i => ∑ j ∈ range (N + 1), f i j)]
    simp_rw [hs (fun j => f _ j)]
    rw [Finset.sum_add_distrib]; ring
  rw [hsplit]
  have hq : ∀ i j, R + 1 ≤ j → ((1 : ℝ) / 4) ^ (i + j) ≤ ((1 : ℝ) / 2) ^ (R + 1) * ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ j := by
    intro i j hj
    have e : ((1 : ℝ) / 4) ^ (i + j) = ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ i * (((1 : ℝ) / 2) ^ j * ((1 : ℝ) / 2) ^ j) := by
      rw [pow_add, show (1 : ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num, mul_pow, mul_pow]
    rw [e]
    have h1 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : ((1 : ℝ) / 2) ^ j ≤ ((1 : ℝ) / 2) ^ (R + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have h0 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ i := by positivity
    have h0' : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ j := by positivity
    calc ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ i * (((1 : ℝ) / 2) ^ j * ((1 : ℝ) / 2) ^ j)
        ≤ ((1 : ℝ) / 2) ^ i * 1 * (((1 : ℝ) / 2) ^ (R + 1) * ((1 : ℝ) / 2) ^ j) := by gcongr
      _ = _ := by ring
  set c := ((1 : ℝ) / 2) ^ (R + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hb1 : |∑ i ∈ range (R + 1), ∑ j ∈ Ico (R + 1) (N + 1), f i j| ≤ 4 * M * c := by
    calc _ ≤ ∑ i ∈ range (R + 1), ∑ j ∈ Ico (R + 1) (N + 1), |f i j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (R + 1), ∑ j ∈ Ico (R + 1) (N + 1), M * (c * ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ j) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => ?_))
          have hj' : R + 1 ≤ j := (Finset.mem_Ico.mp hj).1
          exact le_trans (hf i j) (mul_le_mul_of_nonneg_left (hq i j hj') hM)
      _ = M * c * ((∑ i ∈ range (R + 1), ((1 : ℝ) / 2) ^ i) * (∑ j ∈ Ico (R + 1) (N + 1), ((1 : ℝ) / 2) ^ j)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ M * c * (2 * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (geom_half_le _) (geom_half_le _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      _ = 4 * M * c := by ring
  have hb2 : |∑ i ∈ Ico (R + 1) (N + 1), ∑ j ∈ range (N + 1), f i j| ≤ 4 * M * c := by
    calc _ ≤ ∑ i ∈ Ico (R + 1) (N + 1), ∑ j ∈ range (N + 1), |f i j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico (R + 1) (N + 1), ∑ j ∈ range (N + 1), M * (c * ((1 : ℝ) / 2) ^ j * ((1 : ℝ) / 2) ^ i) := by
          refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j _ => ?_))
          have hi' : R + 1 ≤ i := (Finset.mem_Ico.mp hi).1
          refine le_trans (hf i j) (mul_le_mul_of_nonneg_left ?_ hM)
          rw [add_comm i j]; exact hq j i hi'
      _ = M * c * ((∑ i ∈ Ico (R + 1) (N + 1), ((1 : ℝ) / 2) ^ i) * (∑ j ∈ range (N + 1), ((1 : ℝ) / 2) ^ j)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ M * c * (2 * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (geom_half_le _) (geom_half_le _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      _ = 4 * M * c := by ring
  calc _ ≤ |∑ i ∈ range (R + 1), ∑ j ∈ Ico (R + 1) (N + 1), f i j|
        + |∑ i ∈ Ico (R + 1) (N + 1), ∑ j ∈ range (N + 1), f i j| := abs_add_le _ _
    _ ≤ 4 * M * c + 4 * M * c := add_le_add hb1 hb2
    _ = 8 * M * c := by ring

theorem choose_div_fact (k j : ℕ) (h : j ≤ k) :
    (k.choose j : ℝ) / (k.factorial : ℝ) = 1 / ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
  have := Nat.choose_mul_factorial_mul_factorial h
  have hR : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast this
  have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < ((k - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h0 : (0 : ℝ) < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos h
  rw [← hR]; field_simp

/-- `f2 a = 1/(a-2)!` for `a ≥ 2`, else `0`. -/
noncomputable def f2 (a : ℕ) : ℝ := if 2 ≤ a then 1 / ((a - 2).factorial : ℝ) else 0

/-- The weight of the size-2 correction: `[C(k+2,a+1) - 2 C(k,a)]/k! = 1/((a-1)!(b+1)!) + 1/((a+1)!(b-1)!)`. -/
theorem dweight (a b : ℕ) :
    (((a + b + 2).choose (a + 1) : ℝ) - 2 * ((a + b).choose a : ℝ)) / ((a + b).factorial : ℝ)
      = f2 (a + 1) / ((b + 1).factorial : ℝ) + f2 (b + 1) / ((a + 1).factorial : ℝ) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [f2]
  · simp only [f2, show ¬ (2 ≤ 0 + 1) by omega, if_false, zero_div, zero_add,
      show 2 ≤ b + 1 + 1 by omega, if_true, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Nat.choose_one_right, Nat.choose_zero_right, show b + 1 + 1 - 2 = b by omega, Nat.factorial_succ]
    have hf : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    push_cast; field_simp; ring
  · simp only [f2, show ¬ (2 ≤ 0 + 1) by omega, if_false, zero_div, add_zero,
      show 2 ≤ a + 1 + 1 by omega, if_true, Nat.factorial_one, Nat.cast_one, div_one]
    rw [show a + 1 + 2 = (a + 1 + 1) + 1 by ring, Nat.choose_succ_self_right, Nat.choose_self,
      show a + 1 + 1 - 2 = a by omega, Nat.factorial_succ]
    have hf : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    push_cast; field_simp; ring
  · simp only [f2, show 2 ≤ a + 1 + 1 by omega, show 2 ≤ b + 1 + 1 by omega, if_true,
      show a + 1 + 1 - 2 = a by omega, show b + 1 + 1 - 2 = b by omega]
    set k := a + 1 + (b + 1) with hk
    have hP : k.choose (a + 1) * 2 + k.choose a + k.choose (a + 2) = (k + 2).choose (a + 1 + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ' k (a + 1)]
      ring
    have hP' : ((k + 2).choose (a + 1 + 1) : ℝ) = 2 * (k.choose (a + 1) : ℝ) + (k.choose a : ℝ) + (k.choose (a + 2) : ℝ) := by
      rw [← hP]; push_cast; ring
    rw [show a + 1 + (b + 1) + 2 = k + 2 by omega, hP']
    have e1 := choose_div_fact k a (by omega)
    have e2 := choose_div_fact k (a + 2) (by omega)
    rw [show k - a = b + 2 by omega] at e1
    rw [show k - (a + 2) = b by omega] at e2
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have : (2 * (k.choose (a + 1) : ℝ) + (k.choose a : ℝ) + (k.choose (a + 2) : ℝ) - 2 * (k.choose (a + 1) : ℝ))
        / (k.factorial : ℝ) = (k.choose a : ℝ) / (k.factorial : ℝ) + (k.choose (a + 2) : ℝ) / (k.factorial : ℝ) := by
      ring
    rw [this, e1, e2]
    have h1 : ((b + 2).factorial : ℝ) = ((b + 1 + 1).factorial : ℝ) := rfl
    have h2 : ((a + 2).factorial : ℝ) = ((a + 1 + 1).factorial : ℝ) := rfl
    rw [h1, h2]
    have ha : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hb : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have ha' : (0 : ℝ) < ((a + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hb' : (0 : ℝ) < ((b + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp

#print axioms square_tail
#print axioms dweight

/-! ### The size-2 double sum and the occupancy double sum -/

noncomputable def dP (a b : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a + b) * (f2 a / (b.factorial : ℝ) + f2 b / (a.factorial : ℝ))

theorem dP_square (R : ℕ) :
    ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), dP a b
      = 2 * ((∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * f2 a) * (∑ b ∈ range (R + 1), (-1 : ℝ) ^ b / (b.factorial : ℝ))) := by
  unfold dP
  have h1 : ∀ a b : ℕ, (-1 : ℝ) ^ (a + b) * (f2 a / (b.factorial : ℝ) + f2 b / (a.factorial : ℝ))
      = ((-1 : ℝ) ^ a * f2 a) * ((-1 : ℝ) ^ b / (b.factorial : ℝ))
        + ((-1 : ℝ) ^ b * f2 b) * ((-1 : ℝ) ^ a / (a.factorial : ℝ)) := by
    intro a b; rw [pow_add]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.sum_mul_sum]
  ring

theorem f2_sum (m : ℕ) :
    ∑ a ∈ range (m + 3), (-1 : ℝ) ^ a * f2 a = ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [show m + 3 = (m + 1) + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [f2, show ¬ (2 ≤ 0 + 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [if_pos (by omega), show j + 1 + 1 - 2 = j by omega, show j + 1 + 1 = j + 2 by ring, pow_add]
  ring

theorem exp_neg_two : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
  rw [← Real.exp_add]; norm_num

theorem dP_square_approx (b : ℕ) (hb : 1 ≤ b) :
    |∑ a ∈ range (2 * b + 3), ∑ c ∈ range (2 * b + 3), dP a c - 2 * Real.exp (-2)|
      ≤ 4 / ((2 * b).factorial : ℝ) := by
  rw [show 2 * b + 3 = (2 * b + 2) + 1 by ring, dP_square, show 2 * b + 2 + 1 = 2 * b + 3 by ring,
    show 2 * b + 3 = (2 * b) + 3 by ring, f2_sum, show 2 * b + 3 = (2 * b + 2) + 1 by ring]
  set P1 := ∑ j ∈ range (2 * b + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)
  set P2 := ∑ j ∈ range (2 * b + 2 + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)
  have hf : (0 : ℝ) < ((2 * b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e1 : |Real.exp (-1) - P1| ≤ 1 / ((2 * b).factorial : ℝ) := exp_neg_one_tail (2 * b) (by omega)
  have e2 : |Real.exp (-1) - P2| ≤ 1 / ((2 * b).factorial : ℝ) := by
    refine le_trans (exp_neg_one_tail (2 * b + 2) (by omega)) ?_
    exact one_div_le_one_div_of_le hf (by exact_mod_cast Nat.factorial_le (by omega))
  have hε : 1 / ((2 * b).factorial : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ ((2 * b).factorial : ℝ) := by
      have h := two_pow_le_factorial_succ (2 * b - 1)
      rw [show 2 * b - 1 + 1 = 2 * b by omega] at h
      have : 2 ≤ 2 ^ (2 * b - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show 2 ≤ (2 * b).factorial by omega)
    exact one_div_le_one_div_of_le (by norm_num) this
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hP2 : |P2| ≤ 1 := by
    have := (abs_le.mp e2); rw [abs_le]; constructor <;> linarith
  have key : 2 * (P1 * P2) - 2 * Real.exp (-2)
      = 2 * ((P1 - Real.exp (-1)) * P2 + Real.exp (-1) * (P2 - Real.exp (-1))) := by
    rw [← exp_neg_two]; ring
  rw [key, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |(P1 - Real.exp (-1)) * P2| ≤ 1 / ((2 * b).factorial : ℝ) := by
    rw [abs_mul, abs_sub_comm]
    calc |Real.exp (-1) - P1| * |P2| ≤ 1 / ((2 * b).factorial : ℝ) * 1 :=
          mul_le_mul e1 hP2 (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h2 : |Real.exp (-1) * (P2 - Real.exp (-1))| ≤ 1 / ((2 * b).factorial : ℝ) := by
    rw [abs_mul, abs_sub_comm, abs_of_pos hexp0]
    calc Real.exp (-1) * |Real.exp (-1) - P2| ≤ 1 * (1 / ((2 * b).factorial : ℝ)) :=
          mul_le_mul (by linarith) e2 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have := abs_add_le ((P1 - Real.exp (-1)) * P2) (Real.exp (-1) * (P2 - Real.exp (-1)))
  have e4 : 4 / ((2 * b).factorial : ℝ) = 2 * (1 / ((2 * b).factorial : ℝ) + 1 / ((2 * b).factorial : ℝ)) := by ring
  rw [e4]
  linarith

theorem exp_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-1) * (1 - 1 / (n : ℝ)) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
    have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
    have h2 : Real.exp (1 / (m : ℝ)) ^ m = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    linarith
  have hq : 1 - 1 / ((m + 1 : ℕ) : ℝ) = 1 / (1 + 1 / (m : ℝ)) := by
    push_cast; field_simp; ring
  have hpos : (0 : ℝ) < (1 + 1 / (m : ℝ)) ^ m := by positivity
  rw [pow_succ, hq, one_div_pow]
  have h1 : Real.exp (-1) ≤ 1 / (1 + 1 / (m : ℝ)) ^ m := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hx
  have h0 : (0 : ℝ) ≤ 1 / (1 + 1 / (m : ℝ)) := by positivity
  nlinarith

/-- The occupancy double sum, truncated to the square `[0,R]²`. -/
theorem occ_square (n R : ℕ) (hRn : R ≤ n) (hn : 1 ≤ n) :
    |∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1),
        (n.choose (a + c) : ℝ) * ((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)
      - (1 - 2 / (n : ℝ)) ^ n| ≤ 8 * 200000000 * ((1 : ℝ) / 2) ^ (R + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hid := occ_pair_identity n (-1 / (n : ℝ))
  rw [show 1 + 2 * (-1 / (n : ℝ)) = 1 - 2 / (n : ℝ) by ring] at hid
  rw [← hid, abs_sub_comm]
  apply square_tail _ R n hRn _ (by norm_num)
  intro i j
  set s := i + j
  have hc : ((s.choose i : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.choose_le_two_pow s i
  have hcn := choose_div_pow_le_inv_fact n s hn
  have hfd := fact_decay s
  have hf : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.choose s : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s.choose i : ℝ)), abs_pow, abs_div, abs_neg, abs_one,
    abs_of_pos hN, one_div_pow]
  have h3 : (1 : ℝ) ≤ ((s : ℝ) + 3) ^ 5 := one_le_pow₀ (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)
  calc (n.choose s : ℝ) * (s.choose i : ℝ) * (1 / (n : ℝ) ^ s)
      = (s.choose i : ℝ) * ((n.choose s : ℝ) / (n : ℝ) ^ s) := by ring
    _ ≤ 2 ^ s * (1 / (s.factorial : ℝ)) := mul_le_mul hc hcn (by positivity) (by positivity)
    _ ≤ ((s : ℝ) + 3) ^ 5 * 2 ^ s / (s.factorial : ℝ) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hf.le
        nlinarith [show (0 : ℝ) < 2 ^ s by positivity]
    _ ≤ _ := hfd

#print axioms dP_square_approx
#print axioms exp_lower
#print axioms occ_square

theorem poly72 (k L lam : ℝ) (hk : 0 ≤ k) (hL : 1 ≤ L) (hL2 : L ^ 2 ≤ 36 * (k + 3) ^ 2 * lam ^ 2) :
    ((k ^ 2 + k + 1) * (k + 3) + 7) * L ^ 2 + (k + 1) * (k + 2) ≤ 72 * (k + 3) ^ 5 * lam ^ 2 := by
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hP0 : 0 ≤ (k + 1) * (k + 2) := by positivity
  have hA : (k + 1) * (k + 2) ≤ (k + 1) * (k + 2) * L ^ 2 := le_mul_of_one_le_right hP0 hLsq
  have hB : ((k ^ 2 + k + 1) * (k + 3) + 7) + (k + 1) * (k + 2) ≤ 2 * (k + 3) ^ 3 := by
    nlinarith [pow_nonneg hk 3, pow_nonneg hk 2]
  have hB0 : 0 ≤ ((k ^ 2 + k + 1) * (k + 3) + 7) + (k + 1) * (k + 2) := by positivity
  have hC : (((k ^ 2 + k + 1) * (k + 3) + 7) + (k + 1) * (k + 2)) * L ^ 2
      ≤ 2 * (k + 3) ^ 3 * (36 * (k + 3) ^ 2 * lam ^ 2) :=
    mul_le_mul hB hL2 (by positivity) (by positivity)
  have e : 2 * (k + 3) ^ 3 * (36 * (k + 3) ^ 2 * lam ^ 2) = 72 * (k + 3) ^ 5 * lam ^ 2 := by ring
  nlinarith

/-! ### Entry-wise estimates -/

theorem EF_interior (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (a c L : ℕ)
    (H1 : (6 * (((a + c : ℕ) : ℝ) + 2) + 3) * Real.log (Fintype.card G + 1) ≤ L)
    (H2 : 3 * ((a + c + 2) * ((a + c + 2) * (L + 1))) ≤ Fintype.card G)
    (hLl : (L : ℝ) ≤ (6 * ((a + c : ℕ) : ℝ) + 16) * Real.log (Fintype.card G + 1)) :
    |(-1 : ℝ) ^ (a + c) * EF G (Fintype.card G) (a + 1) (c + 1)
        - (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) * ((Fintype.card G).choose (a + c + 2) : ℝ)
            * ((a + c + 2).choose (a + 1) : ℝ) * (-1 / (Fintype.card G : ℝ)) ^ (a + c + 2)
        + ((tcount G : ℝ) - 1) * dP (a + 1) (c + 1)|
      ≤ 288 * 200000000 * ((1 : ℝ) / 4) ^ (a + c) * Real.log (Fintype.card G + 1) ^ 2 := by
  have hE := EF_second G a c L H1 H2
  set n := Fintype.card G with hndef
  set k := a + c with hk
  set lam := Real.log ((n : ℝ) + 1) with hlam
  obtain ⟨hn1, hL3, hnL⟩ := setup_facts H1 H2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkn : k + 3 ≤ n := by
    have : (k + 2) * 1 ≤ (k + 2) * ((k + 2) * (L + 1)) :=
      Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    omega
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  set C := ((k + 2).choose (a + 1) : ℝ) with hC
  set d := ((k + 2).choose (a + 1) : ℝ) - 2 * (k.choose a : ℝ) with hd
  set g := ((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) with hg
  set T := (tcount G : ℝ) - 1 with hT
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  have hT0 : 0 ≤ T := by
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hTn : T ≤ n := by
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hdw := dweight a c
  rw [← hk] at hdw
  have hdk : d / (k.factorial : ℝ) = f2 (a + 1) / ((c + 1).factorial : ℝ) + f2 (c + 1) / ((a + 1).factorial : ℝ) := by
    rw [hd]; exact hdw
  have hf2 : ∀ x, 0 ≤ f2 x := fun x => by unfold f2; split_ifs <;> positivity
  have hd0 : 0 ≤ d := by
    have : 0 ≤ d / (k.factorial : ℝ) := by rw [hdk]; have := hf2 (a + 1); have := hf2 (c + 1); positivity
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [h.2, hf])
  have hdC : d ≤ C := by
    have : (0 : ℝ) ≤ (k.choose a : ℝ) := by positivity
    rw [hd]; linarith
  have hdP : dP (a + 1) (c + 1) = (-1 : ℝ) ^ k * (d / (k.factorial : ℝ)) := by
    unfold dP; rw [hdk, show a + 1 + (c + 1) = k + 2 by omega, pow_add]; norm_num
  have hocc : (n : ℝ) * ((n : ℝ) - 1) * (n.choose (k + 2) : ℝ) * C * (-1 / (n : ℝ)) ^ (k + 2)
      = (-1 : ℝ) ^ k * ((n.choose (k + 2) : ℝ) * C * ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)) := by
    rw [div_pow, show k + 2 = (k + 1) + 1 by ring, pow_succ (n : ℝ) (k + 1), show k + 1 + 1 = k + 2 by ring,
      pow_add (-1 : ℝ) k 2]
    field_simp
  rw [show a + c + 2 = k + 2 by omega, hocc, hdP]
  have hGR := gap_two_ratio n k hkn
  rw [← hg] at hGR
  set X := EF G n (a + 1) (c + 1)
  set Occ := (n.choose (k + 2) : ℝ) * C * ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
  have hE' : |X - Occ + T * d * g / (n : ℝ) ^ (k + 1)|
      ≤ C * ((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ)) := by
    convert hE using 3 <;> push_cast <;> ring
  have hsplit : (-1 : ℝ) ^ k * X - (-1 : ℝ) ^ k * Occ + T * ((-1 : ℝ) ^ k * (d / (k.factorial : ℝ)))
      = (-1 : ℝ) ^ k * ((X - Occ + T * d * g / (n : ℝ) ^ (k + 1))
          - T * d * (g / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))) := by ring
  rw [hsplit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h2 : |T * d * (g / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))|
      ≤ C * (((k : ℝ) + 1) * ((k : ℝ) + 2) / (k.factorial : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hT0, abs_of_nonneg hd0]
    calc T * d * |g / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ)|
        ≤ n * C * (((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n)) :=
          mul_le_mul (mul_le_mul hTn hdC hd0 hN.le) hGR (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL2 : (L : ℝ) ^ 2 ≤ 36 * ((k : ℝ) + 3) ^ 2 * lam ^ 2 := by
    have : (L : ℝ) ≤ 6 * ((k : ℝ) + 3) * lam := by
      have := hLl; push_cast at this; nlinarith
    have h0 : (0 : ℝ) ≤ L := by positivity
    calc (L : ℝ) ^ 2 ≤ (6 * ((k : ℝ) + 3) * lam) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = _ := by ring
  have hpoly := poly72 (k : ℝ) (L : ℝ) lam hk0 hL1 hL2
  have hCb : C ≤ 4 * 2 ^ k := by
    rw [hC]
    have : ((k + 2).choose (a + 1) : ℝ) ≤ 2 ^ (k + 2) := by exact_mod_cast Nat.choose_le_two_pow _ _
    rw [pow_add] at this; linarith
  have hC0 : 0 ≤ C := by positivity
  have hfd := fact_decay k
  calc |X - Occ + T * d * g / (n : ℝ) ^ (k + 1) - T * d * (g / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))|
      ≤ |X - Occ + T * d * g / (n : ℝ) ^ (k + 1)| + |T * d * (g / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))| :=
        abs_sub _ _
    _ ≤ C * ((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ))
        + C * (((k : ℝ) + 1) * ((k : ℝ) + 2) / (k.factorial : ℝ)) := add_le_add hE' h2
    _ = C * (((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 + ((k : ℝ) + 1) * ((k : ℝ) + 2))
          / (k.factorial : ℝ)) := by ring
    _ ≤ (4 * 2 ^ k) * (72 * ((k : ℝ) + 3) ^ 5 * lam ^ 2 / (k.factorial : ℝ)) :=
        mul_le_mul hCb (div_le_div_of_nonneg_right hpoly hf.le) (by positivity) (by positivity)
    _ = 288 * (((k : ℝ) + 3) ^ 5 * 2 ^ k / (k.factorial : ℝ)) * lam ^ 2 := by ring
    _ ≤ 288 * (200000000 * ((1 : ℝ) / 4) ^ k) * lam ^ 2 := by gcongr
    _ = _ := by ring

#print axioms EF_interior

theorem EF_zero_left (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n b : ℕ) (hb : 1 ≤ b) :
    EF G n 0 b = ((Fintype.card G : ℝ) - 1) * Cr G n b := by
  unfold EF Cr
  simp_rw [Fab_zero_left _ b hb]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem EF_zero_right (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n a : ℕ) (ha : 1 ≤ a) :
    EF G n a 0 = ((Fintype.card G : ℝ) - 1) * Cr G n a := by
  unfold EF Cr
  simp_rw [Fab_zero_right _ a ha]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem EF_zero_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) :
    EF G n 0 0 = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  unfold EF
  simp_rw [Fab_zero_zero]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The occupancy value of `F_{a,c}`, with its sign. -/
noncomputable def occP (n a c : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * (n.choose (a + c) : ℝ) * ((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c)

/-- The entry error. -/
noncomputable def gP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (a c : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a + c) * EF G (Fintype.card G) a c - occP (Fintype.card G) a c
    + ((tcount G : ℝ) - 1) * dP a c

theorem dP_comm (a c : ℕ) : dP a c = dP c a := by unfold dP; rw [add_comm a c]; ring

theorem gP_zero_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : gP G 0 0 = 0 := by
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  unfold gP occP dP f2
  rw [EF_zero_zero G _ hne]
  simp

theorem gP_zero_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (hn : 1 ≤ Fintype.card G) :
    gP G 0 1 = 0 := by
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast hn
  unfold gP occP dP f2
  rw [EF_zero_left G _ 1 le_rfl, Cr_one G _ hne]
  simp only [zero_add, pow_one, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, mul_one]
  norm_num
  field_simp
  ring

theorem gP_comm_edge (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (a : ℕ) (ha : 1 ≤ a) :
    gP G a 0 = gP G 0 a := by
  unfold gP occP
  rw [EF_zero_left G _ a ha, EF_zero_right G _ a ha, dP_comm a 0]
  simp

/-- Edge entries: `F_{0,k+2} = (n-1) C_{k+2}` and Theorem 2's estimate. -/
theorem gP_edge (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (k : ℕ) (hk : k ≤ 2 * Nat.log 2 (Fintype.card G) + 1) :
    |gP G 0 (k + 2)| ≤ 1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
          * Real.log (Fintype.card G + 1) ^ 2 := by
  have hC := Cr_second_large G hlarge k hk
  set n := Fintype.card G with hndef
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set E := Cr G n (k + 2) - (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
      + ((tcount G : ℝ) - 1) / (((n : ℝ) - 1) * (k.factorial : ℝ)) with hE
  have hg : gP G 0 (k + 2) = (-1 : ℝ) ^ k * (((n : ℝ) - 1) * E) := by
    unfold gP occP dP f2
    rw [EF_zero_left G _ (k + 2) (by omega), ← hndef]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, show ¬ (2 ≤ 0) by omega,
      if_false, zero_div, show 2 ≤ k + 2 by omega, if_true, show k + 2 - 2 = k by omega,
      Nat.factorial_zero, div_one]
    rw [hE, div_pow, pow_add (-1 : ℝ) k 2, show k + 2 = (k + 1) + 1 by ring, pow_succ (n : ℝ) (k + 1)]
    field_simp
  rw [hg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos hn1]
  set B := (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
          * Real.log ((n : ℝ) + 1) ^ 2)
  have hB0 : 0 ≤ B := by positivity
  calc ((n : ℝ) - 1) * |E| ≤ ((n : ℝ) - 1) * (B / n) := mul_le_mul_of_nonneg_left hC hn1.le
    _ ≤ (n : ℝ) * (B / n) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B := by field_simp

#print axioms gP_edge
#print axioms gP_zero_one

/-! ### Assembly of `E Z(Z-1)` -/

theorem big_facts (n : ℕ) (hlarge : 2 ^ 40 ≤ n) :
    40 ≤ Nat.log 2 n ∧ 2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) ∧
      1 ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ (Nat.log 2 n : ℝ) + 1 ∧
      (Nat.log 2 n : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
  set b := Nat.log 2 n with hbdef
  have hb40 : 40 ≤ b := Nat.le_log_of_pow_le (by norm_num) hlarge
  have hbn : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnb : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hb40, hbn, hnb, ?_, ?_, ?_⟩
  · apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  · have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hnb
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    nlinarith
  · have h1 : ((2 : ℝ) ^ b) ≤ (n : ℝ) + 1 := by
      have : ((2 ^ b : ℕ) : ℝ) ≤ n := by exact_mod_cast hbn
      push_cast at this; linarith
    have h2 : Real.log ((2 : ℝ) ^ b) ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith

theorem Lk_facts (n b k L : ℕ) (hb : 40 ≤ b) (hbn : 2 ^ b ≤ n)
    (hl1 : 1 ≤ Real.log ((n : ℝ) + 1)) (hlb : Real.log ((n : ℝ) + 1) ≤ (b : ℝ) + 1) (hk : k ≤ 4 * b + 4)
    (hL : L = ⌈(6 * ((k : ℝ) + 2) + 3) * Real.log ((n : ℝ) + 1)⌉₊) :
    (6 * ((k : ℝ) + 2) + 3) * Real.log ((n : ℝ) + 1) ≤ L ∧ 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ n ∧
      (L : ℝ) ≤ (6 * (k : ℝ) + 16) * Real.log ((n : ℝ) + 1) := by
  set lam := Real.log ((n : ℝ) + 1)
  have hLlo : (6 * ((k : ℝ) + 2) + 3) * lam ≤ L := by rw [hL]; exact Nat.le_ceil _
  have hLhi : (L : ℝ) ≤ (6 * ((k : ℝ) + 2) + 3) * lam + 1 := by
    rw [hL]; exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hk' : (k : ℝ) ≤ 4 * (b : ℝ) + 4 := by exact_mod_cast hk
  refine ⟨hLlo, ?_, by nlinarith⟩
  have hLb : L ≤ (24 * b + 39) * (b + 1) + 1 := by
    have : (L : ℝ) ≤ ((24 * (b : ℝ) + 39) * ((b : ℝ) + 1) + 1) := by
      have h1 : (6 * ((k : ℝ) + 2) + 3) ≤ 24 * (b : ℝ) + 39 := by linarith
      have h2 := mul_le_mul h1 hlb (by linarith) (by positivity)
      linarith
    exact_mod_cast this
  have hpoly := H2_big b hb
  have hk2 : k + 2 ≤ 4 * b + 6 := by omega
  calc 3 * ((k + 2) * ((k + 2) * (L + 1)))
      ≤ 3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2))) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul hk2 (Nat.mul_le_mul hk2 (by omega))
    _ ≤ 2 ^ b := hpoly
    _ ≤ n := hbn

/-- Interior entries, in the large regime. -/
theorem gP_interior (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (a c : ℕ) (hk : a + c ≤ 4 * Nat.log 2 (Fintype.card G) + 4) :
    |gP G (a + 1) (c + 1)| ≤ 288 * 200000000 * ((1 : ℝ) / 4) ^ (a + c) * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set L := ⌈(6 * (((a + c : ℕ) : ℝ) + 2) + 3) * Real.log ((Fintype.card G : ℝ) + 1)⌉₊ with hL
  obtain ⟨H1, H2, H3⟩ := Lk_facts (Fintype.card G) (Nat.log 2 (Fintype.card G)) (a + c) L hb40 hbn hl1 hlb hk hL
  have h := EF_interior G a c L H1 H2 H3
  have e : gP G (a + 1) (c + 1) = (-1 : ℝ) ^ (a + c) * EF G (Fintype.card G) (a + 1) (c + 1)
        - (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) * ((Fintype.card G).choose (a + c + 2) : ℝ)
            * ((a + c + 2).choose (a + 1) : ℝ) * (-1 / (Fintype.card G : ℝ)) ^ (a + c + 2)
        + ((tcount G : ℝ) - 1) * dP (a + 1) (c + 1) := by
    unfold gP occP
    rw [show a + 1 + (c + 1) = a + c + 2 by ring, pow_add (-1 : ℝ) (a + c) 2]
    norm_num
  rw [e]; exact h

theorem occ_term_bound (n s i : ℕ) (hn : 1 ≤ n) :
    |(n.choose s : ℝ) * (s.choose i : ℝ) * (-1 / (n : ℝ)) ^ s| ≤ 200000000 * ((1 : ℝ) / 4) ^ s := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((s.choose i : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.choose_le_two_pow s i
  have hcn := choose_div_pow_le_inv_fact n s hn
  have hfd := fact_decay s
  have hf : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.choose s : ℝ)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s.choose i : ℝ)), abs_pow, abs_div, abs_neg, abs_one,
    abs_of_pos hN, one_div_pow]
  have h3 : (1 : ℝ) ≤ ((s : ℝ) + 3) ^ 5 := one_le_pow₀ (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg s; linarith)
  calc (n.choose s : ℝ) * (s.choose i : ℝ) * (1 / (n : ℝ) ^ s)
      = (s.choose i : ℝ) * ((n.choose s : ℝ) / (n : ℝ) ^ s) := by ring
    _ ≤ 2 ^ s * (1 / (s.factorial : ℝ)) := mul_le_mul hc hcn (by positivity) (by positivity)
    _ ≤ ((s : ℝ) + 3) ^ 5 * 2 ^ s / (s.factorial : ℝ) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hf.le
        nlinarith [show (0 : ℝ) < 2 ^ s by positivity]
    _ ≤ _ := hfd

theorem abs_dP_le (a c : ℕ) : |dP a c| ≤ 1 / (c.factorial : ℝ) + 1 / (a.factorial : ℝ) := by
  have hf2 : ∀ x, 0 ≤ f2 x ∧ f2 x ≤ 1 := by
    intro x; unfold f2; split_ifs
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast Nat.factorial_pos _)]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact ⟨le_rfl, zero_le_one⟩
  unfold dP
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have ha : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : (0 : ℝ) < (c.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨h1, h2⟩ := hf2 a
  obtain ⟨h3, h4⟩ := hf2 c
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add (div_le_div_of_nonneg_right h2 hc.le) (div_le_div_of_nonneg_right h4 ha.le)

#print axioms gP_interior

theorem sum_gP_bound (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) :
    |∑ a ∈ range (2 * Nat.log 2 (Fintype.card G) + 2 + 1), ∑ c ∈ range (2 * Nat.log 2 (Fintype.card G) + 2 + 1),
        gP G a c|
      ≤ 2 * ((2 * (Nat.log 2 (Fintype.card G) : ℝ) + 1) + 1440000 * Real.log (Fintype.card G + 1) ^ 2)
        + 512 * 200000000 * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hbb : Nat.log 2 (Fintype.card G) = b := rfl
  have hbb' : Nat.log 2 n = b := rfl
  rw [square_split, gP_zero_zero, zero_add]
  rw [Finset.sum_congr rfl (fun a _ => gP_comm_edge G (a + 1) (by omega))]
  rw [show 2 * b + 2 = (2 * b + 1) + 1 by ring, Finset.sum_range_succ', gP_zero_one G (by omega), add_zero]
  set E := ∑ k ∈ range (2 * b + 1), gP G 0 (k + 1 + 1)
  set I := ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1), gP G (a + 1) (c + 1)
  have hl2 : 0 ≤ lam ^ 2 := sq_nonneg _
  have hE : |E| ≤ (2 * (b : ℝ) + 1) + 1440000 * lam ^ 2 := by
    calc |E| ≤ ∑ k ∈ range (2 * b + 1), |gP G 0 (k + 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range (2 * b + 1), (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) * lam ^ 2) :=
          Finset.sum_le_sum (fun k hk => gP_edge G hlarge k (by have := Finset.mem_range.mp hk; omega))
      _ = ((2 * b + 1 : ℕ) : ℝ) + (∑ k ∈ range (2 * b + 1), ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)) * lam ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
      _ ≤ (2 * (b : ℝ) + 1) + 1440000 * lam ^ 2 := by
          have := series_bound (2 * b + 1)
          push_cast; nlinarith
  have hI : |I| ≤ 512 * 200000000 * lam ^ 2 := by
    calc |I| ≤ ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1), |gP G (a + 1) (c + 1)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun a _ => ?_))
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range (2 * b + 1 + 1), ∑ c ∈ range (2 * b + 1 + 1),
            288 * 200000000 * lam ^ 2 * (((1 : ℝ) / 4) ^ a * ((1 : ℝ) / 4) ^ c) := by
          refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun c hc => ?_))
          have ha' := Finset.mem_range.mp ha
          have hc' := Finset.mem_range.mp hc
          refine le_trans (gP_interior G hlarge a c (by omega)) (le_of_eq ?_)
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
  rw [show E + E + I = E + E + I by rfl] 
  linarith

#print axioms sum_gP_bound

theorem trunc_bound (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) :
    2 * ((Fintype.card G : ℝ) - 1) * Cr G (Fintype.card G) (2 * Nat.log 2 (Fintype.card G) + 2 + 1)
      + EF G (Fintype.card G) (2 * Nat.log 2 (Fintype.card G) + 2 + 1) (2 * Nat.log 2 (Fintype.card G) + 2 + 1)
      ≤ 6 + 200000000 + (2880000 + 288 * 200000000) * Real.log (Fintype.card G + 1) ^ 2 := by
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  have hbb : Nat.log 2 (Fintype.card G) = b := rfl
  set lam := Real.log ((n : ℝ) + 1) with hlam
  set R := 2 * b + 2 with hR
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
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
  -- n² ≤ 2^R
  have hnn : n * n ≤ 2 ^ R := by
    have : n * n < 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_lt_mul'' hnb hnb
    have e : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ R := by rw [← pow_add, hR]; ring_nf
    omega
  have hfR1 : (n : ℝ) * n ≤ ((R + 1).factorial : ℝ) := by
    have h := two_pow_le_factorial_succ R
    exact_mod_cast (show n * n ≤ (R + 1).factorial by omega)
  have hfRpos : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- the C_{R+1} term
  have hCr : Cr G n (R + 1) ≤ 2 / n + 1440000 * lam ^ 2 / n := by
    have h := Cr_second_large G hlarge (2 * b + 1) (by omega)
    rw [show 2 * b + 1 + 2 = R + 1 by omega, show 2 * b + 1 + 1 = R by omega] at h
    have hterm : ((((2 * b + 1 : ℕ) : ℝ) + 3) ^ 3 * (6 * ((2 * b + 1 : ℕ) : ℝ) + 16) ^ 2 / ((2 * b + 1).factorial : ℝ))
        ≤ 1440000 := by
      have hS := series_bound (2 * b + 2)
      refine le_trans (Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))) hS
    have hτ : 0 ≤ T / (((n : ℝ) - 1) * ((2 * b + 1).factorial : ℝ)) := by positivity
    have ho : (n.choose (R + 1) : ℝ) / (n : ℝ) ^ R ≤ 1 / n := by
      refine le_trans (choose_div_pow_le n R (by omega)) ?_
      rw [div_le_div_iff₀ hfRpos hN]; nlinarith
    have hup := (abs_le.mp h).2
    have hB : (1 + (((2 * b + 1 : ℕ) : ℝ) + 3) ^ 3 * (6 * ((2 * b + 1 : ℕ) : ℝ) + 16) ^ 2 / ((2 * b + 1).factorial : ℝ)
        * lam ^ 2) / n ≤ (1 + 1440000 * lam ^ 2) / n := by
      apply div_le_div_of_nonneg_right _ hN.le
      have := mul_le_mul_of_nonneg_right hterm (sq_nonneg lam)
      linarith
    have e : (1 + 1440000 * lam ^ 2) / (n : ℝ) + 1 / n = 2 / n + 1440000 * lam ^ 2 / n := by ring
    linarith
  have hT1 : 2 * ((n : ℝ) - 1) * Cr G n (R + 1) ≤ 4 + 2880000 * lam ^ 2 := by
    have hCr0 : 0 ≤ Cr G n (R + 1) := by unfold Cr; positivity
    calc 2 * ((n : ℝ) - 1) * Cr G n (R + 1) ≤ 2 * (n : ℝ) * (2 / n + 1440000 * lam ^ 2 / n) := by
          apply mul_le_mul (by linarith) hCr hCr0 (by positivity)
      _ = 4 + 2880000 * lam ^ 2 := by field_simp; ring
  -- the F_{R+1,R+1} term
  have hEF : EF G n (R + 1) (R + 1) = gP G (R + 1) (R + 1) + occP n (R + 1) (R + 1) - T * dP (R + 1) (R + 1) := by
    unfold gP
    rw [show R + 1 + (R + 1) = 2 * (R + 1) by ring, pow_mul]
    norm_num
    rw [← hndef, hT]; ring
  have hg := gP_interior G hlarge R R (by omega)
  have hq : ((1 : ℝ) / 4) ^ (R + R) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hgb : |gP G (R + 1) (R + 1)| ≤ 288 * 200000000 * lam ^ 2 := by
    refine le_trans hg ?_
    have : 0 ≤ 288 * 200000000 * lam ^ 2 := by positivity
    nlinarith
  have hob : |occP n (R + 1) (R + 1)| ≤ 200000000 := by
    unfold occP
    have h := occ_term_bound n (R + 1 + (R + 1)) (R + 1) (by omega)
    have hn4 : (n : ℝ) * ((n : ℝ) - 1) ≤ (4 : ℝ) ^ (b + 1) := by
      have : (n : ℝ) * n ≤ (2 : ℝ) ^ R := by exact_mod_cast hnn
      have e : (2 : ℝ) ^ R = 4 ^ (b + 1) := by
        rw [hR, show 2 * b + 2 = 2 * (b + 1) by ring, pow_mul]; norm_num
      nlinarith
    have hq4 : ((1 : ℝ) / 4) ^ (R + 1 + (R + 1)) ≤ ((1 : ℝ) / 4) ^ (b + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hprod : (4 : ℝ) ^ (b + 1) * ((1 : ℝ) / 4) ^ (b + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [show (n : ℝ) * ((n : ℝ) - 1) * (n.choose (R + 1 + (R + 1)) : ℝ) * ((R + 1 + (R + 1)).choose (R + 1) : ℝ)
        * (-1 / (n : ℝ)) ^ (R + 1 + (R + 1))
        = ((n : ℝ) * ((n : ℝ) - 1)) * ((n.choose (R + 1 + (R + 1)) : ℝ) * ((R + 1 + (R + 1)).choose (R + 1) : ℝ)
        * (-1 / (n : ℝ)) ^ (R + 1 + (R + 1))) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc (n : ℝ) * ((n : ℝ) - 1) * |(n.choose (R + 1 + (R + 1)) : ℝ) * ((R + 1 + (R + 1)).choose (R + 1) : ℝ)
          * (-1 / (n : ℝ)) ^ (R + 1 + (R + 1))|
        ≤ (4 : ℝ) ^ (b + 1) * (200000000 * ((1 : ℝ) / 4) ^ (b + 1)) :=
          mul_le_mul hn4 (le_trans h (mul_le_mul_of_nonneg_left hq4 (by norm_num))) (abs_nonneg _) (by positivity)
      _ = 200000000 * ((4 : ℝ) ^ (b + 1) * ((1 : ℝ) / 4) ^ (b + 1)) := by ring
      _ = 200000000 := by rw [hprod, mul_one]
  have hdb : T * |dP (R + 1) (R + 1)| ≤ 1 := by
    have h := abs_dP_le (R + 1) (R + 1)
    calc T * |dP (R + 1) (R + 1)| ≤ n * (2 / ((R + 1).factorial : ℝ)) :=
          mul_le_mul hTn (by rw [show (2 : ℝ) / ((R + 1).factorial : ℝ) = 1 / ((R + 1).factorial : ℝ)
            + 1 / ((R + 1).factorial : ℝ) by ring]; exact h) (abs_nonneg _) hN.le
      _ ≤ n * (2 / ((n : ℝ) * n)) := by
          apply mul_le_mul_of_nonneg_left _ hN.le
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hfR1
      _ = 2 / n := by field_simp
      _ ≤ 1 := by
          rw [div_le_one hN]
          exact_mod_cast (show 2 ≤ n by omega)
  have hEFb : EF G n (R + 1) (R + 1) ≤ 288 * 200000000 * lam ^ 2 + 200000000 + 1 := by
    rw [hEF]
    have h1 := (abs_le.mp hgb).2
    have h2 := (abs_le.mp hob).2
    have h3 : -(T * dP (R + 1) (R + 1)) ≤ 1 := by
      have := neg_abs_le (dP (R + 1) (R + 1))
      have : -(T * dP (R + 1) (R + 1)) ≤ T * |dP (R + 1) (R + 1)| := by nlinarith
      linarith
    linarith
  linarith

#print axioms trunc_bound

/-- **Theorem 3, Steps 1–4.** `E Z(Z-1) = n(n-1)(1-2/n)^n - 2e^{-2}(t-1) + O(log² n)`. -/
theorem EZZ_expansion (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) :
    |EZZ G (Fintype.card G)
        - (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) * (1 - 2 / (Fintype.card G : ℝ)) ^ Fintype.card G
        + 2 * Real.exp (-2) * ((tcount G : ℝ) - 1)|
      ≤ 10 ^ 12 * Real.log (Fintype.card G + 1) ^ 2 := by
  have hTB := trunc_bound G hlarge
  have hGB := sum_gP_bound G hlarge
  obtain ⟨hb40, hbn, hnb, hl1, hlb, hb2⟩ := big_facts _ hlarge
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  have hbb : Nat.log 2 (Fintype.card G) = b := rfl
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
  have hB := averaged_pair_bonferroni G n hne R
  set S := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), (-1 : ℝ) ^ (a + c) * EF G n a c with hS
  set SO := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), occP n a c with hSO
  set SD := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), dP a c with hSD
  set SG := ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), gP G a c with hSG
  have hdec : SG = S - SO + T * SD := by
    simp only [hSG, hS, hSO, hSD, gP, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, hT, hndef]
  have hRn : R ≤ n := by
    have := H2_big b hb40
    have h1 : 2 * b + 2 ≤ 3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2))) :=
      calc 2 * b + 2 ≤ 3 * (4 * b + 6) := by omega
        _ ≤ 3 * ((4 * b + 6) * ((4 * b + 6) * ((24 * b + 39) * (b + 1) + 2))) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  -- occupancy
  have hocc : |SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n| ≤ 4 * 200000000 := by
    have h := occ_square n R hRn (by omega)
    have hSO' : SO = (n : ℝ) * ((n : ℝ) - 1) * ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1),
        (n.choose (a + c) : ℝ) * ((a + c).choose a : ℝ) * (-1 / (n : ℝ)) ^ (a + c) := by
      rw [hSO, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by unfold occP; ring)
    rw [hSO', ← mul_sub, abs_mul, abs_of_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith)]
    have hnn : (n : ℝ) * ((n : ℝ) - 1) ≤ (2 : ℝ) ^ R := by
      have : n * n ≤ 2 ^ R := by
        have : n * n < 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_lt_mul'' hnb hnb
        have e : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ R := by rw [← pow_add, hR]; ring_nf
        omega
      have : (n : ℝ) * n ≤ (2 : ℝ) ^ R := by exact_mod_cast this
      nlinarith
    have hp : (2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (R + 1) = 1 / 2 := by
      rw [pow_succ ((1 : ℝ) / 2) R, ← mul_assoc, ← mul_pow]; norm_num
    calc (n : ℝ) * ((n : ℝ) - 1) * |_| ≤ (2 : ℝ) ^ R * (8 * 200000000 * ((1 : ℝ) / 2) ^ (R + 1)) :=
          mul_le_mul hnn h (abs_nonneg _) (by positivity)
      _ = 8 * 200000000 * ((2 : ℝ) ^ R * ((1 : ℝ) / 2) ^ (R + 1)) := by ring
      _ = 4 * 200000000 := by rw [hp]; norm_num
  -- size-2 sum
  have hdp : |T * (SD - 2 * Real.exp (-2))| ≤ 4 := by
    have h := dP_square_approx b (by omega)
    have hf2b : (n : ℝ) ≤ ((2 * b).factorial : ℝ) := by
      have h := two_pow_le_factorial_succ (2 * b - 1)
      rw [show 2 * b - 1 + 1 = 2 * b by omega] at h
      have : 2 ^ (b + 1) ≤ 2 ^ (2 * b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (show n ≤ (2 * b).factorial by omega)
    have hf : (0 : ℝ) < ((2 * b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [show 2 * b + 3 = R + 1 by omega] at h
    rw [abs_mul, abs_of_nonneg hT0]
    calc T * |SD - 2 * Real.exp (-2)| ≤ n * (4 / ((2 * b).factorial : ℝ)) :=
          mul_le_mul hTn h (abs_nonneg _) hN.le
      _ ≤ ((2 * b).factorial : ℝ) * (4 / ((2 * b).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hf2b (by positivity)
      _ = 4 := by field_simp
  -- truncation
  have hEF0 : 0 ≤ EF G n (R + 1) (R + 1) := by unfold EF; positivity
  have hBR : |EZZ G n - S| ≤ 6 + 200000000 + (2880000 + 288 * 200000000) * lam ^ 2 := by
    refine le_trans hB ?_
    exact hTB
  have hSGb : |SG| ≤ 2 * ((2 * (b : ℝ) + 1) + 1440000 * lam ^ 2) + 512 * 200000000 * lam ^ 2 := by
    rw [hSG]; exact hGB
  -- combine
  have key : EZZ G n - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n + 2 * Real.exp (-2) * T
      = (EZZ G n - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n)
        - T * (SD - 2 * Real.exp (-2)) + SG := by
    rw [hdec]; ring
  rw [key]
  have h1 := abs_add_le ((EZZ G n - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n)
        - T * (SD - 2 * Real.exp (-2))) SG
  have h2 := abs_sub ((EZZ G n - S) + (SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n))
        (T * (SD - 2 * Real.exp (-2)))
  have h3 := abs_add_le (EZZ G n - S) (SO - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n)
  have hb' : (b : ℝ) ≤ 2 * lam ^ 2 := by nlinarith
  nlinarith

#print axioms EZZ_expansion

/-! ## Theorem 3: the variance -/

theorem eps_small (b : ℕ) (hb : 40 ≤ b) : 2880010 * (b + 1) ^ 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have : (b + 1 + 1) ^ 2 ≤ 2 * (b + 1) ^ 2 := by nlinarith
    calc 2880010 * (b + 1 + 1) ^ 2 ≤ 2880010 * (2 * (b + 1) ^ 2) := Nat.mul_le_mul_left _ this
      _ = 2 * (2880010 * (b + 1) ^ 2) := by ring
      _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (b + 1) := by ring

theorem exp_upper (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn
  calc (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-(1 / (n : ℝ))) ^ n := by
        apply pow_le_pow_left₀ h0
        have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
    _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- The occupancy variance: `n(1-1/n)^n + n(n-1)(1-2/n)^n - n²(1-1/n)^{2n}`. -/
noncomputable def Vocc (n : ℕ) : ℝ :=
  (n : ℝ) * (1 - 1 / (n : ℝ)) ^ n + (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n
    - (n : ℝ) ^ 2 * (1 - 1 / (n : ℝ)) ^ (2 * n)

/-- **Theorem 3** in the large regime: `Var N = V_occ + O(log² n)`. -/
theorem variance_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) :
    |VarN G (Fintype.card G) - Vocc (Fintype.card G)| ≤ 2 * 10 ^ 12 * Real.log (Fintype.card G + 1) ^ 2 := by
  have hZ := EZZ_expansion G hlarge
  have hE := second_order_large G hlarge
  rw [var_identity G]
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
  set q1 := (1 - 1 / (n : ℝ)) ^ n with hq1
  set z0 := (n : ℝ) * q1 with hz0
  set ε := EN G n - (n : ℝ) * (1 - q1) - τ * Real.exp (-1) with hε
  have hεb : |ε| ≤ 2880010 * lam ^ 2 / n := by
    exact hE
  have hε1 : |ε| ≤ 1 := by
    refine le_trans hεb ?_
    rw [div_le_one hN]
    have h1 : (2880010 * ((b : ℝ) + 1) ^ 2) ≤ (n : ℝ) := by
      have := eps_small b hb40
      have : 2880010 * (b + 1) ^ 2 ≤ n := le_trans this hbn
      exact_mod_cast this
    have h2 : lam ^ 2 ≤ ((b : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hlb 2
    nlinarith
  have hexp : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- bounds on z0
  have hzl : ((n : ℝ) - 1) * Real.exp (-1) ≤ z0 := by
    have := exp_lower n (by omega)
    rw [hz0, hq1]
    have e : ((n : ℝ) - 1) * Real.exp (-1) = (n : ℝ) * (Real.exp (-1) * (1 - 1 / (n : ℝ))) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this hN.le
  have hzu : z0 ≤ (n : ℝ) * Real.exp (-1) := by
    rw [hz0]; exact mul_le_mul_of_nonneg_left (exp_upper n (by omega)) hN.le
  -- Z - z0
  set δ := ((n : ℝ) - EN G n) - z0 with hδ
  have hδe : δ = -(τ * Real.exp (-1)) - ε := by rw [hδ, hε, hz0]; ring
  have hδb : |δ| ≤ 2 := by
    rw [hδe]
    have h1 : |τ * Real.exp (-1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have := abs_sub (-(τ * Real.exp (-1))) ε
    rw [abs_neg] at this
    linarith
  -- assemble
  set η := EZZ G n - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) ^ n + 2 * Real.exp (-2) * T with hη
  have key : EZZ G n + ((n : ℝ) - EN G n) - ((n : ℝ) - EN G n) ^ 2 - Vocc n
      = η + 2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1)) + 2 * z0 * ε + δ - δ ^ 2 := by
    have hZ' : (n : ℝ) - EN G n = z0 + δ := by rw [hδ]; ring
    rw [hZ', hη, hδe, hTτ, ← exp_neg_two]
    unfold Vocc
    rw [← hq1, show (1 - 1 / (n : ℝ)) ^ (2 * n) = q1 ^ 2 by rw [hq1, ← pow_mul, mul_comm]]
    rw [hz0]; ring
  rw [key]
  have hA : |2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1))| ≤ 1 := by
    have h0 : 0 ≤ z0 - ((n : ℝ) - 1) * Real.exp (-1) := by linarith
    have h1 : z0 - ((n : ℝ) - 1) * Real.exp (-1) ≤ 1 / 2 := by linarith
    have h2 : 0 ≤ 2 * Real.exp (-1) * τ := by positivity
    have h3 : 2 * Real.exp (-1) * τ ≤ 1 := by
      have := mul_le_mul hexp1 hτ1 hτ0 (by norm_num)
      linarith
    rw [abs_of_nonneg (mul_nonneg h2 h0)]
    calc 2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1)) ≤ 1 * (1 / 2) :=
          mul_le_mul h3 h1 h0 (by norm_num)
      _ ≤ 1 := by norm_num
  have hB : |2 * z0 * ε| ≤ 2 * 2880010 * lam ^ 2 := by
    have hz00 : 0 ≤ z0 := le_trans (mul_nonneg hn1.le hexp.le) hzl
    have hzn : z0 ≤ n := by
      have := mul_le_mul_of_nonneg_left hexp1 hN.le
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * z0)]
    calc 2 * z0 * |ε| ≤ 2 * (n : ℝ) * (2880010 * lam ^ 2 / n) :=
          mul_le_mul (by linarith) hεb (abs_nonneg _) (by positivity)
      _ = 2 * 2880010 * lam ^ 2 := by field_simp
  have hC : |δ ^ 2| ≤ 4 := by
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg δ) hδb 2
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hη' : |η| ≤ 10 ^ 12 * lam ^ 2 := hZ
  have t1 := abs_add_le η (2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1)))
  have t2 := abs_add_le (η + 2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1))) (2 * z0 * ε)
  have t3 := abs_add_le (η + 2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1)) + 2 * z0 * ε) δ
  have t4 := abs_sub (η + 2 * Real.exp (-1) * τ * (z0 - ((n : ℝ) - 1) * Real.exp (-1)) + 2 * z0 * ε + δ) (δ ^ 2)
  linarith

#print axioms variance_large

/-! ### The occupancy variance is `(e^{-1} - 2e^{-2}) n + O(1)` -/

theorem q2_upper (n : ℕ) (hn : 2 ≤ n) : (1 - 2 / (n : ℝ)) ^ n ≤ Real.exp (-2) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 : (0 : ℝ) ≤ 1 - 2 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn
  calc (1 - 2 / (n : ℝ)) ^ n ≤ Real.exp (-(2 / (n : ℝ))) ^ n := by
        apply pow_le_pow_left₀ h0
        have := Real.add_one_le_exp (-(2 / (n : ℝ))); linarith
    _ = Real.exp (-2) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem q2_lower (n : ℕ) (hn : 2 ≤ n) : Real.exp (-2) * (1 - 4 / (n : ℝ)) ≤ (1 - 2 / (n : ℝ)) ^ n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := 2 / (n : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; exact_mod_cast hn
  have h1 : Real.exp (-x) * (1 - x ^ 2) ≤ 1 - x := by
    have he : 1 + x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h2 : (1 - x ^ 2) ≤ Real.exp x * (1 - x) := by nlinarith
    calc Real.exp (-x) * (1 - x ^ 2) ≤ Real.exp (-x) * (Real.exp x * (1 - x)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 - x := by rw [← mul_assoc, this, one_mul]
  have hb : 1 - (n : ℝ) * x ^ 2 ≤ (1 - x ^ 2) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x ^ 2 by nlinarith) n
    rw [show (1 : ℝ) + -x ^ 2 = 1 - x ^ 2 by ring] at this
    linarith
  have hnx : (n : ℝ) * x ^ 2 = 4 / n := by rw [hx]; field_simp; ring
  have hnx' : (n : ℝ) * x = 2 := by rw [hx]; field_simp
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  calc Real.exp (-2) * (1 - 4 / (n : ℝ)) = Real.exp (-x) ^ n * (1 - (n : ℝ) * x ^ 2) := by
        rw [← Real.exp_nat_mul, hnx, show (n : ℝ) * -x = -2 by rw [mul_neg, hnx']]
    _ ≤ Real.exp (-x) ^ n * (1 - x ^ 2) ^ n := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (Real.exp (-x) * (1 - x ^ 2)) ^ n := by rw [mul_pow]
    _ ≤ (1 - x) ^ n := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hx2) h1 n

theorem vocc_asymp (n : ℕ) (hn : 4 ≤ n) :
    |Vocc n - (Real.exp (-1) - 2 * Real.exp (-2)) * n| ≤ 20 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set q1 := (1 - 1 / (n : ℝ)) ^ n with hq1
  set q2 := (1 - 2 / (n : ℝ)) ^ n with hq2
  have hq2u := q2_upper n (by omega)
  have hq2l := q2_lower n (by omega)
  have hq1u := exp_upper n (by omega)
  have hq1l := exp_lower n (by omega)
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he2 : 0 < Real.exp (-2) := Real.exp_pos _
  have he2' : Real.exp (-2) ≤ 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]; exact Real.exp_le_exp.mpr (by norm_num)
  have hq20 : 0 ≤ q2 := by
    rw [hq2]; apply pow_nonneg; rw [sub_nonneg, div_le_one hN]; linarith
  -- q1² = q2 (1+y)^n with y = 1/(n(n-2))
  set y := 1 / ((n : ℝ) * ((n : ℝ) - 2)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hsq : (1 - 1 / (n : ℝ)) ^ 2 = (1 - 2 / (n : ℝ)) * (1 + y) := by
    rw [hy]; field_simp; ring
  have hq1sq : (1 - 1 / (n : ℝ)) ^ (2 * n) = q2 * (1 + y) ^ n := by
    rw [mul_comm 2 n, pow_mul', hsq, mul_pow]
  -- bounds on (1+y)^n
  set u := (n : ℝ) * y with hu
  have hu' : u = 1 / ((n : ℝ) - 2) := by rw [hu, hy]; field_simp
  have hu0 : 0 ≤ u := by rw [hu']; positivity
  have hu1 : u ≤ 1 := by rw [hu', div_le_one hn2]; linarith
  have hlow : 1 + u ≤ (1 + y) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ y by linarith) n
    rw [hu]; linarith
  have hupp : (1 + y) ^ n ≤ 1 + u + u ^ 2 := by
    have h1 : (1 + y) ^ n ≤ Real.exp y ^ n := by
      apply pow_le_pow_left₀ (by linarith)
      have := Real.add_one_le_exp y; linarith
    have h2 : Real.exp y ^ n = Real.exp u := by rw [← Real.exp_nat_mul]
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
    have h4 := (abs_le.mp h3).2
    linarith
  -- n² u = n + 2 + 4/(n-2),  n² u² ≤ 4
  have hn2u : (n : ℝ) ^ 2 * u = n + 2 + 4 * u := by rw [hu']; field_simp; ring
  have hn2u2 : (n : ℝ) ^ 2 * u ^ 2 ≤ 4 := by
    rw [hu', div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  -- write Vocc
  have hV : Vocc n = (n : ℝ) * q1 - 2 * (n : ℝ) * q2 - q2 * (2 + 4 * u)
      - (n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u) := by
    unfold Vocc
    rw [← hq1, ← hq2, hq1sq]
    have : (n : ℝ) ^ 2 * q2 * u = q2 * ((n : ℝ) + 2 + 4 * u) := by rw [mul_comm _ q2, mul_assoc, hn2u]
    linear_combination (-1 : ℝ) * this
  rw [hV]
  -- the pieces
  have hA : |(n : ℝ) * q1 - Real.exp (-1) * n| ≤ 1 := by
    have h1 : (n : ℝ) * q1 ≤ Real.exp (-1) * n := by nlinarith
    have h2 : Real.exp (-1) * n - 1 ≤ (n : ℝ) * q1 := by
      have := mul_le_mul_of_nonneg_left hq1l hN.le
      have e : (n : ℝ) * (Real.exp (-1) * (1 - 1 / (n : ℝ))) = Real.exp (-1) * n - Real.exp (-1) := by
        field_simp
      nlinarith [(Real.exp_pos (-1)).le]
    rw [abs_le]; constructor <;> linarith
  have hB : |2 * (n : ℝ) * q2 - 2 * Real.exp (-2) * n| ≤ 8 := by
    have h1 : 2 * (n : ℝ) * q2 ≤ 2 * Real.exp (-2) * n := by nlinarith
    have h2 : 2 * Real.exp (-2) * n - 8 ≤ 2 * (n : ℝ) * q2 := by
      have := mul_le_mul_of_nonneg_left hq2l (show (0 : ℝ) ≤ 2 * n by positivity)
      have e : 2 * (n : ℝ) * (Real.exp (-2) * (1 - 4 / (n : ℝ))) = 2 * Real.exp (-2) * n - 8 * Real.exp (-2) := by
        field_simp; ring
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have hC : |q2 * (2 + 4 * u)| ≤ 6 := by
    rw [abs_of_nonneg (by positivity)]
    have : q2 ≤ 1 := le_trans hq2u he2'
    nlinarith
  have hD : |(n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u)| ≤ 4 := by
    have h0 : 0 ≤ (1 + y) ^ n - 1 - u := by linarith
    have h1 : (1 + y) ^ n - 1 - u ≤ u ^ 2 := by linarith
    have hq21 : q2 ≤ 1 := le_trans hq2u he2'
    rw [abs_of_nonneg (by positivity)]
    calc (n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u) ≤ (n : ℝ) ^ 2 * 1 * u ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq21 (by positivity)) h1 h0 (by positivity)
      _ ≤ 4 := by linarith
  have key : (n : ℝ) * q1 - 2 * (n : ℝ) * q2 - q2 * (2 + 4 * u) - (n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u)
      - (Real.exp (-1) - 2 * Real.exp (-2)) * n
      = ((n : ℝ) * q1 - Real.exp (-1) * n) - (2 * (n : ℝ) * q2 - 2 * Real.exp (-2) * n)
        - q2 * (2 + 4 * u) - (n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u) := by ring
  rw [key]
  have t1 := abs_sub ((n : ℝ) * q1 - Real.exp (-1) * n) (2 * (n : ℝ) * q2 - 2 * Real.exp (-2) * n)
  have t2 := abs_sub (((n : ℝ) * q1 - Real.exp (-1) * n) - (2 * (n : ℝ) * q2 - 2 * Real.exp (-2) * n)) (q2 * (2 + 4 * u))
  have t3 := abs_sub (((n : ℝ) * q1 - Real.exp (-1) * n) - (2 * (n : ℝ) * q2 - 2 * Real.exp (-2) * n)
    - q2 * (2 + 4 * u)) ((n : ℝ) ^ 2 * q2 * ((1 + y) ^ n - 1 - u))
  linarith

#print axioms vocc_asymp

theorem VarN_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    |VarN G (Fintype.card G)| ≤ (Fintype.card G : ℝ) ^ 2 := by
  set n := Fintype.card G
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  obtain ⟨hE0, hEn⟩ := EN_bounds G n hne
  have hNd : ∀ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ≤ n := by
    intro σ
    have : Ndist (σ : Fin n → G) ≤ n := by
      unfold Ndist; exact Finset.card_le_univ _
    exact_mod_cast this
  have hS0 : 0 ≤ (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) := by positivity
  have hSn : (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) ≤ (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpos]
    calc ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2 ≤ ∑ _σ : Fin n ≃ G, (n : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun σ _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hNd σ) 2)
      _ = (n : ℝ) ^ 2 * Fintype.card (Fin n ≃ G) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hE2 : EN G n ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hE0 hEn 2
  have hE20 : 0 ≤ EN G n ^ 2 := sq_nonneg _
  unfold VarN
  rw [abs_le]; constructor <;> linarith

theorem Vocc_bound (n : ℕ) (hn : 2 ≤ n) : |Vocc n| ≤ 3 * (n : ℝ) ^ 2 := by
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
  have a1 : 0 ≤ (1 - 1 / (n : ℝ)) ^ n := pow_nonneg h1.1 _
  have a2 : (1 - 1 / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ h1.1 h1.2
  have b1 : 0 ≤ (1 - 2 / (n : ℝ)) ^ n := pow_nonneg h2.1 _
  have b2 : (1 - 2 / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ h2.1 h2.2
  have c1 : 0 ≤ (1 - 1 / (n : ℝ)) ^ (2 * n) := pow_nonneg h1.1 _
  have c2 : (1 - 1 / (n : ℝ)) ^ (2 * n) ≤ 1 := pow_le_one₀ h1.1 h1.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  unfold Vocc
  rw [abs_le]; constructor <;> nlinarith

/-- **Theorem 3 of the paper.** Uniformly over finite abelian groups of order `n ≥ 2`,
    `Var N = n(1-1/n)^n + n(n-1)(1-2/n)^n - n²(1-1/n)^{2n} + O(log² n)
           = (e^{-1} - 2e^{-2}) n + O(log² n)`. -/
theorem variance_thm :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], 2 ≤ Fintype.card G →
      |VarN G (Fintype.card G) - Vocc (Fintype.card G)| ≤ C * Real.log (Fintype.card G + 1) ^ 2 ∧
      |VarN G (Fintype.card G) - (Real.exp (-1) - 2 * Real.exp (-2)) * Fintype.card G|
        ≤ C * Real.log (Fintype.card G + 1) ^ 2 := by
  refine ⟨2 ^ 82, ?_⟩
  intro G _ _ _ hn2
  set n := Fintype.card G with hndef
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam1 : 1 ≤ Real.log ((n : ℝ) + 1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hl2 : 1 ≤ Real.log ((n : ℝ) + 1) ^ 2 := by nlinarith
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]; exact Real.exp_le_exp.mpr (by norm_num)
  have he2 : 0 < Real.exp (-2) := Real.exp_pos _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ 80 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hK : (2 : ℝ) ^ 82 = 4 * B := by rw [hB]; norm_num
  have hKbig : (2 : ℝ) * 10 ^ 12 + 20 ≤ 4 * B := by rw [hB]; norm_num
  rw [hK]
  set lam2 := Real.log ((n : ℝ) + 1) ^ 2 with hlam2
  have hc : |Real.exp (-1) - 2 * Real.exp (-2)| ≤ 2 := by
    have h1 : Real.exp (-2) ≤ 1 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]; exact Real.exp_le_exp.mpr (by norm_num)
    rw [abs_le]; constructor <;> linarith [Real.exp_pos (-1)]
  rcases Nat.lt_or_ge n (2 ^ 40) with hsmall | hlarge
  · have hV := VarN_bounds G
    have hO := Vocc_bound n hn2
    have hn40 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsmall.le
    have hsq : (n : ℝ) ^ 2 ≤ B := by
      rw [hB]
      calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 40) ^ 2 := pow_le_pow_left₀ hN.le hn40 2
        _ = 2 ^ 80 := by norm_num
    have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn2' : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * n := mul_le_mul_of_nonneg_left hN1 hN.le
        _ = (n : ℝ) ^ 2 := by ring
    have hcn : |(Real.exp (-1) - 2 * Real.exp (-2)) * n| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_pos hN]
      have := mul_le_mul_of_nonneg_right hc hN.le
      linarith
    have hBl : 4 * B ≤ 4 * B * lam2 := le_mul_of_one_le_right (by linarith) hl2
    constructor
    · have := abs_sub (VarN G n) (Vocc n)
      linarith
    · have := abs_sub (VarN G n) ((Real.exp (-1) - 2 * Real.exp (-2)) * n)
      linarith
  · have h1 := variance_large G hlarge
    have h2 := vocc_asymp n (by omega)
    have h20 : (20 : ℝ) ≤ 20 * lam2 := by linarith
    have hm : (2 * 10 ^ 12 + 20) * lam2 ≤ 4 * B * lam2 := mul_le_mul_of_nonneg_right hKbig (by linarith)
    constructor
    · linarith
    · have := abs_add_le (VarN G n - Vocc n) (Vocc n - (Real.exp (-1) - 2 * Real.exp (-2)) * n)
      rw [show VarN G n - Vocc n + (Vocc n - (Real.exp (-1) - 2 * Real.exp (-2)) * n)
        = VarN G n - (Real.exp (-1) - 2 * Real.exp (-2)) * n by ring] at this
      linarith

#print axioms variance_thm

end LevConjecture
