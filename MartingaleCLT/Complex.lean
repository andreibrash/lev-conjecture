import Mathlib

/-!
# Elementary complex bounds for the martingale CLT

* `norm_one_add_mul_I_le`: `‖1 + y i‖ ≤ exp(y²/2)`.
* `norm_local`: `‖e^{ix} - (1 + ix) e^{-x²/2}‖ ≤ 2|x|³` for all real `x`.
* `norm_prod_sub_prod_le`: telescoping bound for products of numbers of modulus at most 1.
* `abs_exp_neg_sub_exp_neg_le`: `|e^{-a} - e^{-b}| ≤ |a - b|` for `a, b ≥ 0`.
-/

open Complex Finset

namespace MartingaleCLT

theorem norm_one_add_mul_I_sq (y : ℝ) : ‖(1 : ℂ) + y * I‖ ^ 2 = 1 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem norm_one_add_mul_I_le (y : ℝ) : ‖(1 : ℂ) + y * I‖ ≤ Real.exp (y ^ 2 / 2) := by
  have h1 : ‖(1 : ℂ) + y * I‖ ^ 2 ≤ Real.exp (y ^ 2 / 2) ^ 2 := by
    rw [norm_one_add_mul_I_sq, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (y ^ 2)
    push_cast
    calc 1 + y ^ 2 ≤ Real.exp (y ^ 2) := by linarith
      _ = Real.exp (2 * (y ^ 2 / 2)) := by ring_nf
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).mp h1

/-- `‖(1 + yi) e^{-y²/2}‖ ≤ 1`. -/
theorem norm_one_add_mul_I_mul_exp_le (y : ℝ) :
    ‖((1 : ℂ) + y * I) * ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖(1 : ℂ) + y * I‖ * Real.exp (-(y ^ 2 / 2))
      ≤ Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (norm_one_add_mul_I_le y) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem norm_exp_mul_I (x : ℝ) : ‖Complex.exp (x * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- `|e^{-y} - (1 - y)| ≤ y²` for `0 ≤ y ≤ 1`. -/
theorem abs_exp_neg_sub_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |Real.exp (-y) - (1 - y)| ≤ y ^ 2 := by
  have hb := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  have : |Real.exp (-y) - (1 - y)| ≤ |y| ^ 2 * (3 / 4) := by
    have e : Real.exp (-y) - (1 - y) = Real.exp (-y) - (1 + -y) := by ring
    rw [e]
    calc _ ≤ |-y| ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) := by simpa using hb
      _ = |y| ^ 2 * (3 / 4) := by simp [Nat.factorial]; norm_num
  rw [abs_of_nonneg h0] at this
  nlinarith [sq_nonneg y]

/-- **Local comparison.** `‖e^{ix} - (1 + ix) e^{-x²/2}‖ ≤ 2|x|³` for every real `x`. -/
theorem norm_local (x : ℝ) :
    ‖Complex.exp (x * I) - ((1 : ℂ) + x * I) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · -- Taylor expansions
    have hz : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
    have hb := Complex.exp_bound hz (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add, Nat.succ_eq_add_one] at hb
    have hnz : ‖(x : ℂ) * I‖ = |x| := by simp
    rw [hnz] at hb
    have hy0 : 0 ≤ x ^ 2 / 2 := by positivity
    have hy1 : x ^ 2 / 2 ≤ 1 := by
      have : x ^ 2 ≤ 1 := by
        have := sq_abs x
        nlinarith [abs_nonneg x]
      linarith
    have hr := abs_exp_neg_sub_le (x ^ 2 / 2) hy0 hy1
    set e := Real.exp (-(x ^ 2 / 2)) with he
    set r : ℝ := e - (1 - x ^ 2 / 2) with hr_def
    -- the decomposition
    have hdec : Complex.exp (x * I) - ((1 : ℂ) + x * I) * (e : ℂ)
        = (Complex.exp (x * I) - (1 + x * I + (x * I) ^ 2 / 2))
          - (((1 : ℂ) + x * I) * (r : ℂ) - (x : ℂ) ^ 3 * I / 2) := by
      rw [hr_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hdec]
    have h1 : ‖Complex.exp (x * I) - (1 + x * I + (x * I) ^ 2 / 2)‖ ≤ |x| ^ 3 := by
      have e2 : (1 : ℂ) + x * I + (x * I) ^ 2 / 2 = 1 + x * I + (x * I) ^ 2 / 2 := rfl
      calc _ ≤ |x| ^ 3 * ((3 + 1 : ℕ) / ((3 * 2 : ℕ) * 3 : ℝ)) := by
              convert hb using 2 <;> push_cast <;> ring
        _ ≤ |x| ^ 3 := by
              have : (0 : ℝ) ≤ |x| ^ 3 := by positivity
              norm_num; nlinarith
    have h2 : ‖((1 : ℂ) + x * I) * (r : ℂ) - (x : ℂ) ^ 3 * I / 2‖ ≤ |x| ^ 3 := by
      have hn1 : ‖(1 : ℂ) + x * I‖ ≤ 2 := by
        have h := norm_one_add_mul_I_sq x
        have : ‖(1 : ℂ) + x * I‖ ^ 2 ≤ 4 := by
          rw [h]; nlinarith [sq_abs x, abs_nonneg x]
        nlinarith [norm_nonneg ((1 : ℂ) + x * I)]
      have hr' : |r| ≤ (x ^ 2 / 2) ^ 2 := hr
      have hx4 : (x ^ 2 / 2) ^ 2 ≤ |x| ^ 3 / 4 := by
        have h4 : x ^ 4 = |x| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        have : |x| ^ 4 ≤ |x| ^ 3 := by
          have := abs_nonneg x
          calc |x| ^ 4 = |x| ^ 3 * |x| := by ring
            _ ≤ |x| ^ 3 * 1 := by gcongr
            _ = |x| ^ 3 := by ring
        nlinarith
      calc ‖((1 : ℂ) + x * I) * (r : ℂ) - (x : ℂ) ^ 3 * I / 2‖
          ≤ ‖((1 : ℂ) + x * I) * (r : ℂ)‖ + ‖(x : ℂ) ^ 3 * I / 2‖ := norm_sub_le _ _
        _ = ‖(1 : ℂ) + x * I‖ * |r| + |x| ^ 3 / 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              simp [norm_div, norm_pow]
        _ ≤ 2 * (|x| ^ 3 / 4) + |x| ^ 3 / 2 := by
              gcongr
              exact hr'.trans hx4
        _ = |x| ^ 3 := by ring
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ |x| ^ 3 + |x| ^ 3 := add_le_add h1 h2
      _ = 2 * |x| ^ 3 := by ring
  · -- large |x|: both terms have modulus at most 1
    have h1 := norm_exp_mul_I x
    have h2 := norm_one_add_mul_I_mul_exp_le x
    have hx3 : 1 ≤ |x| ^ 3 := one_le_pow₀ hx.le
    calc _ ≤ ‖Complex.exp (x * I)‖ + ‖((1 : ℂ) + x * I) * ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [h1]; linarith
      _ ≤ 2 * |x| ^ 3 := by linarith

/-- Telescoping: products of numbers of modulus at most `1`. -/
theorem norm_prod_sub_prod_le (K : ℕ) (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ range K, a k - ∏ k ∈ range K, b k‖ ≤ ∑ k ∈ range K, ‖a k - b k‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have e : (∏ k ∈ range K, a k) * a K - (∏ k ∈ range K, b k) * b K
        = (∏ k ∈ range K, a k - ∏ k ∈ range K, b k) * a K + (∏ k ∈ range K, b k) * (a K - b K) := by
      ring
    rw [e]
    have hpb : ‖∏ k ∈ range K, b k‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hb k)
    calc _ ≤ ‖(∏ k ∈ range K, a k - ∏ k ∈ range K, b k) * a K‖
            + ‖(∏ k ∈ range K, b k) * (a K - b K)‖ := norm_add_le _ _
      _ = ‖∏ k ∈ range K, a k - ∏ k ∈ range K, b k‖ * ‖a K‖
            + ‖∏ k ∈ range K, b k‖ * ‖a K - b K‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖∏ k ∈ range K, a k - ∏ k ∈ range K, b k‖ * 1 + 1 * ‖a K - b K‖ := by
            gcongr
            · exact ha K
      _ ≤ _ := by rw [mul_one, one_mul]; gcongr

/-- `|e^{-a} - e^{-b}| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  -- e^{-a} - e^{-b} = e^{-a}(1 - e^{-(b-a)}) ≤ 1 - e^{-(b-a)} ≤ b - a
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    have := Real.add_one_le_exp (-(b - a)); linarith
  have h4 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h5 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rw [h4]
  nlinarith [Real.exp_pos (-a)]

end MartingaleCLT
