import LevConjecture.CLT.TwoTime.Theta

/-!
# Two-time estimate, part 26: asymptotics of the error terms

All error terms are bounded by `K (c+1)^k exp(−a c)` where `c = ⌈log(n+1)⌉`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

theorem fact_lower (m k : ℕ) (hk : k ≤ m) : ((m + 1 - k : ℕ) : ℝ) ^ k ≤ m.factorial := by
  have h1 := Nat.pow_sub_le_descFactorial m k
  have h2 := Nat.factorial_mul_descFactorial hk
  have h3 : m.descFactorial k ≤ m.factorial := by
    rw [← h2]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact_mod_cast h1.trans h3

theorem exp_two_ge : (7 : ℝ) ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num) exp_two_ge

theorem pow_le_exp_mul (x : ℝ) (c : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp c) (k : ℕ) :
    x ^ k ≤ Real.exp (c * k) := by
  calc x ^ k ≤ (Real.exp c) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = Real.exp (c * k) := by rw [← Real.exp_natCast_mul]; ring_nf

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

theorem ratio_pow_le (A B : ℝ) (k : ℕ) (hA : 0 ≤ A) (hB : 0 < B) (h : A * Real.exp 2 ≤ B) :
    A ^ k / B ^ k ≤ Real.exp (-2 * k) := by
  rw [← div_pow]
  have h1 : A / B ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hB, Real.exp_neg]
    have he := Real.exp_pos 2
    rw [show (Real.exp 2)⁻¹ * B = B / Real.exp 2 by ring, le_div_iff₀ he]
    exact h
  calc (A / B) ^ k ≤ (Real.exp (-2)) ^ k := pow_le_pow_left₀ (div_nonneg hA hB.le) h1 k
    _ = Real.exp (-2 * k) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `8^(8c+7)/(8c+7)! ≤ 8 e^{−2(4c+3)}` for `c ≥ 127`. -/
theorem trunc_ratio_G (c : ℕ) (hc : 127 ≤ c) :
    (8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial ≤ 8 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ)) := by
  have hf := fact_lower (8 * c + 7) (4 * c + 3) (by omega)
  have he : (8 * c + 7 + 1 - (4 * c + 3) : ℕ) = 4 * c + 5 := by omega
  rw [he] at hf
  have hB : (0 : ℝ) < ((4 * c + 5 : ℕ) : ℝ) := by positivity
  have hfp : (0 : ℝ) < (8 * c + 7).factorial := by exact_mod_cast Nat.factorial_pos _
  have hnum : (8 : ℝ) ^ (8 * c + 7) = 8 * (64 : ℝ) ^ (4 * c + 3) := by
    rw [show 8 * c + 7 = 2 * (4 * c + 3) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
  have hr := ratio_pow_le 64 ((4 * c + 5 : ℕ) : ℝ) (4 * c + 3) (by norm_num) hB (by
    have := exp_two_le
    have : (512 : ℝ) ≤ ((4 * c + 5 : ℕ) : ℝ) := by exact_mod_cast (show 512 ≤ 4 * c + 5 by omega)
    nlinarith)
  calc (8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial
      ≤ (8 : ℝ) ^ (8 * c + 7) / ((4 * c + 5 : ℕ) : ℝ) ^ (4 * c + 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = 8 * ((64 : ℝ) ^ (4 * c + 3) / ((4 * c + 5 : ℕ) : ℝ) ^ (4 * c + 3)) := by rw [hnum]; ring
    _ ≤ 8 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); exact_mod_cast hr

/-- `4^(8c+7)/(8c+6)! ≤ 4 e^{−2(4c+3)}` for `c ≥ 32`. -/
theorem trunc_ratio_O (c : ℕ) (hc : 32 ≤ c) :
    (4 : ℝ) ^ (8 * c + 7) / (8 * c + 6).factorial ≤ 4 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ)) := by
  have hf := fact_lower (8 * c + 6) (4 * c + 3) (by omega)
  have he : (8 * c + 6 + 1 - (4 * c + 3) : ℕ) = 4 * c + 4 := by omega
  rw [he] at hf
  have hB : (0 : ℝ) < ((4 * c + 4 : ℕ) : ℝ) := by positivity
  have hnum : (4 : ℝ) ^ (8 * c + 7) = 4 * (16 : ℝ) ^ (4 * c + 3) := by
    rw [show 8 * c + 7 = 2 * (4 * c + 3) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
  have hr := ratio_pow_le 16 ((4 * c + 4 : ℕ) : ℝ) (4 * c + 3) (by norm_num) hB (by
    have := exp_two_le
    have : (132 : ℝ) ≤ ((4 * c + 4 : ℕ) : ℝ) := by exact_mod_cast (show 132 ≤ 4 * c + 4 by omega)
    nlinarith)
  calc (4 : ℝ) ^ (8 * c + 7) / (8 * c + 6).factorial
      ≤ (4 : ℝ) ^ (8 * c + 7) / ((4 * c + 4 : ℕ) : ℝ) ^ (4 * c + 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = 4 * ((16 : ℝ) ^ (4 * c + 3) / ((4 * c + 4 : ℕ) : ℝ) ^ (4 * c + 3)) := by rw [hnum]; ring
    _ ≤ 4 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num); exact_mod_cast hr

/-- `(x+1)^k e^{−a x} → 0`. -/
theorem tendsto_poly_exp (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => (x + 1) ^ k * Real.exp (-(a * x))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h1.const_mul ((2 / a) ^ k)
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have := Real.exp_pos (-(a * x)); positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp, id]
    have : (x + 1) ^ k ≤ (2 / a) ^ k * (a * x) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by linarith)
      rw [div_mul_eq_mul_div, show 2 * (a * x) / a = 2 * x by field_simp]
      linarith
    calc (x + 1) ^ k * Real.exp (-(a * x)) ≤ (2 / a) ^ k * (a * x) ^ k * Real.exp (-(a * x)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring

/-- The scale parameter `c = ⌈log(n+1)⌉`. -/
noncomputable def cpar (n : ℕ) : ℕ := ⌈Real.log ((n : ℝ) + 1)⌉₊

theorem n1_le_exp_cpar (n : ℕ) : (n : ℝ) + 1 ≤ Real.exp (cpar n) := by
  have h : Real.log ((n : ℝ) + 1) ≤ cpar n := Nat.le_ceil _
  calc (n : ℝ) + 1 = Real.exp (Real.log ((n : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (cpar n) := Real.exp_le_exp.mpr h

theorem exp_cpar_le (n : ℕ) : Real.exp (cpar n) ≤ Real.exp 1 * ((n : ℝ) + 1) := by
  have h : (cpar n : ℝ) < Real.log ((n : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  calc Real.exp (cpar n) ≤ Real.exp (Real.log ((n : ℝ) + 1) + 1) := Real.exp_le_exp.mpr h.le
    _ = Real.exp 1 * ((n : ℝ) + 1) := by rw [Real.exp_add, Real.exp_log (by positivity)]; ring

theorem inv_n_le (n : ℕ) (hn : 1 ≤ n) : 1 / (n : ℝ) ≤ 2 * Real.exp 1 * Real.exp (-(cpar n : ℝ)) := by
  have h := exp_cpar_le n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hep := Real.exp_pos (cpar n : ℝ)
  rw [Real.exp_neg, div_le_iff₀ (by linarith)]
  rw [show 2 * Real.exp 1 * (Real.exp (cpar n))⁻¹ * n = 2 * Real.exp 1 * n / Real.exp (cpar n) by ring,
    le_div_iff₀ hep]
  have : Real.exp 1 * ((n : ℝ) + 1) ≤ 2 * Real.exp 1 * n := by
    have := Real.exp_pos 1; nlinarith
  linarith

theorem tendsto_cpar : Tendsto cpar atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨⌈Real.exp b⌉₊, fun n hn => ?_⟩
  have h1 : Real.exp b ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (b : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  unfold cpar
  have h3 := h2.trans (Nat.le_ceil (Real.log ((n : ℝ) + 1)))
  exact_mod_cast h3

/-- Generic squeeze along the scale parameter. -/
theorem tendsto_of_le_poly_exp (f : ℕ → ℝ) (K : ℝ) (k : ℕ) (a : ℝ) (ha : 0 < a)
    (hf0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (hf : ∀ᶠ n in atTop, f n ≤ K * (((cpar n : ℕ) : ℝ) + 1) ^ k * Real.exp (-(a * (cpar n : ℕ)))) :
    Tendsto f atTop (𝓝 0) := by
  have h1 := ((tendsto_poly_exp k a ha).comp (tendsto_natCast_atTop_atTop.comp tendsto_cpar)).const_mul K
  rw [mul_zero] at h1
  refine squeeze_zero' hf0 ?_ h1
  filter_upwards [hf] with n hn
  simp only [Function.comp] at *
  linarith

def Rp (c : ℕ) : ℕ := 16 * c + 12
def Mp (c : ℕ) : ℕ := 400 * (c + 1) ^ 2

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; linarith

/-- The exponential piece of `GErr`. -/
theorem G2_le (n c : ℕ) (hx : (n : ℝ) + 1 ≤ Real.exp c) :
    ((Rp c : ℝ) + 1) * (4 * ((n : ℝ) + 1)) ^ (Rp c)
      * (2 * ((n : ℝ) ^ (Rp c + 3) * (((n : ℝ) + 1) ^ (Rp c + 4) * Real.exp (-((Mp c : ℝ) / 4)))))
      ≤ 2 * ((Rp c : ℝ) + 1) * Real.exp (-(c : ℝ)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set R := Rp c
  have h1 : (4 * ((n : ℝ) + 1)) ^ R ≤ Real.exp (2 * R) * Real.exp (c * R) := by
    rw [mul_pow]
    apply mul_le_mul _ (pow_le_exp_mul _ c (by positivity) hx R) (by positivity) (by positivity)
    calc (4 : ℝ) ^ R ≤ (Real.exp 2) ^ R := pow_le_pow_left₀ (by norm_num) four_le_exp_two R
      _ = Real.exp (2 * R) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : (n : ℝ) ^ (R + 3) ≤ Real.exp (c * ((R + 3 : ℕ) : ℝ)) :=
    pow_le_exp_mul _ c hn0 (by linarith) _
  have h3 : ((n : ℝ) + 1) ^ (R + 4) ≤ Real.exp (c * ((R + 4 : ℕ) : ℝ)) :=
    pow_le_exp_mul _ c (by positivity) hx _
  have hexp : 2 * (R : ℝ) + c * R + c * ((R + 3 : ℕ) : ℝ) + c * ((R + 4 : ℕ) : ℝ) - (Mp c : ℝ) / 4 ≤ -(c : ℝ) := by
    simp only [R, Rp, Mp]; push_cast; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hR0 : (0 : ℝ) ≤ (R : ℝ) + 1 := by positivity
  calc ((R : ℝ) + 1) * (4 * ((n : ℝ) + 1)) ^ R
        * (2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((Mp c : ℝ) / 4)))))
      ≤ ((R : ℝ) + 1) * (Real.exp (2 * R) * Real.exp (c * R))
        * (2 * (Real.exp (c * ((R + 3 : ℕ) : ℝ)) * (Real.exp (c * ((R + 4 : ℕ) : ℝ))
          * Real.exp (-((Mp c : ℝ) / 4))))) := by
        gcongr
    _ = 2 * ((R : ℝ) + 1) * Real.exp (2 * R + c * R + c * ((R + 3 : ℕ) : ℝ) + c * ((R + 4 : ℕ) : ℝ)
          - (Mp c : ℝ) / 4) := by
        rw [show 2 * (R : ℝ) + c * R + c * ((R + 3 : ℕ) : ℝ) + c * ((R + 4 : ℕ) : ℝ) - (Mp c : ℝ) / 4
            = 2 * R + c * R + c * ((R + 3 : ℕ) : ℝ) + c * ((R + 4 : ℕ) : ℝ) + (-((Mp c : ℝ) / 4)) by ring]
        simp only [Real.exp_add]; ring
    _ ≤ 2 * ((R : ℝ) + 1) * Real.exp (-(c : ℝ)) := by
        gcongr

/-- The exponential spread piece of `oErr`. -/
theorem O1_le (n c : ℕ) (hx : (n : ℝ) + 1 ≤ Real.exp c) :
    ((Rp c : ℝ) + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ (Rp c) * Real.exp (-(Mp c : ℝ) / 2))
      ≤ ((Rp c : ℝ) + 1) * Real.exp (-(c : ℝ)) := by
  set R := Rp c
  have h1 : (4 * ((n : ℝ) + 1) ^ 2) ^ R ≤ Real.exp (2 * R) * Real.exp (c * ((2 * R : ℕ) : ℝ)) := by
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul _ (pow_le_exp_mul _ c (by positivity) hx _) (by positivity) (by positivity)
    calc (4 : ℝ) ^ R ≤ (Real.exp 2) ^ R := pow_le_pow_left₀ (by norm_num) four_le_exp_two R
      _ = Real.exp (2 * R) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hexp : 2 * (R : ℝ) + c * ((2 * R : ℕ) : ℝ) + (-(Mp c : ℝ) / 2) ≤ -(c : ℝ) := by
    simp only [R, Rp, Mp]; push_cast; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  calc ((R : ℝ) + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(Mp c : ℝ) / 2))
      ≤ ((R : ℝ) + 1) * (Real.exp (2 * R) * Real.exp (c * ((2 * R : ℕ) : ℝ)) * Real.exp (-(Mp c : ℝ) / 2)) := by
        gcongr
    _ = ((R : ℝ) + 1) * Real.exp (2 * R + c * ((2 * R : ℕ) : ℝ) + (-(Mp c : ℝ) / 2)) := by
        simp only [Real.exp_add]
    _ ≤ ((R : ℝ) + 1) * Real.exp (-(c : ℝ)) := by gcongr

/-- The truncation piece of `GErr`. -/
theorem G1_le (n c : ℕ) (hx : (n : ℝ) + 1 ≤ Real.exp c) (hc : 127 ≤ c) :
    (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 * (64 * (n : ℝ) ^ 3
      * (8 ^ ((Rp c + 1 + 1) / 2) / ((Rp c + 1 + 1) / 2).factorial))
      ≤ 512 * (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-(c : ℝ)) := by
  have hu : (Rp c + 1 + 1) / 2 = 8 * c + 7 := by simp only [Rp]; omega
  rw [hu]
  have hr := trunc_ratio_G c hc
  have hn3 : (n : ℝ) ^ 3 ≤ Real.exp (c * ((3 : ℕ) : ℝ)) :=
    pow_le_exp_mul _ c (Nat.cast_nonneg n) (by linarith) 3
  have hprod : (n : ℝ) ^ 3 * ((8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial) ≤ 8 * Real.exp (-(c : ℝ)) := by
    calc (n : ℝ) ^ 3 * ((8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial)
        ≤ Real.exp (c * ((3 : ℕ) : ℝ)) * (8 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ))) :=
          mul_le_mul hn3 hr (by positivity) (by positivity)
      _ = 8 * Real.exp (c * ((3 : ℕ) : ℝ) + -2 * ((4 * c + 3 : ℕ) : ℝ)) := by rw [Real.exp_add]; ring
      _ ≤ 8 * Real.exp (-(c : ℝ)) := by
          gcongr; push_cast; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hA : (0 : ℝ) ≤ (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
  calc (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 * (64 * (n : ℝ) ^ 3 * ((8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial))
      = (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 * 64 * ((n : ℝ) ^ 3 * ((8 : ℝ) ^ (8 * c + 7) / (8 * c + 7).factorial)) := by
        ring
    _ ≤ (((Rp c + 1 : ℕ) : ℝ) + 1) ^ 2 * 64 * (8 * Real.exp (-(c : ℝ))) := by gcongr
    _ = _ := by ring

/-- The truncation piece of `oErr`. -/
theorem O3_le (n c : ℕ) (hx : (n : ℝ) + 1 ≤ Real.exp c) (hc : 32 ≤ c) :
    ((n : ℝ) + 1) * (4 ^ (Rp c / 2 + 1) / (Rp c / 2).factorial) ≤ 4 * Real.exp (-(c : ℝ)) := by
  have hu : Rp c / 2 = 8 * c + 6 := by simp only [Rp]; omega
  rw [hu, show 8 * c + 6 + 1 = 8 * c + 7 by ring]
  have hr := trunc_ratio_O c hc
  calc ((n : ℝ) + 1) * ((4 : ℝ) ^ (8 * c + 7) / (8 * c + 6).factorial)
      ≤ Real.exp c * (4 * Real.exp (-2 * ((4 * c + 3 : ℕ) : ℝ))) :=
        mul_le_mul hx hr (by positivity) (by positivity)
    _ = 4 * Real.exp (c + -2 * ((4 * c + 3 : ℕ) : ℝ)) := by rw [Real.exp_add]; ring
    _ ≤ 4 * Real.exp (-(c : ℝ)) := by gcongr; push_cast; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem exp8_le : Real.exp 8 ≤ 6561 := by
  have h := exp_one_le_three
  have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 8 ≤ (3 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le h 8
    _ = 6561 := by norm_num

theorem inv_n_le' (n : ℕ) (hn : 1 ≤ n) : 1 / (n : ℝ) ≤ 6 * Real.exp (-(cpar n : ℝ)) := by
  have := inv_n_le n hn
  have h3 := exp_one_le_three
  have hp := Real.exp_pos (-(cpar n : ℝ))
  nlinarith

theorem GErr_le (n : ℕ) (hn : 1 ≤ n) (hc : 127 ≤ cpar n) :
    GErr n (Rp (cpar n)) (Mp (cpar n)) ≤ 2 ^ 60 * (((cpar n : ℕ) : ℝ) + 1) ^ 4 * Real.exp (-(cpar n : ℝ)) := by
  set c := cpar n with hcdef
  have hx := n1_le_exp_cpar n
  rw [← hcdef] at hx
  have g1 := G1_le n c hx hc
  have g2 := G2_le n c hx
  have hinv := inv_n_le' n hn
  rw [← hcdef] at hinv
  have he8 := exp8_le
  have hE := Real.exp_pos (-(c : ℝ))
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
  have hp4 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ hc1
  unfold GErr
  have e1 : (((Rp c + 1 : ℕ) : ℝ) + 1) = 16 * (c : ℝ) + 14 := by simp only [Rp]; push_cast; ring
  have e2 : ((Rp c : ℝ) + 1) = 16 * (c : ℝ) + 13 := by simp only [Rp]; push_cast; ring
  have eM : (Mp c : ℝ) = 400 * ((c : ℝ) + 1) ^ 2 := by simp only [Mp]; push_cast; ring
  rw [e1] at g1; rw [e2] at g2
  rw [e1, e2]
  have hG3 : 2 ^ 20 * Real.exp 8 * (((Mp c : ℕ) : ℝ) ^ 2 + 1) / n
      ≤ 2 ^ 20 * 6561 * 160001 * 6 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) := by
    rw [eM]
    have hM2 : (400 * ((c : ℝ) + 1) ^ 2) ^ 2 + 1 ≤ 160001 * ((c : ℝ) + 1) ^ 4 := by nlinarith
    have : 2 ^ 20 * Real.exp 8 * ((400 * ((c : ℝ) + 1) ^ 2) ^ 2 + 1) / n
        = 2 ^ 20 * Real.exp 8 * ((400 * ((c : ℝ) + 1) ^ 2) ^ 2 + 1) * (1 / n) := by ring
    rw [this]
    have hpos : 0 ≤ (400 * ((c : ℝ) + 1) ^ 2) ^ 2 + 1 := by positivity
    calc 2 ^ 20 * Real.exp 8 * ((400 * ((c : ℝ) + 1) ^ 2) ^ 2 + 1) * (1 / n)
        ≤ 2 ^ 20 * 6561 * (160001 * ((c : ℝ) + 1) ^ 4) * (6 * Real.exp (-(c : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hq2 : ((c : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hq1 : ((c : ℝ) + 1) ≤ ((c : ℝ) + 1) ^ 4 := by
    calc ((c : ℝ) + 1) = ((c : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((c : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hsq : (16 * (c : ℝ) + 14) ^ 2 ≤ 256 * ((c : ℝ) + 1) ^ 4 := by
    have : (16 * (c : ℝ) + 14) ^ 2 ≤ (16 * ((c : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hlin : 2 * (16 * (c : ℝ) + 13) ≤ 32 * ((c : ℝ) + 1) ^ 4 := by nlinarith
  set P := ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hb1 : 512 * (16 * (c : ℝ) + 14) ^ 2 * Real.exp (-(c : ℝ)) ≤ 512 * 256 * P := by
    rw [hP]; have := mul_le_mul_of_nonneg_right hsq hE.le; nlinarith
  have hb2 : 2 * (16 * (c : ℝ) + 13) * Real.exp (-(c : ℝ)) ≤ 32 * P := by
    rw [hP]; have := mul_le_mul_of_nonneg_right hlin hE.le; nlinarith
  have hG3' : 2 ^ 20 * 6561 * 160001 * 6 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ))
      = (2 ^ 20 * 6561 * 160001 * 6) * P := by rw [hP]; ring
  have hK : (512 * 256 + 32 + 2 ^ 20 * 6561 * 160001 * 6 : ℝ) ≤ 2 ^ 60 := by norm_num
  have hfin := mul_le_mul_of_nonneg_right hK hP0
  have hgoal : 2 ^ 60 * (((c : ℕ) : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) = 2 ^ 60 * P := by rw [hP]; ring
  rw [hgoal]
  linarith

theorem oErr_le (n : ℕ) (hn : 1 ≤ n) (hc : 32 ≤ cpar n) :
    oErr n (Rp (cpar n)) (Mp (cpar n)) ≤ 2 ^ 40 * (((cpar n : ℕ) : ℝ) + 1) ^ 4 * Real.exp (-(cpar n : ℝ)) := by
  set c := cpar n with hcdef
  have hx := n1_le_exp_cpar n
  rw [← hcdef] at hx
  have o1 := O1_le n c hx
  have o3 := O3_le n c hx hc
  have hinv := inv_n_le' n hn
  rw [← hcdef] at hinv
  have he8 := exp8_le
  have hE := Real.exp_pos (-(c : ℝ))
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
  have hp4 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ hc1
  unfold oErr
  have e2 : ((Rp c : ℝ) + 1) = 16 * (c : ℝ) + 13 := by simp only [Rp]; push_cast; ring
  have eM : (Mp c : ℝ) = 400 * ((c : ℝ) + 1) ^ 2 := by simp only [Mp]; push_cast; ring
  rw [e2] at o1
  rw [e2]
  have hO2 : 2 ^ 12 * ((Mp c : ℕ) : ℝ) * Real.exp 8 / n
      ≤ 2 ^ 12 * 400 * 6561 * 6 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) := by
    rw [eM]
    have : 2 ^ 12 * (400 * ((c : ℝ) + 1) ^ 2) * Real.exp 8 / n
        = 2 ^ 12 * (400 * ((c : ℝ) + 1) ^ 2) * Real.exp 8 * (1 / n) := by ring
    rw [this]
    have hq : ((c : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
    calc 2 ^ 12 * (400 * ((c : ℝ) + 1) ^ 2) * Real.exp 8 * (1 / n)
        ≤ 2 ^ 12 * (400 * ((c : ℝ) + 1) ^ 4) * 6561 * (6 * Real.exp (-(c : ℝ))) := by gcongr
      _ = _ := by ring
  have hq1 : ((c : ℝ) + 1) ≤ ((c : ℝ) + 1) ^ 4 := by
    calc ((c : ℝ) + 1) = ((c : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((c : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hlin : 16 * (c : ℝ) + 13 ≤ 16 * ((c : ℝ) + 1) ^ 4 := by nlinarith
  set P := ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hb1 : (16 * (c : ℝ) + 13) * Real.exp (-(c : ℝ)) ≤ 16 * P := by
    rw [hP]; have := mul_le_mul_of_nonneg_right hlin hE.le; nlinarith
  have hb3 : 4 * Real.exp (-(c : ℝ)) ≤ 4 * P := by
    rw [hP]; have := mul_le_mul_of_nonneg_right hp4 hE.le; nlinarith
  have hO2' : 2 ^ 12 * 400 * 6561 * 6 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) = (2 ^ 12 * 400 * 6561 * 6) * P := by
    rw [hP]; ring
  have hK : (16 + 2 ^ 12 * 400 * 6561 * 6 + 4 : ℝ) ≤ 2 ^ 40 := by norm_num
  have hfin := mul_le_mul_of_nonneg_right hK hP0
  have hgoal : 2 ^ 40 * (((c : ℕ) : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ)) = 2 ^ 40 * P := by rw [hP]; ring
  rw [hgoal]
  linarith

end CLT
end LevConjecture
