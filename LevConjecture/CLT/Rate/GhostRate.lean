import LevConjecture.CLT.TwoTime.Final
import LevConjecture.CLT.Rate.QuadRate

/-!
# Rate, part 2: the ghost error with a growing truncation depth

With `c = ⌈log(n+1)⌉` and the Bonferroni depth `Rg n = c / 4`, the ghost-avoidance error satisfies
`errG (Rg n) n D ≤ e^{-2c/5}` for `D ≤ 2` and all large `n` (`errG_rate`), and the quadratic
variation satisfies `E|Q - σ²| ≤ 8 e^{-c/5}` for all large `n`, uniformly over groups (`quad_rate`).
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The growing Bonferroni depth. -/
noncomputable def Rg (n : ℕ) : ℕ := cpar n / 4

theorem Rg_le (n : ℕ) : 4 * Rg n ≤ cpar n := by unfold Rg; omega
theorem Rg_ge (n : ℕ) : cpar n ≤ 4 * Rg n + 3 := by unfold Rg; omega

theorem cA1_le_fact (R D : ℕ) (hD : D ≤ 2) :
    cA1 R D ≤ 5 * (4 : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ) := by
  unfold cA1
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hD' : (D : ℝ) ≤ 2 := by exact_mod_cast hD
  have h1 : (2 : ℝ) ^ D ≤ 4 := by
    calc (2 : ℝ) ^ D ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hD
      _ = 4 := by norm_num
  have h2 : (2 * (D : ℝ)) ^ (R + 1) ≤ 4 ^ (R + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : (D : ℝ) ^ (R + 1) ≤ 4 ^ (R + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h0 : (0 : ℝ) ≤ (2 * (D : ℝ)) ^ (R + 1) := by positivity
  nlinarith

theorem four_pow_div_fact (m : ℕ) (hm : 1 ≤ m) :
    (4 : ℝ) ^ m / (m.factorial : ℝ) ≤ (4 * Real.exp 1 / m) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm'.le m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hmm : (0 : ℝ) < (m : ℝ) ^ m := by positivity
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul]; ring_nf
  rw [div_le_iff₀ hf] at h
  rw [div_pow, mul_pow, div_le_div_iff₀ hf hmm, ← hexp]
  calc (4 : ℝ) ^ m * (m : ℝ) ^ m ≤ 4 ^ m * (Real.exp m * m.factorial) := by gcongr
    _ = 4 ^ m * Real.exp m * m.factorial := by ring

theorem exp_three_le : Real.exp 3 ≤ 21 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le h.le 3
    _ ≤ 21 := by norm_num

theorem four_pow_div_fact_small (m : ℕ) (hm : 84 ≤ m) :
    (4 : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (-(2 * (m : ℝ))) := by
  refine (four_pow_div_fact m (by omega)).trans ?_
  have hm' : (84 : ℝ) ≤ m := by exact_mod_cast hm
  have he3 := exp_three_le
  have he1 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hratio : 4 * Real.exp 1 / m ≤ Real.exp (-2) := by
    rw [Real.exp_neg, div_le_iff₀ (by linarith)]
    have h2 := Real.exp_pos 2
    rw [show (Real.exp 2)⁻¹ * (m : ℝ) = m / Real.exp 2 by ring, le_div_iff₀ h2]
    nlinarith
  calc (4 * Real.exp 1 / m) ^ m ≤ Real.exp (-2) ^ m := pow_le_pow_left₀ (by positivity) hratio m
    _ = Real.exp (-(2 * (m : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf

theorem six_pow_le (R : ℕ) : (6 : ℝ) ^ R ≤ Real.exp (2 * (R : ℝ)) := by
  have h := exp_two_ge
  calc (6 : ℝ) ^ R ≤ Real.exp 2 ^ R := pow_le_pow_left₀ (by norm_num) (by linarith) R
    _ = Real.exp (2 * (R : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem cA2_le (R D : ℕ) (hD : D ≤ 2) : cA2 R D ≤ 32 * ((R : ℝ) + 2) ^ 2 * 6 ^ R := by
  unfold cA2
  have hD' : (D : ℝ) ≤ 2 := by exact_mod_cast hD
  have t1 : ∑ r ∈ range (R + 1), (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r / ((r - 1).factorial : ℝ)
      ≤ ∑ _r ∈ range (R + 1), (R : ℝ) * 8 * 4 ^ R := by
    refine sum_le_sum (fun r hr => ?_)
    have hrR : r ≤ R := by have := mem_range.mp hr; omega
    have hr' : (r : ℝ) ≤ R := by exact_mod_cast hrR
    have hf : (1 : ℝ) ≤ ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h8 : (2 : ℝ) ^ (D + 1) ≤ 8 := by
      calc (2 : ℝ) ^ (D + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 8 := by norm_num
    have h4 : (2 * (D : ℝ)) ^ r ≤ 4 ^ R :=
      (pow_le_pow_left₀ (by positivity) (by linarith) r).trans (pow_le_pow_right₀ (by norm_num) hrR)
    have hnum : (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r ≤ (R : ℝ) * 8 * 4 ^ R := by
      have : (0 : ℝ) ≤ (r : ℝ) * 2 ^ (D + 1) := by positivity
      calc (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r ≤ (r : ℝ) * 2 ^ (D + 1) * 4 ^ R :=
            mul_le_mul_of_nonneg_left h4 this
        _ ≤ (R : ℝ) * 8 * 4 ^ R := by gcongr
    calc _ ≤ (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r := div_le_self (by positivity) hf
      _ ≤ _ := hnum
  rw [sum_const, card_range, nsmul_eq_mul] at t1
  have t2 : ((R : ℝ) + 2) ^ 2 * ((D : ℝ) + 1) ^ (R + 1) * 2 ^ (R + 1 + D)
      ≤ ((R : ℝ) + 2) ^ 2 * 3 ^ (R + 1) * 2 ^ (R + 3) := by
    have a1 : ((D : ℝ) + 1) ^ (R + 1) ≤ 3 ^ (R + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have a2 : (2 : ℝ) ^ (R + 1 + D) ≤ 2 ^ (R + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
  have e2 : ((R : ℝ) + 2) ^ 2 * 3 ^ (R + 1) * 2 ^ (R + 3) = 24 * ((R : ℝ) + 2) ^ 2 * 6 ^ R := by
    rw [pow_succ, pow_add, show (6 : ℝ) ^ R = 3 ^ R * 2 ^ R by rw [← mul_pow]; norm_num]; ring
  have h46 : (4 : ℝ) ^ R ≤ 6 ^ R := pow_le_pow_left₀ (by norm_num) (by norm_num) R
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have e1 : ((R + 1 : ℕ) : ℝ) * ((R : ℝ) * 8 * 4 ^ R) ≤ 8 * ((R : ℝ) + 2) ^ 2 * 6 ^ R := by
    push_cast
    have : ((R : ℝ) + 1) * R ≤ ((R : ℝ) + 2) ^ 2 := by nlinarith
    have h6 : (0 : ℝ) ≤ 6 ^ R := by positivity
    calc ((R : ℝ) + 1) * ((R : ℝ) * 8 * 4 ^ R) = 8 * (((R : ℝ) + 1) * R) * 4 ^ R := by ring
      _ ≤ 8 * ((R : ℝ) + 2) ^ 2 * 6 ^ R := by gcongr
  linarith

/-- **The ghost error with growing depth**, before simplification. -/
theorem errG_Rg_le (n D : ℕ) (hn : 1 ≤ n) (hD : D ≤ 2) (hc : 336 ≤ cpar n) :
    errG (Rg n) n D ≤ 6100 * ((cpar n : ℝ) + 2) ^ 4 * Real.exp (-((cpar n : ℝ) / 2)) := by
  set c := cpar n with hcdef
  set R := Rg n with hRdef
  have hR1 := Rg_le n
  have hR2 := Rg_ge n
  rw [← hcdef, ← hRdef] at hR1 hR2
  have hRc : (R : ℝ) ≤ (c : ℝ) / 4 := by
    have : ((4 * R : ℕ) : ℝ) ≤ c := by exact_mod_cast hR1
    push_cast at this; linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hinv := inv_n_le' n hn
  rw [← hcdef] at hinv
  unfold errG
  -- `cA1`
  have hA1 : cA1 R D ≤ 5 * Real.exp (-((c : ℝ) / 2)) := by
    refine (cA1_le_fact R D hD).trans ?_
    have hm : 84 ≤ R + 1 := by omega
    have h := four_pow_div_fact_small (R + 1) hm
    have hcm : (c : ℝ) / 2 ≤ 2 * ((R + 1 : ℕ) : ℝ) := by
      have : (c : ℝ) ≤ 4 * R + 3 := by exact_mod_cast hR2
      push_cast; linarith
    rw [mul_div_assoc]
    have := Real.exp_le_exp.mpr (neg_le_neg hcm)
    linarith
  -- `cA2`
  have hA2 : cA2 R D ≤ 32 * ((c : ℝ) + 2) ^ 2 * Real.exp ((c : ℝ) / 2) := by
    refine (cA2_le R D hD).trans ?_
    have h6 : (6 : ℝ) ^ R ≤ Real.exp ((c : ℝ) / 2) :=
      (six_pow_le R).trans (Real.exp_le_exp.mpr (by linarith))
    have hRc2 : ((R : ℝ) + 2) ^ 2 ≤ ((c : ℝ) + 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    gcongr
  have hM := Mpar_le_cpar R n
  rw [← hcdef] at hM
  have hM' : (Mpar R n : ℝ) + 1 ≤ 30 * ((c : ℝ) + 2) ^ 2 := by nlinarith
  have hE := Real.exp_pos (-((c : ℝ) / 2))
  have hEE : Real.exp ((c : ℝ) / 2) * Real.exp (-(c : ℝ)) = Real.exp (-((c : ℝ) / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hEc : Real.exp (-(c : ℝ)) ≤ Real.exp (-((c : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hA2' : cA2 R D * ((Mpar R n : ℝ) + 1) / n
      ≤ 32 * ((c : ℝ) + 2) ^ 2 * Real.exp ((c : ℝ) / 2) * (30 * ((c : ℝ) + 2) ^ 2) * (6 * Real.exp (-(c : ℝ))) := by
    rw [mul_div_assoc]
    have h0 : 0 ≤ cA2 R D := by unfold cA2; positivity
    have h1 : ((Mpar R n : ℝ) + 1) / n ≤ (30 * ((c : ℝ) + 2) ^ 2) * (6 * Real.exp (-(c : ℝ))) := by
      rw [div_eq_mul_one_div]; gcongr
    calc cA2 R D * (((Mpar R n : ℝ) + 1) / n) ≤ cA2 R D * ((30 * ((c : ℝ) + 2) ^ 2) * (6 * Real.exp (-(c : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ ≤ 32 * ((c : ℝ) + 2) ^ 2 * Real.exp ((c : ℝ) / 2) * ((30 * ((c : ℝ) + 2) ^ 2) * (6 * Real.exp (-(c : ℝ)))) :=
          mul_le_mul_of_nonneg_right hA2 (by positivity)
      _ = _ := by ring
  have hA2'' : 32 * ((c : ℝ) + 2) ^ 2 * Real.exp ((c : ℝ) / 2) * (30 * ((c : ℝ) + 2) ^ 2) * (6 * Real.exp (-(c : ℝ)))
      = 5760 * ((c : ℝ) + 2) ^ 4 * Real.exp (-((c : ℝ) / 2)) := by
    rw [← hEE]; ring
  have hD2 : 2 * (D : ℝ) / n ≤ 24 * Real.exp (-((c : ℝ) / 2)) := by
    have hD' : (D : ℝ) ≤ 2 := by exact_mod_cast hD
    rw [mul_div_assoc, div_eq_mul_one_div (D : ℝ)]
    have : (D : ℝ) * (1 / n) ≤ 2 * (6 * Real.exp (-(c : ℝ))) := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      calc (D : ℝ) * (1 / n) ≤ 2 * (1 / n) := by gcongr
        _ ≤ 2 * (6 * Real.exp (-(c : ℝ))) := by gcongr
    nlinarith
  have hc2 : (1 : ℝ) ≤ ((c : ℝ) + 2) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith

/-- A generic eventual bound: `K (c+1)^k e^{-a c} ≤ e^{-b c}` eventually, for `b < a`. -/
theorem eventually_poly_exp_le (K : ℝ) (k : ℕ) (a b : ℝ) (hK : 0 ≤ K) (hab : b < a) :
    ∀ᶠ n : ℕ in atTop, K * (((cpar n : ℕ) : ℝ) + 1) ^ k * Real.exp (-(a * (cpar n : ℕ)))
      ≤ Real.exp (-(b * (cpar n : ℕ))) := by
  have h := tendsto_of_le_poly_exp (fun n => K * (((cpar n : ℕ) : ℝ) + 1) ^ k * Real.exp (-((a - b) * (cpar n : ℕ))))
    K k (a - b) (by linarith) (Eventually.of_forall (fun n => by positivity))
    (Eventually.of_forall (fun n => le_rfl))
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
  have e : K * (((cpar n : ℕ) : ℝ) + 1) ^ k * Real.exp (-(a * (cpar n : ℕ)))
      = K * (((cpar n : ℕ) : ℝ) + 1) ^ k * Real.exp (-((a - b) * (cpar n : ℕ))) * Real.exp (-(b * (cpar n : ℕ))) := by
    have : Real.exp (-(a * (cpar n : ℕ)))
        = Real.exp (-((a - b) * (cpar n : ℕ))) * Real.exp (-(b * (cpar n : ℕ))) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [e]
  have := Real.exp_pos (-(b * (cpar n : ℕ)))
  nlinarith

/-- **`errG (Rg n) n D ≤ e^{-2c/5}`** for `D ≤ 2` and all large `n`. -/
theorem errG_rate : ∀ᶠ n : ℕ in atTop, ∀ D ≤ 2,
    errG (Rg n) n D ≤ Real.exp (-((2 / 5 : ℝ) * (cpar n : ℕ))) := by
  filter_upwards [eventually_poly_exp_le (6100 * 16) 4 (1 / 2) (2 / 5) (by norm_num) (by norm_num),
    tendsto_cpar.eventually (eventually_ge_atTop 336), eventually_ge_atTop 1] with n h1 hc hn
  intro D hD
  refine (errG_Rg_le n D hn hD hc).trans (le_trans ?_ h1)
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  have : ((cpar n : ℝ) + 2) ^ 4 ≤ 16 * ((cpar n : ℝ) + 1) ^ 4 := by
    have : (cpar n : ℝ) + 2 ≤ 2 * ((cpar n : ℝ) + 1) := by linarith
    calc ((cpar n : ℝ) + 2) ^ 4 ≤ (2 * ((cpar n : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = 16 * ((cpar n : ℝ) + 1) ^ 4 := by ring
  have he : Real.exp (-((cpar n : ℝ) / 2)) = Real.exp (-((1 / 2 : ℝ) * (cpar n : ℕ))) := by ring_nf
  rw [he]
  have := Real.exp_pos (-((1 / 2 : ℝ) * (cpar n : ℕ)))
  nlinarith

/-- The threshold for the quadratic variation. -/
noncomputable def Tq (n : ℕ) : ℕ := Mpar (Rg n) n + ⌈Real.exp ((cpar n : ℝ) / 2)⌉₊

theorem sqrt_le_of_le_sq {y z : ℝ} (hz : 0 ≤ z) (h : y ≤ z ^ 2) : Real.sqrt y ≤ z :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hz).le

theorem Mpar_Rg_le (n : ℕ) : (Mpar (Rg n) n : ℝ) ≤ 25 * ((cpar n : ℝ) + 1) ^ 2 := by
  have h := Mpar_le_cpar (Rg n) n
  have hR : ((4 * Rg n : ℕ) : ℝ) ≤ cpar n := by exact_mod_cast Rg_le n
  push_cast at hR
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  nlinarith

/-- The size conditions needed for the quantitative quadratic variation. -/
theorem eventually_Rg_sizes : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 4 * ((Rg n + 1 + 2) * Mpar (Rg n) n) ≤ n := by
  filter_upwards [eventually_poly_exp_le (6 * 4 * 25 * 4) 3 1 0 (by norm_num) (by norm_num),
    eventually_ge_atTop 2] with n h1 hn
  refine ⟨hn, ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv := inv_n_le' n hn1
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  have hR : ((4 * Rg n : ℕ) : ℝ) ≤ cpar n := by exact_mod_cast Rg_le n
  push_cast at hR
  have hM := Mpar_Rg_le n
  have hprod : (((4 * ((Rg n + 1 + 2) * Mpar (Rg n) n)) : ℕ) : ℝ) ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (25 * ((cpar n : ℝ) + 1) ^ 2)) := by
    push_cast
    have : (Rg n : ℝ) + 1 + 2 ≤ 4 * ((cpar n : ℝ) + 1) := by linarith
    gcongr
  simp only [zero_mul, neg_zero, Real.exp_zero] at h1
  have hP : 4 * ((4 * ((cpar n : ℝ) + 1)) * (25 * ((cpar n : ℝ) + 1) ^ 2)) * (1 / n) ≤ 1 := by
    have hpos : 0 ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (25 * ((cpar n : ℝ) + 1) ^ 2)) := by positivity
    calc _ ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (25 * ((cpar n : ℝ) + 1) ^ 2)) * (6 * Real.exp (-(cpar n : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv hpos
      _ = 6 * 4 * 25 * 4 * ((cpar n : ℝ) + 1) ^ 3 * Real.exp (-(1 * (cpar n : ℝ))) := by ring_nf
      _ ≤ 1 := h1
  have : (((4 * ((Rg n + 1 + 2) * Mpar (Rg n) n)) : ℕ) : ℝ) ≤ n := by
    rw [mul_one_div, div_le_one hN] at hP
    linarith
  exact_mod_cast this

/-- **Quantitative convergence of the quadratic variation**: `E|Q - σ²| ≤ 9 e^{-c/5}` for all
large `n`, uniformly over groups. -/
theorem quad_rate : ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G),
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
      ≤ 9 * Real.exp (-((1 / 5 : ℝ) * (cpar n : ℕ))) := by
  filter_upwards [eventually_Rg_sizes, errG_rate,
    eventually_poly_exp_le (6 * 29 * 25) 2 1 (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le 6 0 (1 / 2) (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le 60 0 1 (1 / 5) (by norm_num) (by norm_num)] with n hsz herr hE1 hE2 hE3
  intro G _ _ _ e
  obtain ⟨hn2, hsm⟩ := hsz
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hinv : 1 / (n : ℝ) ≤ 6 * Real.exp (-(c : ℝ)) := inv_n_le' n hn1
  have hT : Mpar (Rg n) n ≤ Tq n := by unfold Tq; omega
  have hQ := mean_abs_Q_T e (Rg n) (Tq n) hT hn2 hsm
  refine hQ.trans ?_
  set x := Real.exp (-((1 / 5 : ℝ) * (c : ℕ))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxx : x ^ 2 = Real.exp (-((2 / 5 : ℝ) * (c : ℕ))) := by
    rw [hx, ← Real.exp_nat_mul]; ring_nf
  have hc1 : Real.exp (-(c : ℝ)) ≤ x ^ 2 := by
    rw [hxx]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hc2 : Real.exp (-((c : ℝ) / 2)) ≤ x ^ 2 := by
    rw [hxx]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
  -- piece 1: `√(1/n) ≤ 3x`
  have p1 : Real.sqrt (1 / n) ≤ 3 * x := by
    apply sqrt_le_of_le_sq (by positivity)
    nlinarith
  -- piece 2: `(T+3)/n ≤ 2x`
  have hexp_pos := Real.exp_pos ((c : ℝ) / 2)
  have hTle : (Tq n : ℝ) + 3 ≤ 29 * ((c : ℝ) + 1) ^ 2 + Real.exp ((c : ℝ) / 2) := by
    unfold Tq
    push_cast
    have := Mpar_Rg_le n
    have := (Nat.ceil_lt_add_one (Real.exp_pos ((cpar n : ℝ) / 2)).le)
    nlinarith
  have p2 : ((Tq n : ℝ) + 3) / n ≤ 2 * x := by
    rw [div_eq_mul_one_div]
    have h0 : 0 ≤ (Tq n : ℝ) + 3 := by positivity
    calc ((Tq n : ℝ) + 3) * (1 / n) ≤ (29 * ((c : ℝ) + 1) ^ 2 + Real.exp ((c : ℝ) / 2)) * (6 * Real.exp (-(c : ℝ))) := by
          gcongr
      _ = 6 * 29 * ((c : ℝ) + 1) ^ 2 * Real.exp (-(c : ℝ)) + 6 * Real.exp (-((c : ℝ) / 2)) := by
          rw [add_mul, show Real.exp ((c : ℝ) / 2) * (6 * Real.exp (-(c : ℝ))) = 6 * Real.exp (-((c : ℝ) / 2)) by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf]
          ring
      _ ≤ x + x := by
          have h1 : 6 * 29 * ((c : ℝ) + 1) ^ 2 * Real.exp (-(c : ℝ)) ≤ x := by
            have : 6 * 29 * ((c : ℝ) + 1) ^ 2 * Real.exp (-(c : ℝ))
                ≤ 6 * 29 * 25 * (((c : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-(1 * ((c : ℕ) : ℝ))) := by
              have : 0 ≤ ((c : ℝ) + 1) ^ 2 * Real.exp (-(c : ℝ)) := by positivity
              simp only [one_mul]; nlinarith
            exact this.trans hE1
          have h2 : 6 * Real.exp (-((c : ℝ) / 2)) ≤ x := by
            have := hE2; simp only [pow_zero, mul_one] at this
            calc 6 * Real.exp (-((c : ℝ) / 2)) = 6 * Real.exp (-((1 / 2 : ℝ) * ((c : ℕ) : ℝ))) := by ring_nf
              _ ≤ x := this
          linarith
      _ = 2 * x := by ring
  -- piece 3: the square root
  have p3 : Real.sqrt (1 / (Tq n : ℝ) + 3 * errG (Rg n) n 1 + errG (Rg n) n 2) ≤ 3 * x := by
    apply sqrt_le_of_le_sq (by positivity)
    have h1 := herr 1 (by norm_num)
    have h2 := herr 2 (by norm_num)
    rw [← hxx] at h1 h2
    have hT1 : Real.exp ((c : ℝ) / 2) ≤ Tq n := by
      unfold Tq; push_cast
      have := Nat.le_ceil (Real.exp ((cpar n : ℝ) / 2))
      have : (0 : ℝ) ≤ Mpar (Rg n) n := Nat.cast_nonneg _
      linarith
    have hT2 : 1 / (Tq n : ℝ) ≤ x ^ 2 := by
      calc 1 / (Tq n : ℝ) ≤ 1 / Real.exp ((c : ℝ) / 2) := one_div_le_one_div_of_le hexp_pos hT1
        _ = Real.exp (-((c : ℝ) / 2)) := by rw [Real.exp_neg, one_div]
        _ ≤ x ^ 2 := hc2
    nlinarith
  -- piece 4: `10/n ≤ x`
  have p4 : 10 / (n : ℝ) ≤ x := by
    have := hE3; simp only [pow_zero, mul_one, one_mul] at this
    calc 10 / (n : ℝ) = 10 * (1 / n) := by ring
      _ ≤ 10 * (6 * Real.exp (-(c : ℝ))) := by gcongr
      _ = 60 * Real.exp (-((c : ℕ) : ℝ)) := by ring
      _ ≤ x := this
  linarith

end CLT
end LevConjecture
