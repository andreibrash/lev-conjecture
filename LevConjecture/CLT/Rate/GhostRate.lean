import LevConjecture.CLT.TwoTime.Final
import LevConjecture.CLT.Rate.QuadRate

/-!
# Rate, part 2: the ghost error with a growing truncation depth

With `c = ⌈log(n+1)⌉` and the Bonferroni depth `Rg K n = c / K` for a large constant `K`, the
ghost-avoidance error satisfies `errG (Rg K n) n D ≤ e^{-(1-η)c}` for `D ≤ 2`, `η > 2/K` and all
large `n` (`errG_rate`), and the quadratic variation satisfies `E|Q - σ²| ≤ e^{-(1/2-η)c}` for every
`0 < η ≤ 1/2` and all large `n`, uniformly over groups (`quad_rate`).
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The growing Bonferroni depth. -/
noncomputable def Rg (K n : ℕ) : ℕ := cpar n / K

theorem Rg_mul_le (K n : ℕ) : (Rg K n : ℝ) * K ≤ cpar n := by
  exact_mod_cast Nat.div_mul_le_self (cpar n) K

theorem Rg_le_cpar (K n : ℕ) : (Rg K n : ℝ) ≤ cpar n := by
  exact_mod_cast Nat.div_le_self (cpar n) K

theorem Rg_succ_ge (K n : ℕ) (hK : 1 ≤ K) : (cpar n : ℝ) ≤ K * ((Rg K n : ℝ) + 1) := by
  have h : cpar n < K * (cpar n / K + 1) := Nat.lt_mul_div_succ (cpar n) (by omega)
  have : ((cpar n : ℕ) : ℝ) ≤ ((K * (cpar n / K + 1) : ℕ) : ℝ) := by exact_mod_cast h.le
  push_cast at this
  unfold Rg; exact this

theorem tendsto_Rg (K : ℕ) (hK : 1 ≤ K) : Tendsto (fun n => Rg K n) atTop atTop :=
  (Nat.tendsto_div_const_atTop (by omega)).comp tendsto_cpar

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

theorem Mpar_Rg_le (K n : ℕ) : (Mpar (Rg K n) n : ℝ) + 1 ≤ 30 * ((cpar n : ℝ) + 1) ^ 2 := by
  have h := Mpar_le_cpar (Rg K n) n
  have hR := Rg_le_cpar K n
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  have h2 : 4 * (2 * (Rg K n : ℝ) + 5) * cpar n ≤ 4 * (2 * (cpar n : ℝ) + 5) * cpar n := by gcongr
  nlinarith

/-- **The ghost error with growing depth**, before simplification. -/
theorem errG_Rg_le (K n D : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) (hD : D ≤ 2)
    (hR : 4 * Real.exp 1 / ((Rg K n + 1 : ℕ) : ℝ) ≤ Real.exp (-(K : ℝ))) :
    errG (Rg K n) n D ≤ 30000 * ((cpar n : ℝ) + 1) ^ 4 * Real.exp (-((1 - 2 / (K : ℝ)) * (cpar n : ℕ))) := by
  set c := cpar n with hcdef
  set R := Rg K n with hRdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hinv := inv_n_le' n hn
  rw [← hcdef] at hinv
  have hRc : (R : ℝ) ≤ c := Rg_le_cpar K n
  have hRK : (R : ℝ) * K ≤ c := Rg_mul_le K n
  have hE := Real.exp_pos (-(c : ℝ))
  set y := Real.exp (2 / (K : ℝ) * c) with hy
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  have hsplit : Real.exp (-((1 - 2 / (K : ℝ)) * (c : ℕ))) = y * Real.exp (-(c : ℝ)) := by
    rw [hy, ← Real.exp_add]; ring_nf
  have hc1 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  unfold errG
  -- `cA1`
  have hA1 : cA1 R D ≤ 5 * Real.exp (-(c : ℝ)) := by
    refine (cA1_le_fact R D hD).trans ?_
    have h := four_pow_div_fact (R + 1) (by omega)
    have h2 : (4 * Real.exp 1 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) ≤ Real.exp (-(c : ℝ)) := by
      calc (4 * Real.exp 1 / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) ≤ Real.exp (-(K : ℝ)) ^ (R + 1) :=
            pow_le_pow_left₀ (by positivity) hR _
        _ = Real.exp (-((K : ℝ) * ((R : ℝ) + 1))) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp (-(c : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg (Rg_succ_ge K n hK))
    rw [mul_div_assoc]
    linarith
  -- `cA2`
  have hA2 : cA2 R D ≤ 32 * (4 * ((c : ℝ) + 1) ^ 2) * y := by
    refine (cA2_le R D hD).trans ?_
    have h6 : (6 : ℝ) ^ R ≤ y := by
      refine (six_pow_le R).trans (Real.exp_le_exp.mpr ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hK0]; linarith
    have hRc2 : ((R : ℝ) + 2) ^ 2 ≤ 4 * ((c : ℝ) + 1) ^ 2 := by
      calc ((R : ℝ) + 2) ^ 2 ≤ (2 * ((c : ℝ) + 1)) ^ 2 := by
            apply pow_le_pow_left₀ (by positivity); linarith
        _ = _ := by ring
    gcongr
  have hM := Mpar_Rg_le K n
  rw [← hRdef, ← hcdef] at hM
  have hA2' : cA2 R D * ((Mpar R n : ℝ) + 1) / n
      ≤ 23040 * ((c : ℝ) + 1) ^ 4 * (y * Real.exp (-(c : ℝ))) := by
    rw [mul_div_assoc]
    have h0 : 0 ≤ cA2 R D := cA2_nonneg R D
    have h1 : ((Mpar R n : ℝ) + 1) / n ≤ (30 * ((c : ℝ) + 1) ^ 2) * (6 * Real.exp (-(c : ℝ))) := by
      rw [div_eq_mul_one_div]; gcongr
    calc cA2 R D * (((Mpar R n : ℝ) + 1) / n)
        ≤ (32 * (4 * ((c : ℝ) + 1) ^ 2) * y) * ((30 * ((c : ℝ) + 1) ^ 2) * (6 * Real.exp (-(c : ℝ)))) :=
          mul_le_mul hA2 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hD2 : 2 * (D : ℝ) / n ≤ 24 * Real.exp (-(c : ℝ)) := by
    have hD' : (D : ℝ) ≤ 2 := by exact_mod_cast hD
    have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
    calc 2 * (D : ℝ) / n = 2 * D * (1 / n) := by ring
      _ ≤ 2 * 2 * (6 * Real.exp (-(c : ℝ))) := by gcongr
      _ = _ := by ring
  rw [hsplit]
  have hyE : Real.exp (-(c : ℝ)) ≤ ((c : ℝ) + 1) ^ 4 * (y * Real.exp (-(c : ℝ))) := by
    have : 1 ≤ ((c : ℝ) + 1) ^ 4 * y := by nlinarith
    calc Real.exp (-(c : ℝ)) = 1 * Real.exp (-(c : ℝ)) := (one_mul _).symm
      _ ≤ (((c : ℝ) + 1) ^ 4 * y) * Real.exp (-(c : ℝ)) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ ((c : ℝ) + 1) ^ 4 * (y * Real.exp (-(c : ℝ))) := by positivity
  linarith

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

/-- Powers of `c` are at most `e^{ηc}` eventually. -/
theorem eventually_poly_le_exp (A : ℝ) (k : ℕ) (η : ℝ) (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, A * (((cpar n : ℕ) : ℝ) + 1) ^ k ≤ Real.exp (η * (cpar n : ℕ)) := by
  filter_upwards [eventually_poly_exp_le A k 0 (-η) hA (by linarith)] with n hn
  simpa using hn

/-- For every `η > 0` there is a `K` with `errG (Rg K n) n D ≤ e^{-(1-η)c}` for `D ≤ 2` and all
large `n`. -/
theorem errG_rate (η : ℝ) (hη : 0 < η) : ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ D ≤ 2,
    errG (Rg K n) n D ≤ Real.exp (-((1 - η) * (cpar n : ℕ))) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (2 / η))
  have hK1 : (1 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK
  have hK2 : 2 / η < K := lt_of_le_of_lt (le_max_right _ _) hK
  have hKn : 1 ≤ K := by exact_mod_cast hK1.le
  have hlt : 2 / (K : ℝ) < η := by
    rw [div_lt_iff₀ hη] at hK2
    rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨K, hKn, ?_⟩
  have hRlim : Tendsto (fun n => ((Rg K n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (tendsto_Rg K hKn))
  filter_upwards [eventually_poly_exp_le 30000 4 (1 - 2 / (K : ℝ)) (1 - η) (by norm_num) (by linarith),
    hRlim.eventually (eventually_ge_atTop (4 * Real.exp 1 * Real.exp K)), eventually_ge_atTop 1]
    with n h1 hR hn
  intro D hD
  refine (errG_Rg_le K n D hKn hn hD ?_).trans h1
  have hpos : (0 : ℝ) < ((Rg K n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [Real.exp_neg, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  exact hR

theorem sqrt_le_of_le_sq {y z : ℝ} (hz : 0 ≤ z) (h : y ≤ z ^ 2) : Real.sqrt y ≤ z :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hz).le

/-- The size conditions needed for the quantitative quadratic variation. -/
theorem eventually_Rg_sizes (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 4 * ((Rg K n + 1 + 2) * Mpar (Rg K n) n) ≤ n := by
  filter_upwards [eventually_poly_exp_le (6 * 4 * 30 * 4) 3 1 0 (by norm_num) (by norm_num),
    eventually_ge_atTop 2] with n h1 hn
  refine ⟨hn, ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv := inv_n_le' n hn1
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  have hR := Rg_le_cpar K n
  have hM := Mpar_Rg_le K n
  have hprod : (((4 * ((Rg K n + 1 + 2) * Mpar (Rg K n) n)) : ℕ) : ℝ)
      ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (30 * ((cpar n : ℝ) + 1) ^ 2)) := by
    push_cast
    have h3 : (Rg K n : ℝ) + 1 + 2 ≤ 4 * ((cpar n : ℝ) + 1) := by linarith
    have h4 : (Mpar (Rg K n) n : ℝ) ≤ 30 * ((cpar n : ℝ) + 1) ^ 2 := by linarith
    gcongr
  simp only [zero_mul, neg_zero, Real.exp_zero] at h1
  have hP : 4 * ((4 * ((cpar n : ℝ) + 1)) * (30 * ((cpar n : ℝ) + 1) ^ 2)) * (1 / n) ≤ 1 := by
    have hpos : 0 ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (30 * ((cpar n : ℝ) + 1) ^ 2)) := by positivity
    calc _ ≤ 4 * ((4 * ((cpar n : ℝ) + 1)) * (30 * ((cpar n : ℝ) + 1) ^ 2)) * (6 * Real.exp (-(cpar n : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv hpos
      _ = 6 * 4 * 30 * 4 * ((cpar n : ℝ) + 1) ^ 3 * Real.exp (-(1 * (cpar n : ℝ))) := by ring_nf
      _ ≤ 1 := h1
  have : (((4 * ((Rg K n + 1 + 2) * Mpar (Rg K n) n)) : ℕ) : ℝ) ≤ n := by
    rw [mul_one_div, div_le_one hN] at hP
    linarith
  exact_mod_cast this

theorem log_n_le_cpar (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ cpar n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  exact (Real.log_le_log hN (by linarith)).trans (log_le_cpar n)

/-- **Quantitative convergence of the quadratic variation**: for `0 < η ≤ 1/2`,
`E|Q - σ²| ≤ e^{-(1/2-η)c}` for all large `n`, uniformly over groups. -/
theorem quad_rate (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G),
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
      ≤ Real.exp (-((1 / 2 - η) * (cpar n : ℕ))) := by
  obtain ⟨K, hK1, hK⟩ := errG_rate η hη
  filter_upwards [eventually_Rg_sizes K, hK,
    eventually_poly_exp_le (6 * 42) 2 1 (1 - η) (by norm_num) (by linarith),
    eventually_poly_le_exp 7 0 (η / 2) (by norm_num) (by linarith)] with n hsz herr hE1 hE2
  intro G _ _ _ e
  obtain ⟨hn2, hsm⟩ := hsz
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  refine (mean_abs_Q_sum e (Rg K n) hn2 hsm).trans ?_
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hinv : 1 / (n : ℝ) ≤ 6 * Real.exp (-(c : ℝ)) := inv_n_le' n hn1
  have hlogn : Real.log n ≤ c := log_n_le_cpar n hn1
  have hM := Mpar_Rg_le K n
  rw [← hcdef] at hM
  -- everything is at most `z = e^{-(1-η)c}`, and `z ≤ x₀²`
  set z := Real.exp (-((1 - η) * (c : ℕ))) with hz
  set x := Real.exp (-((1 / 2 - η / 2) * (c : ℕ))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxz : z = x ^ 2 := by rw [hz, hx, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hall : 42 * ((c : ℝ) + 1) ^ 2 * (1 / n) ≤ z := by
    calc 42 * ((c : ℝ) + 1) ^ 2 * (1 / n) ≤ 42 * ((c : ℝ) + 1) ^ 2 * (6 * Real.exp (-(c : ℝ))) := by gcongr
      _ = 6 * 42 * ((c : ℝ) + 1) ^ 2 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
      _ ≤ z := hE1
  have hc1 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hcc : (c : ℝ) + 1 ≤ ((c : ℝ) + 1) ^ 2 := by nlinarith
  have hi0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have b1 : 1 / (n : ℝ) ≤ z := le_trans (by nlinarith) hall
  have b2 : ((Mpar (Rg K n) n : ℝ) + 3) / n + 10 / n ≤ z := by
    refine le_trans ?_ hall
    rw [← add_div, div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_right _ hi0; linarith
  have b3 : (1 + Real.log n) / n ≤ z := by
    refine le_trans ?_ hall
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_right _ hi0; linarith
  have h1 := herr 1 (by norm_num)
  have h2 := herr 2 (by norm_num)
  have p1 : Real.sqrt (1 / n) ≤ x := sqrt_le_of_le_sq hx0.le (by rw [← hxz]; exact b1)
  have p3 : Real.sqrt ((1 + Real.log n) / n + (3 * errG (Rg K n) n 1 + errG (Rg K n) n 2)) ≤ 3 * x := by
    apply sqrt_le_of_le_sq (by positivity)
    have : (3 * x) ^ 2 = 9 * z := by rw [hxz]; ring
    rw [this]
    have := Real.exp_pos (-((1 - η) * (c : ℕ)))
    linarith
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (1 / 2 - η / 2) * ((c : ℕ) : ℝ) := mul_nonneg (by linarith) hc0
    linarith)
  have hzx : z ≤ x := by rw [hxz]; nlinarith
  set s := Real.exp (η / 2 * (c : ℕ)) with hs
  have hs7 : 7 ≤ s := by simpa using hE2
  have hsx : Real.exp (-((1 / 2 - η) * (c : ℕ))) = s * x := by
    rw [hs, hx, ← Real.exp_add]; ring_nf
  rw [hsx]
  have : 7 * x ≤ s * x := mul_le_mul_of_nonneg_right hs7 hx0.le
  linarith

end CLT
end LevConjecture
