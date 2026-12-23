import LevConjecture.CLT.TwoTime.Asymp
import LevConjecture.CLT.Statement

/-!
# Two-time estimate, part 27: the key hypothesis and the CLT

Parameters: `c = ⌈log(n+1)⌉`, `R = 16c+12`, `M = L = 400(c+1)²`, `Lp = ⌈6(R+7) log(n+1)⌉`,
`T = M + Mpar R' n + 2 + ⌈e^{c/4}⌉`, with `R'` fixed in terms of `ε`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

theorem log_le_cpar (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ cpar n := Nat.le_ceil _

theorem Mpar_le_cpar (R' n : ℕ) : (Mpar R' n : ℝ) ≤ 4 * (2 * (R' : ℝ) + 5) * cpar n + 3 := by
  unfold Mpar
  have hl := log_le_cpar n
  have h0 : 0 ≤ 4 * (2 * (R' : ℝ) + 5) * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hc := Nat.ceil_lt_add_one h0
  push_cast
  have : 4 * (2 * (R' : ℝ) + 5) * Real.log ((n : ℝ) + 1) ≤ 4 * (2 * (R' : ℝ) + 5) * cpar n :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  linarith

/-- The tail-threshold parameter. -/
noncomputable def Tpar (R' n : ℕ) : ℕ := Mp (cpar n) + Mpar R' n + 2 + ⌈Real.exp ((cpar n : ℝ) / 4)⌉₊

/-- The `Lp` parameter. -/
noncomputable def Lppar (n : ℕ) : ℕ := ⌈6 * ((Rp (cpar n) : ℝ) + 7) * Real.log ((n : ℝ) + 1)⌉₊

theorem Tpar_le (R' n : ℕ) :
    (Tpar R' n : ℝ) ≤ (406 + 4 * (2 * (R' : ℝ) + 5)) * ((cpar n : ℝ) + 1) ^ 2
      + Real.exp ((cpar n : ℝ) / 4) := by
  unfold Tpar
  have h1 := Mpar_le_cpar R' n
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos ((cpar n : ℝ) / 4)).le
  have hc : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  push_cast
  simp only [Mp]; push_cast
  nlinarith

theorem exp_le_Tpar (R' n : ℕ) : Real.exp ((cpar n : ℝ) / 4) ≤ Tpar R' n := by
  unfold Tpar
  have := Nat.le_ceil (Real.exp ((cpar n : ℝ) / 4))
  push_cast
  have : (0 : ℝ) ≤ (Mp (cpar n) : ℝ) + Mpar R' n := by positivity
  linarith

theorem Lppar_le (n : ℕ) : (Lppar n : ℝ) ≤ 6 * ((Rp (cpar n) : ℝ) + 7) * cpar n + 1 := by
  unfold Lppar
  have hl := log_le_cpar n
  have h0 : 0 ≤ 6 * ((Rp (cpar n) : ℝ) + 7) * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
  have hc := Nat.ceil_lt_add_one h0
  have : 6 * ((Rp (cpar n) : ℝ) + 7) * Real.log ((n : ℝ) + 1) ≤ 6 * ((Rp (cpar n) : ℝ) + 7) * cpar n :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  linarith

theorem tendsto_GErr : Tendsto (fun n => GErr n (Rp (cpar n)) (Mp (cpar n))) atTop (𝓝 0) := by
  refine tendsto_of_le_poly_exp _ (2 ^ 60) 4 1 one_pos
    (Eventually.of_forall (fun n => GErr_nonneg _ _ _)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_cpar.eventually (eventually_ge_atTop 127)] with n hn hc
  have := GErr_le n hn hc
  simpa using this

theorem tendsto_oErr : Tendsto (fun n => oErr n (Rp (cpar n)) (Mp (cpar n))) atTop (𝓝 0) := by
  refine tendsto_of_le_poly_exp _ (2 ^ 40) 4 1 one_pos
    (Eventually.of_forall (fun n => oErr_nonneg _ _ _)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_cpar.eventually (eventually_ge_atTop 32)] with n hn hc
  have := oErr_le n hn hc
  simpa using this

theorem tendsto_tA (R' : ℕ) :
    Tendsto (fun n : ℕ => (((Mp (cpar n) : ℝ) + 1) * (4 * (Mp (cpar n) : ℝ) + 1)
      + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)) / n) atTop (𝓝 0) := by
  set Q : ℝ := 406 + 4 * (2 * (R' : ℝ) + 5) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine tendsto_of_le_poly_exp _ (6 * (401 * 1601 + 2 * (Q + 1) ^ 2 + 2)) 4 (1 / 2) (by norm_num)
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
  have hT := Tpar_le R' n
  rw [← hcdef, ← hQ] at hT
  have hTn : (0 : ℝ) ≤ Tpar R' n := Nat.cast_nonneg _
  have hinv := inv_n_le' n hn
  rw [← hcdef] at hinv
  have hM : (Mp c : ℝ) = 400 * ((c : ℝ) + 1) ^ 2 := by simp only [Mp]; push_cast; ring
  set A := Q * ((c : ℝ) + 1) ^ 2
  set B := Real.exp ((c : ℝ) / 4)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have hBB : B * B = Real.exp ((c : ℝ) / 2) := by rw [← Real.exp_add]; ring_nf
  have hq4 : ((c : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hp4 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ hc1
  -- numerator bound
  have hnum : ((Mp c : ℝ) + 1) * (4 * (Mp c : ℝ) + 1) + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)
      ≤ (401 * 1601 + 2 * (Q + 1) ^ 2) * ((c : ℝ) + 1) ^ 4 + 2 * Real.exp ((c : ℝ) / 2) := by
    rw [hM]
    have h1 : (400 * ((c : ℝ) + 1) ^ 2 + 1) * (4 * (400 * ((c : ℝ) + 1) ^ 2) + 1)
        ≤ 401 * 1601 * ((c : ℝ) + 1) ^ 4 := by nlinarith
    have h2 : (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1) ≤ (A + B + 1) ^ 2 := by nlinarith
    have h3 : (A + B + 1) ^ 2 ≤ 2 * (A + 1) ^ 2 + 2 * (B * B) := by nlinarith [sq_nonneg (A + 1 - B)]
    have h4 : (A + 1) ^ 2 ≤ (Q + 1) ^ 2 * ((c : ℝ) + 1) ^ 4 := by
      have : A + 1 ≤ (Q + 1) * ((c : ℝ) + 1) ^ 2 := by
        simp only [A]; nlinarith
      have hA0 : 0 ≤ A + 1 := by simp only [A]; positivity
      calc (A + 1) ^ 2 ≤ ((Q + 1) * ((c : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ hA0 this 2
        _ = (Q + 1) ^ 2 * ((c : ℝ) + 1) ^ 4 := by ring
    rw [hBB] at h3
    nlinarith
  have hE1 := Real.exp_pos (-(c : ℝ))
  have hsplit : Real.exp ((c : ℝ) / 2) * Real.exp (-(c : ℝ)) = Real.exp (-(1 / 2 * (c : ℝ))) := by
    rw [← Real.exp_add]; ring_nf
  have hmono : Real.exp (-(c : ℝ)) ≤ Real.exp (-(1 / 2 * (c : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hnumpos : 0 ≤ ((Mp c : ℝ) + 1) * (4 * (Mp c : ℝ) + 1) + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1) := by
    positivity
  calc (((Mp c : ℝ) + 1) * (4 * (Mp c : ℝ) + 1) + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)) / n
      = (((Mp c : ℝ) + 1) * (4 * (Mp c : ℝ) + 1) + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)) * (1 / n) := by ring
    _ ≤ ((401 * 1601 + 2 * (Q + 1) ^ 2) * ((c : ℝ) + 1) ^ 4 + 2 * Real.exp ((c : ℝ) / 2))
          * (6 * Real.exp (-(c : ℝ))) := mul_le_mul hnum hinv (by positivity) (by positivity)
    _ = 6 * (401 * 1601 + 2 * (Q + 1) ^ 2) * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ))
          + 12 * (Real.exp ((c : ℝ) / 2) * Real.exp (-(c : ℝ))) := by ring
    _ ≤ 6 * (401 * 1601 + 2 * (Q + 1) ^ 2) * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 / 2 * (c : ℝ)))
          + 12 * (((c : ℝ) + 1) ^ 4 * Real.exp (-(1 / 2 * (c : ℝ)))) := by
        rw [hsplit]
        have hE2 := Real.exp_pos (-(1 / 2 * (c : ℝ)))
        have : 0 ≤ 6 * (401 * 1601 + 2 * (Q + 1) ^ 2) * ((c : ℝ) + 1) ^ 4 := by positivity
        have g1 := mul_le_mul_of_nonneg_left hmono this
        have g2 : Real.exp (-(1 / 2 * (c : ℝ))) ≤ ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 / 2 * (c : ℝ))) := by
          nlinarith
        linarith
    _ = 6 * (401 * 1601 + 2 * (Q + 1) ^ 2 + 2) * (((cpar n : ℕ) : ℝ) + 1) ^ 4
          * Real.exp (-(1 / 2 * ((cpar n : ℕ) : ℝ))) := by rw [hcdef]; ring

theorem tendsto_tY (R' : ℕ) :
    Tendsto (fun n : ℕ => (((Mp (cpar n) : ℝ) + 1) * ((Mp (cpar n) : ℝ) + 1 + oErr n (Rp (cpar n)) (Mp (cpar n)))
      + 2 ^ 10 * Real.exp 8 * (Mp (cpar n) : ℝ) * (Mp (cpar n) : ℝ) + 1) / (Tpar R' n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_le_poly_exp _ (403 ^ 2 + 2 ^ 10 * 6561 * 160000 + 1) 4 (1 / 4) (by norm_num) ?_ ?_
  · filter_upwards with n
    have := oErr_nonneg n (Rp (cpar n)) (Mp (cpar n))
    positivity
  · filter_upwards [tendsto_oErr.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n ho
    set c := cpar n with hcdef
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
    have hp4 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ hc1
    have hM : (Mp c : ℝ) = 400 * ((c : ℝ) + 1) ^ 2 := by simp only [Mp]; push_cast; ring
    have he8 := exp8_le
    have hTe := exp_le_Tpar R' n
    rw [← hcdef] at hTe
    have hEp := Real.exp_pos ((c : ℝ) / 4)
    have hTpos : (0 : ℝ) < Tpar R' n := lt_of_lt_of_le hEp hTe
    have ho0 := oErr_nonneg n (Rp c) (Mp c)
    have hY : ((Mp c : ℝ) + 1) * ((Mp c : ℝ) + 1 + oErr n (Rp c) (Mp c))
        + 2 ^ 10 * Real.exp 8 * (Mp c : ℝ) * (Mp c : ℝ) + 1
        ≤ (403 ^ 2 + 2 ^ 10 * 6561 * 160000 + 1) * ((c : ℝ) + 1) ^ 4 := by
      rw [hM]
      have hq : ((c : ℝ) + 1) ^ 2 ≥ 1 := one_le_pow₀ hc1
      have h1 : (400 * ((c : ℝ) + 1) ^ 2 + 1) * (400 * ((c : ℝ) + 1) ^ 2 + 1 + oErr n (Rp c) (Mp c))
          ≤ 403 ^ 2 * ((c : ℝ) + 1) ^ 4 := by nlinarith
      have h2 : 2 ^ 10 * Real.exp 8 * (400 * ((c : ℝ) + 1) ^ 2) * (400 * ((c : ℝ) + 1) ^ 2)
          ≤ 2 ^ 10 * 6561 * 160000 * ((c : ℝ) + 1) ^ 4 := by
        have : 0 ≤ (400 * ((c : ℝ) + 1) ^ 2) * (400 * ((c : ℝ) + 1) ^ 2) := by positivity
        nlinarith
      nlinarith
    have hYpos : 0 ≤ ((Mp c : ℝ) + 1) * ((Mp c : ℝ) + 1 + oErr n (Rp c) (Mp c))
        + 2 ^ 10 * Real.exp 8 * (Mp c : ℝ) * (Mp c : ℝ) + 1 := by positivity
    have hinvT : 1 / (Tpar R' n : ℝ) ≤ Real.exp (-(1 / 4 * (c : ℝ))) := by
      rw [div_le_iff₀ hTpos]
      calc (1 : ℝ) = Real.exp (-(1 / 4 * (c : ℝ))) * Real.exp ((c : ℝ) / 4) := by
            rw [← Real.exp_add]; ring_nf; simp
        _ ≤ Real.exp (-(1 / 4 * (c : ℝ))) * Tpar R' n :=
            mul_le_mul_of_nonneg_left hTe (Real.exp_pos _).le
    calc (((Mp c : ℝ) + 1) * ((Mp c : ℝ) + 1 + oErr n (Rp c) (Mp c))
          + 2 ^ 10 * Real.exp 8 * (Mp c : ℝ) * (Mp c : ℝ) + 1) / (Tpar R' n : ℝ)
        = (((Mp c : ℝ) + 1) * ((Mp c : ℝ) + 1 + oErr n (Rp c) (Mp c))
          + 2 ^ 10 * Real.exp 8 * (Mp c : ℝ) * (Mp c : ℝ) + 1) * (1 / (Tpar R' n : ℝ)) := by ring
      _ ≤ (403 ^ 2 + 2 ^ 10 * 6561 * 160000 + 1) * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 / 4 * (c : ℝ))) :=
          mul_le_mul hY hinvT (by positivity) (by positivity)

theorem eventually_sizes :
    ∀ᶠ n : ℕ in atTop, 2 * Mp (cpar n) ≤ n ∧ 4 * ((Rp (cpar n) + 3) * Mp (cpar n)) ≤ n
      ∧ 4 * ((Rp (cpar n) + 7) * (Lppar n + 1)) ≤ n := by
  set P : ℕ → ℝ := fun n => ((2 * Mp (cpar n) + 4 * ((Rp (cpar n) + 3) * Mp (cpar n))
      + 4 * ((Rp (cpar n) + 7) * (Lppar n + 1)) : ℕ) : ℝ) with hP
  have hlim : Tendsto (fun n : ℕ => P n / n) atTop (𝓝 0) := by
    refine tendsto_of_le_poly_exp _ (6 * 10 ^ 7) 4 1 one_pos (Eventually.of_forall (fun n => by positivity)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    set c := cpar n with hcdef
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith
    have hinv := inv_n_le' n hn
    rw [← hcdef] at hinv
    have hL := Lppar_le n
    rw [← hcdef] at hL
    have hPn : P n ≤ 10 ^ 7 * ((c : ℝ) + 1) ^ 4 := by
      simp only [hP, Rp, Mp]
      push_cast
      simp only [Rp] at hL; push_cast at hL
      have hq2 : ((c : ℝ) + 1) ^ 2 ≥ 1 := one_le_pow₀ hc1
      nlinarith [hL, sq_nonneg ((c : ℝ) + 1)]
    have hP0 : 0 ≤ P n := by simp only [hP]; positivity
    calc P n / n = P n * (1 / n) := by ring
      _ ≤ 10 ^ 7 * ((c : ℝ) + 1) ^ 4 * (6 * Real.exp (-(c : ℝ))) := mul_le_mul hPn hinv (by positivity) (by positivity)
      _ = 6 * 10 ^ 7 * (((cpar n : ℕ) : ℝ) + 1) ^ 4 * Real.exp (-(1 * ((cpar n : ℕ) : ℝ))) := by
          rw [hcdef]; ring_nf
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with n hn hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_one hnR] at hn
  simp only [hP] at hn
  have : 2 * Mp (cpar n) + 4 * ((Rp (cpar n) + 3) * Mp (cpar n)) + 4 * ((Rp (cpar n) + 7) * (Lppar n + 1)) < n := by
    exact_mod_cast hn
  omega

/-- **The key hypothesis holds.** -/
theorem key_hyp : KeyHyp := by
  intro ε hε
  -- choose R'
  have hcA := ((tendsto_cA1 1).const_mul 2).add (tendsto_cA1 2)
  rw [mul_zero, add_zero] at hcA
  obtain ⟨R', hR'⟩ := (hcA.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
  -- the bound function
  set B : ℕ → ℝ := fun n =>
    (((Mp (cpar n) : ℝ) + 1) * (4 * (Mp (cpar n) : ℝ) + 1) + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)) / n
    + (GErr n (Rp (cpar n)) (Mp (cpar n)) + oErr n (Rp (cpar n)) (Mp (cpar n))
        + 2 * errG R' n 1 + errG R' n 2)
    + (((Mp (cpar n) : ℝ) + 1) * ((Mp (cpar n) : ℝ) + 1 + oErr n (Rp (cpar n)) (Mp (cpar n)))
      + 2 ^ 10 * Real.exp 8 * (Mp (cpar n) : ℝ) * (Mp (cpar n) : ℝ) + 1) / (Tpar R' n : ℝ) with hB
  have hBlim : Tendsto B atTop (𝓝 (0 + (0 + 0 + 2 * cA1 R' 1 + cA1 R' 2) + 0)) :=
    ((tendsto_tA R').add (((tendsto_GErr.add tendsto_oErr).add ((tendsto_errG R' 1).const_mul 2)).add
      (tendsto_errG R' 2))).add (tendsto_tY R')
  have hev : ∀ᶠ n in atTop, B n < ε := hBlim.eventually (gt_mem_nhds (by linarith))
  have hMpar := (tendsto_Mpar_div R' 0 le_rfl).const_mul (4 * ((R' : ℝ) + 3))
  rw [mul_zero] at hMpar
  have hev2 : ∀ᶠ n : ℕ in atTop, 4 * ((R' : ℝ) + 3) * (((Mpar R' n : ℝ) + 0) / n) < 1 :=
    hMpar.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N0, hN0⟩ := (hev.and (hev2.and (eventually_sizes.and (eventually_ge_atTop 1)))).exists_forall_of_atTop
  refine ⟨N0, fun G _ _ _ hG => ?_⟩
  set n := Fintype.card G with hn
  obtain ⟨hBn, hMn, ⟨h2M, hsm, hnL⟩, hn1⟩ := hN0 n hG
  have e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hn0 : 0 < n := hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n := by
    rw [add_zero, mul_div_assoc', div_lt_one hnR] at hMn
    have : ((4 * ((R' + 1 + 2) * Mpar R' n) : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this.le
  have hkey := keyErr_param (G := G) e hn0 (Mp (cpar n)) (Rp (cpar n)) (Lppar n) R' (Tpar R' n)
    (by unfold Mp; have : 1 ≤ (cpar n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega) (by unfold Tpar; omega) (by unfold Tpar; omega) h2M hsm
    (by simp only [Rp]; omega) (by simp only [Rp]; omega) hnL
    (by unfold Lppar; exact Nat.le_ceil _) hsmall'
  have hBn' : (n : ℝ) * B n ≤ ε * n := by nlinarith
  have hexpand : (n : ℝ) * B n = ((Mp (cpar n) : ℝ) + 1) * (4 * (Mp (cpar n) : ℝ) + 1)
      + (Tpar R' n : ℝ) * ((Tpar R' n : ℝ) + 1)
      + n * (GErr n (Rp (cpar n)) (Mp (cpar n)) + oErr n (Rp (cpar n)) (Mp (cpar n))
        + 2 * errG R' n 1 + errG R' n 2)
      + n * ((((Mp (cpar n) : ℝ) + 1) * ((Mp (cpar n) : ℝ) + 1 + oErr n (Rp (cpar n)) (Mp (cpar n)))
        + 2 ^ 10 * Real.exp 8 * (Mp (cpar n) : ℝ) * (Mp (cpar n) : ℝ) + 1) / (Tpar R' n : ℝ)) := by
    simp only [hB]; field_simp
  rw [hexpand] at hBn'
  linarith

/-- **The central limit theorem for the number of distinct partial sums.** -/
theorem clt (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        ((Ndist (σ : Fin (Fintype.card (Gs j)) → Gs j) : ℝ) - cN (Fintype.card (Gs j)))
          / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 sig2nn) :=
  clt_of_key key_hyp Gs hG

end CLT
end LevConjecture
