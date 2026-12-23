import LevConjecture.CLT.Rate.GhostRate

/-!
# Rate, part 3: the covariance estimate with a rate

With `c = ⌈log(n+1)⌉`, `|E[N M] - E[M²]| ≤ 9 n e^{-c/5}` for all large `n`, uniformly over groups
(`keyErr_rate`). The parameters are those of `key_hyp`, except that the ghost depth `R' = Rg n`
grows and the tail cut is `T ≈ e^{c/3}`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

/-- The tail cut. -/
noncomputable def Tk (n : ℕ) : ℕ := Mp (cpar n) + Mpar (Rg n) n + 2 + ⌈Real.exp ((cpar n : ℝ) / 3)⌉₊

theorem Tk_ge (n : ℕ) : Real.exp ((cpar n : ℝ) / 3) ≤ Tk n := by
  unfold Tk; push_cast
  have := Nat.le_ceil (Real.exp ((cpar n : ℝ) / 3))
  have : (0 : ℝ) ≤ Mp (cpar n) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ Mpar (Rg n) n := Nat.cast_nonneg _
  linarith

theorem Tk_le (n : ℕ) : (Tk n : ℝ) + 1 ≤ 430 * ((cpar n : ℝ) + 1) ^ 2 + Real.exp ((cpar n : ℝ) / 3) := by
  unfold Tk Mp; push_cast
  have h1 := Mpar_Rg_le n
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos ((cpar n : ℝ) / 3)).le
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  nlinarith

theorem sq_split (T P E : ℝ) (hT : 0 ≤ T) (hP : 0 ≤ P) (hE : 0 ≤ E) (h : T + 1 ≤ P + E) :
    T * (T + 1) ≤ 2 * P ^ 2 + 2 * E ^ 2 := by
  have h1 : T * (T + 1) ≤ (T + 1) ^ 2 := by nlinarith
  have h2 : (T + 1) ^ 2 ≤ (P + E) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  nlinarith [sq_nonneg (P - E)]

set_option maxHeartbeats 1600000 in
/-- **The covariance estimate with a rate.** -/
theorem keyErr_rate : ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G), |keyErr G n| ≤ 9 * n * Real.exp (-((1 / 5 : ℝ) * (cpar n : ℕ))) := by
  filter_upwards [eventually_sizes, eventually_Rg_sizes, errG_rate, eventually_ge_atTop 1,
    tendsto_cpar.eventually (eventually_ge_atTop 127),
    eventually_poly_exp_le (6 * 804005) 4 1 (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le (12 * 430 ^ 2 * 2) 4 1 (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le (12 * 2) 0 (1 / 3) (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le (2 ^ 60) 4 1 (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le (2 ^ 40) 4 1 (1 / 5) (by norm_num) (by norm_num),
    eventually_poly_exp_le (2 ^ 40) 4 1 0 (by norm_num) (by norm_num),
    eventually_poly_exp_le (2000000000000) 4 (1 / 3) (1 / 5) (by norm_num) (by norm_num)]
    with n hsz hRsz herr hn1 hc127 hA hB1 hB2 hG hO hO1 hY
  intro G _ _ _ e
  obtain ⟨h2M, hsm, hnL⟩ := hsz
  obtain ⟨hn2, hsmall'⟩ := hRsz
  have hT1 : Mp (cpar n) + 2 ≤ Tk n := by unfold Tk; omega
  have hT2 : Mpar (Rg n) n + 2 ≤ Tk n := by unfold Tk; omega
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv : 1 / (n : ℝ) ≤ 6 * Real.exp (-(c : ℝ)) := inv_n_le' n hn1
  have hkey := keyErr_param (G := G) e hn1 (Mp c) (Rp c) (Lppar n) (Rg n) (Tk n)
    (by unfold Mp; have : 1 ≤ (c + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega) hT1 hT2 h2M hsm
    (by simp only [Rp]; omega) (by simp only [Rp]; omega) hnL
    (by unfold Lppar; exact Nat.le_ceil _) hsmall'
  refine hkey.trans ?_
  set x := Real.exp (-((1 / 5 : ℝ) * (c : ℕ))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  set M : ℝ := (Mp c : ℝ) with hMdef
  have hM : M = 400 * ((c : ℝ) + 1) ^ 2 := by rw [hMdef]; unfold Mp; push_cast; ring
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set T : ℝ := (Tk n : ℝ) with hTdef
  have hTe : Real.exp ((c : ℝ) / 3) ≤ T := Tk_ge n
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTle : T + 1 ≤ 430 * ((c : ℝ) + 1) ^ 2 + Real.exp ((c : ℝ) / 3) := Tk_le n
  have hGE := GErr_le n hn1 hc127
  have hOE := oErr_le n hn1 (by omega)
  have hG0 := GErr_nonneg n (Rp c) (Mp c)
  have hO0 := oErr_nonneg n (Rp c) (Mp c)
  push_cast at hA hB1 hB2 hG hO hO1 hY hGE hOE
  -- (a) `(M+1)(4M+1) ≤ n x`
  have pa : (M + 1) * (4 * M + 1) ≤ n * x := by
    have h1 : (M + 1) * (4 * M + 1) ≤ 804005 * ((c : ℝ) + 1) ^ 4 := by
      rw [hM]; have : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have h2 : 804005 * ((c : ℝ) + 1) ^ 4 * (1 / n) ≤ x := by
      calc _ ≤ 804005 * ((c : ℝ) + 1) ^ 4 * (6 * Real.exp (-(c : ℝ))) := by gcongr
        _ = 6 * 804005 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
        _ ≤ x := hA
    have : (M + 1) * (4 * M + 1) * (1 / n) ≤ x :=
      le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
    rw [mul_one_div, div_le_iff₀ hN] at this; linarith
  -- (b) `T(T+1) ≤ 2 n x`
  have pb : T * (T + 1) ≤ 2 * (n * x) := by
    have hE3 : Real.exp ((c : ℝ) / 3) ^ 2 * Real.exp (-(c : ℝ)) = Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have h1 : T * (T + 1) ≤ 2 * (430 * ((c : ℝ) + 1) ^ 2) ^ 2 + 2 * Real.exp ((c : ℝ) / 3) ^ 2 :=
      sq_split T _ _ hTpos.le (by positivity) (Real.exp_pos _).le hTle
    have h2 : (2 * (430 * ((c : ℝ) + 1) ^ 2) ^ 2 + 2 * Real.exp ((c : ℝ) / 3) ^ 2) * (1 / n) ≤ 2 * x := by
      have hpos : 0 ≤ 2 * (430 * ((c : ℝ) + 1) ^ 2) ^ 2 + 2 * Real.exp ((c : ℝ) / 3) ^ 2 := by positivity
      calc _ ≤ (2 * (430 * ((c : ℝ) + 1) ^ 2) ^ 2 + 2 * Real.exp ((c : ℝ) / 3) ^ 2) * (6 * Real.exp (-(c : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv hpos
        _ = 12 * 430 ^ 2 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ)))
            + 12 * (Real.exp ((c : ℝ) / 3) ^ 2 * Real.exp (-(c : ℝ))) := by ring_nf
        _ = 12 * 430 ^ 2 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ)))
            + 12 * Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) := by rw [hE3]
        _ ≤ x + x := by
            have : 12 * 430 ^ 2 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ)))
                ≤ 12 * 430 ^ 2 * 2 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by
              have : 0 ≤ ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by positivity
              nlinarith
            have h3 : 12 * Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) ≤ 12 * 2 * Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) := by
              have := Real.exp_pos (-((1 / 3 : ℝ) * (c : ℝ))); linarith
            simp only [pow_zero, mul_one] at hB2
            linarith
        _ = 2 * x := by ring
    have : T * (T + 1) * (1 / n) ≤ 2 * x := le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
    rw [mul_one_div, div_le_iff₀ hN] at this; linarith
  -- (c) GErr, oErr
  have pG : GErr n (Rp c) (Mp c) ≤ x := by
    refine hGE.trans ?_
    calc (2 : ℝ) ^ 60 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ))
        = 2 ^ 60 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
      _ ≤ x := hG
  have pO : oErr n (Rp c) (Mp c) ≤ x := by
    refine hOE.trans ?_
    calc (2 : ℝ) ^ 40 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ))
        = 2 ^ 40 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
      _ ≤ x := hO
  have pO1 : oErr n (Rp c) (Mp c) ≤ 1 := by
    refine hOE.trans ?_
    calc (2 : ℝ) ^ 40 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(c : ℝ))
        = 2 ^ 40 * ((c : ℝ) + 1) ^ 4 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
      _ ≤ Real.exp (-(0 * (c : ℝ))) := hO1
      _ = 1 := by simp
  -- (d) ghosts
  have hx2 : Real.exp (-((2 / 5 : ℝ) * (c : ℕ))) ≤ x := Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have pE : 2 * errG (Rg n) n 1 + errG (Rg n) n 2 ≤ 3 * x := by
    have h1 := herr 1 (by norm_num)
    have h2 := herr 2 (by norm_num)
    linarith
  -- (e) the `1/T` term
  have pY : ((M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) + 2 ^ 10 * Real.exp 8 * M * M + 1) / T ≤ x := by
    have he8 := exp8_le
    have h1 : (M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) + 2 ^ 10 * Real.exp 8 * M * M + 1
        ≤ 2000000000000 * ((c : ℝ) + 1) ^ 4 := by
      have hc1 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hMM : M * M ≤ 160000 * ((c : ℝ) + 1) ^ 4 := by rw [hM]; nlinarith
      have hA1 : (M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) ≤ (M + 1) * (M + 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hA2 : (M + 1) * (M + 2) ≤ 6 * 160000 * ((c : ℝ) + 1) ^ 4 := by rw [hM]; nlinarith
      have hA3 : 2 ^ 10 * Real.exp 8 * M * M ≤ 2 ^ 10 * 6561 * (160000 * ((c : ℝ) + 1) ^ 4) := by
        have : 2 ^ 10 * Real.exp 8 * M * M = 2 ^ 10 * Real.exp 8 * (M * M) := by ring
        rw [this]; gcongr
      have hc4 : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h2 : 2000000000000 * ((c : ℝ) + 1) ^ 4 / T ≤ x := by
      rw [div_le_iff₀ hTpos]
      have hE : 2000000000000 * ((c : ℝ) + 1) ^ 4 * Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) ≤ x := hY
      have hEE : Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) * Real.exp ((c : ℝ) / 3) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have hpos : 0 ≤ 2000000000000 * ((c : ℝ) + 1) ^ 4 := by positivity
      calc 2000000000000 * ((c : ℝ) + 1) ^ 4
          = 2000000000000 * ((c : ℝ) + 1) ^ 4 * Real.exp (-((1 / 3 : ℝ) * (c : ℝ))) * Real.exp ((c : ℝ) / 3) := by
            rw [mul_assoc _ (Real.exp _), hEE, mul_one]
        _ ≤ x * T := mul_le_mul hE hTe (Real.exp_pos _).le hx0.le
    exact le_trans (div_le_div_of_nonneg_right h1 hTpos.le) h2
  -- assemble
  have hfinal : (n : ℝ) * (GErr n (Rp c) (Mp c) + oErr n (Rp c) (Mp c) + 2 * errG (Rg n) n 1 + errG (Rg n) n 2)
      ≤ n * (5 * x) := by
    apply mul_le_mul_of_nonneg_left _ hN.le; linarith
  have hfinal2 : (n : ℝ) * (((M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) + 2 ^ 10 * Real.exp 8 * M * M + 1) / T)
      ≤ n * x := mul_le_mul_of_nonneg_left pY hN.le
  have e5 : (n : ℝ) * (5 * x) = 5 * (n * x) := by ring
  have e9 : 9 * (n : ℝ) * x = 9 * (n * x) := by ring
  rw [e9]
  linarith

end CLT
end LevConjecture
