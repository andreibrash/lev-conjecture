import LevConjecture.CLT.Rate.GhostRate

/-!
# Rate, part 3: the covariance estimate with a rate

With `c = ⌈log(n+1)⌉`, `|E[N M] - E[M²]| ≤ e^{ηc}` for every `η > 0` and all large `n`, uniformly
over groups (`keyErr_rate`). The parameters are those of `key_hyp`, except that the ghost depth
`R' = Rg K n` grows and the tail cut `T` is only a power of `c`; the errors `Y/r` are summed over
the steps (`keyErr_param_sum`), which costs a factor `log n` instead of a power of `n`.
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- **Parametric bound on the key error**, with the errors `Y/r` summed over the steps. -/
theorem keyErr_param_sum (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp R' T : ℕ) (hM : 2 ≤ M)
    (hT1 : M + 2 ≤ T) (hT2 : Mpar R' n + 2 ≤ T) (h2M : 2 * M ≤ n)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2) (hR6 : 6 ≤ R)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp)
    (hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n) :
    |keyErr G n| ≤ (M + 1) * (4 * M + 1) + T * (T + 1)
      + n * (GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2)
      + ((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) * (1 + Real.log n) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set X := GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2 with hX
  set Y := (M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1 with hY
  have hX0 : 0 ≤ X := by
    have := GErr_nonneg n R M; have := oErr_nonneg n R M
    have := errG_nonneg R' n 1; have := errG_nonneg R' n 2; rw [hX]; linarith
  have hY0 : 0 ≤ Y := by have := oErr_nonneg n R M; rw [hY]; positivity
  have hTn : 0 < T := by omega
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hTn
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set s1 : ℕ → ℝ := fun i => if i ≤ M then 4 * (M : ℝ) + 1 else 0
  set s2 : ℕ → ℝ := fun i => if n < i + T then (T : ℝ) + 1 else 0
  have hb : ∀ i ∈ range n, |Theta G n i| ≤ s1 i + s2 i + (X + Y * (1 / ((n : ℝ) - i))) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hs1 : 0 ≤ s1 i := by simp only [s1]; split_ifs <;> positivity
    have hs2 : 0 ≤ s2 i := by simp only [s2]; split_ifs <;> positivity
    have hri : 0 < (n : ℝ) - i := by
      have : (i : ℝ) < n := by exact_mod_cast hi'
      linarith
    have hYT : 0 ≤ Y * (1 / ((n : ℝ) - i)) := by positivity
    by_cases hsm' : i ≤ M
    · have h := Theta_small e i hi'
      have hiR : (i : ℝ) ≤ M := by exact_mod_cast hsm'
      have hnm : (n : ℝ) - i ≥ n / 2 := by
        have : (2 : ℝ) * M ≤ n := by exact_mod_cast h2M
        linarith
      have hpos : (0 : ℝ) < (n : ℝ) - i := by linarith
      have hfrac : 2 * n * ((i : ℝ) / ((n : ℝ) - i)) ≤ 4 * M := by
        rw [mul_div_assoc', div_le_iff₀ hpos]
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith
      have : s1 i = 4 * (M : ℝ) + 1 := by simp only [s1]; rw [if_pos hsm']
      linarith
    · by_cases htl : n < i + T
      · have h := Theta_tail e i hi'
        have : s2 i = (T : ℝ) + 1 := by simp only [s2]; rw [if_pos htl]
        have : (n : ℝ) - i ≤ T := by
          have : n ≤ i + T := htl.le
          have : (n : ℝ) ≤ i + T := by exact_mod_cast this
          linarith
        linarith
      · have h := Theta_mid (G := G) e hn0 M R Lp R' hM i hi' (by omega) (by omega) hsm h7 hR6 hn hLp
          (by omega) hsmall'
        rw [← hX, ← hY] at h
        have e1 : Y * (1 / ((n : ℝ) - i)) = Y / ((n : ℝ) - i) := by rw [mul_one_div]
        rw [e1]
        linarith
  refine (abs_keyErr_le e).trans ((sum_le_sum hb).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have c1 : ∑ i ∈ range n, s1 i ≤ (M + 1) * (4 * M + 1) := by
    simp only [s1]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((range n).filter (fun i => i ≤ M)).card ≤ M + 1 := by
      calc _ ≤ (range (M + 1)).card := card_le_card (fun i hi => by
              rw [mem_filter] at hi; rw [mem_range]; omega)
        _ = M + 1 := card_range _
    exact_mod_cast this
  have c2 : ∑ i ∈ range n, s2 i ≤ T * (T + 1) := by
    simp only [s2]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((range n).filter (fun i => n < i + T)).card ≤ T := by
      have hinj : Set.InjOn (fun i => n - 1 - i) ((range n).filter (fun i => n < i + T)) := by
        intro a ha b hb h
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb h
        omega
      have := card_le_card_of_injOn _ (fun i hi => by
        rw [mem_coe, mem_filter, mem_range] at hi
        show n - 1 - i ∈ range T
        rw [mem_range]; omega) hinj
      simpa using this
    exact_mod_cast this
  have c3 := mul_le_mul_of_nonneg_left (sum_inv_tail_le n) hY0
  linarith

end

/-- The tail cut. -/
noncomputable def Tk (K n : ℕ) : ℕ := Mp (cpar n) + Mpar (Rg K n) n + 2

theorem Tk_le (K n : ℕ) : (Tk K n : ℝ) + 1 ≤ 433 * ((cpar n : ℝ) + 1) ^ 2 := by
  unfold Tk Mp; push_cast
  have h1 := Mpar_Rg_le K n
  have hc0 : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
  have hc1 : (1 : ℝ) ≤ ((cpar n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  linarith

/-- `n ≤ e^c`. -/
theorem n_le_exp_cpar (n : ℕ) : (n : ℝ) ≤ Real.exp (cpar n) := by
  linarith [n1_le_exp_cpar n]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
/-- **The covariance estimate with a rate.** -/
theorem keyErr_rate (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [AddCommGroup G]
    [Fintype G] [DecidableEq G] (e : Fin n ≃ G), |keyErr G n| ≤ Real.exp (η * (cpar n : ℕ)) := by
  obtain ⟨K, hK1, hK⟩ := errG_rate (η / 2) (by linarith)
  filter_upwards [eventually_sizes, eventually_Rg_sizes K, hK, eventually_ge_atTop 1,
    tendsto_cpar.eventually (eventually_ge_atTop 127),
    eventually_poly_exp_le (2 ^ 40) 4 1 0 (by norm_num) (by norm_num),
    eventually_poly_le_exp (2 ^ 63) 5 (η / 2) (by norm_num) (by linarith)]
    with n hsz hRsz herr hn1 hc127 hO1 hP
  intro G _ _ _ e
  obtain ⟨h2M, hsm, hnL⟩ := hsz
  obtain ⟨hn2, hsmall'⟩ := hRsz
  have hT1 : Mp (cpar n) + 2 ≤ Tk K n := by unfold Tk; omega
  have hT2 : Mpar (Rg K n) n + 2 ≤ Tk K n := by unfold Tk; omega
  have hTle := Tk_le K n
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnc : (n : ℝ) ≤ Real.exp (c : ℝ) := n_le_exp_cpar n
  have hlogn : Real.log n ≤ c := log_n_le_cpar n hn1
  have hkey := keyErr_param_sum (G := G) e hn1 (Mp c) (Rp c) (Lppar n) (Rg K n) (Tk K n)
    (by unfold Mp; have : 1 ≤ (c + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega) hT1 hT2 h2M hsm
    (by simp only [Rp]; omega) (by simp only [Rp]; omega) hnL
    (by unfold Lppar; exact Nat.le_ceil _) hsmall'
  refine hkey.trans ?_
  set M : ℝ := (Mp c : ℝ) with hMdef
  set a : ℝ := (c : ℝ) + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have hM : M = 400 * a ^ 2 := by rw [hMdef]; unfold Mp; push_cast; ring
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set T : ℝ := (Tk K n : ℝ) with hTdef
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hGE := GErr_le n hn1 hc127
  have hOE := oErr_le n hn1 (by omega)
  have hO0 := oErr_nonneg n (Rp c) (Mp c)
  push_cast at hO1 hP hGE hOE
  have hEc : Real.exp (c : ℝ) * Real.exp (-(c : ℝ)) = 1 := by rw [← Real.exp_add]; simp
  have a2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
  have a4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
  have a24 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have a45 : a ^ 4 ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
  have e24 : a ^ 2 * a ^ 2 = a ^ 4 := by ring
  -- (a), (b) the two ends
  have pa : (M + 1) * (4 * M + 1) ≤ 2 ^ 20 * a ^ 4 := by rw [hM]; nlinarith
  have pb : T * (T + 1) ≤ 2 ^ 18 * a ^ 4 := by
    have h1 : T * (T + 1) ≤ (433 * a ^ 2) * (433 * a ^ 2) :=
      mul_le_mul (by linarith) hTle (by linarith) (by positivity)
    nlinarith
  -- (c) `GErr`, `oErr`
  have hnE : (n : ℝ) * Real.exp (-(c : ℝ)) ≤ 1 := by
    calc (n : ℝ) * Real.exp (-(c : ℝ)) ≤ Real.exp (c : ℝ) * Real.exp (-(c : ℝ)) := by gcongr
      _ = 1 := hEc
  have pG : (n : ℝ) * GErr n (Rp c) (Mp c) ≤ 2 ^ 60 * a ^ 4 := by
    calc (n : ℝ) * GErr n (Rp c) (Mp c) ≤ n * (2 ^ 60 * a ^ 4 * Real.exp (-(c : ℝ))) := by gcongr
      _ = 2 ^ 60 * a ^ 4 * (n * Real.exp (-(c : ℝ))) := by ring
      _ ≤ 2 ^ 60 * a ^ 4 * 1 := by gcongr
      _ = _ := mul_one _
  have pO : (n : ℝ) * oErr n (Rp c) (Mp c) ≤ 2 ^ 40 * a ^ 4 := by
    calc (n : ℝ) * oErr n (Rp c) (Mp c) ≤ n * (2 ^ 40 * a ^ 4 * Real.exp (-(c : ℝ))) := by gcongr
      _ = 2 ^ 40 * a ^ 4 * (n * Real.exp (-(c : ℝ))) := by ring
      _ ≤ 2 ^ 40 * a ^ 4 * 1 := by gcongr
      _ = _ := mul_one _
  have pO1 : oErr n (Rp c) (Mp c) ≤ 1 := by
    refine hOE.trans ?_
    calc (2 : ℝ) ^ 40 * a ^ 4 * Real.exp (-(c : ℝ)) = 2 ^ 40 * a ^ 4 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
      _ ≤ Real.exp (-(0 * (c : ℝ))) := hO1
      _ = 1 := by simp
  -- (d) ghosts
  set s := Real.exp (η / 2 * (c : ℝ)) with hs
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have pE : (n : ℝ) * (2 * errG (Rg K n) n 1 + errG (Rg K n) n 2) ≤ 3 * s := by
    have h1 := herr 1 (by norm_num)
    have h2 := herr 2 (by norm_num)
    have h3 : 2 * errG (Rg K n) n 1 + errG (Rg K n) n 2 ≤ 3 * Real.exp (-((1 - η / 2) * (c : ℝ))) := by linarith
    calc _ ≤ Real.exp (c : ℝ) * (3 * Real.exp (-((1 - η / 2) * (c : ℝ)))) :=
          mul_le_mul hnc h3 (by
            have := errG_nonneg (Rg K n) n 1; have := errG_nonneg (Rg K n) n 2; linarith) (Real.exp_pos _).le
      _ = 3 * s := by rw [mul_left_comm, ← Real.exp_add, hs]; ring_nf
  -- (e) the summed `Y/r` term
  have pY : ((M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) + 2 ^ 10 * Real.exp 8 * M * M + 1) * (1 + Real.log n)
      ≤ 2 ^ 41 * a ^ 5 := by
    have he8 := exp8_le
    have h1 : (M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) + 2 ^ 10 * Real.exp 8 * M * M + 1
        ≤ 2 ^ 41 * a ^ 4 := by
      have hMM : M * M ≤ 160000 * a ^ 4 := by rw [hM]; nlinarith
      have hA1 : (M + 1) * (M + 1 + oErr n (Rp c) (Mp c)) ≤ (M + 1) * (M + 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hA2 : (M + 1) * (M + 2) ≤ 6 * 160000 * a ^ 4 := by rw [hM]; nlinarith
      have hA3 : 2 ^ 10 * Real.exp 8 * M * M ≤ 2 ^ 10 * 6561 * (160000 * a ^ 4) := by
        have : 2 ^ 10 * Real.exp 8 * M * M = 2 ^ 10 * Real.exp 8 * (M * M) := by ring
        rw [this]; gcongr
      linarith
    have hl0 : 0 ≤ 1 + Real.log n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn1); linarith
    calc _ ≤ (2 ^ 41 * a ^ 4) * a := mul_le_mul h1 (by rw [ha]; linarith) hl0 (by positivity)
      _ = _ := by ring
  -- assemble
  have hss : Real.exp (η * (c : ℝ)) = s * s := by rw [hs, ← Real.exp_add]; ring_nf
  have hexp : (n : ℝ) * (GErr n (Rp c) (Mp c) + oErr n (Rp c) (Mp c) + 2 * errG (Rg K n) n 1 + errG (Rg K n) n 2)
      = n * GErr n (Rp c) (Mp c) + n * oErr n (Rp c) (Mp c)
        + n * (2 * errG (Rg K n) n 1 + errG (Rg K n) n 2) := by ring
  rw [hexp, hss]
  have hP' : 2 ^ 63 * a ^ 5 ≤ s := hP
  have a5 : 1 ≤ a ^ 5 := one_le_pow₀ ha1
  have hsum : 2 ^ 20 * a ^ 4 + 2 ^ 18 * a ^ 4 + 2 ^ 60 * a ^ 4 + 2 ^ 40 * a ^ 4 + 2 ^ 41 * a ^ 5 ≤ s := by
    linarith
  have hs4 : 4 ≤ s := by linarith
  nlinarith

end CLT
end LevConjecture
