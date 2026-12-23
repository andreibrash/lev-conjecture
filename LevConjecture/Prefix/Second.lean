import LevConjecture.Prefix.Mean

/-!
# Prefix, part 2: the mean of `N_m` to second order

**`second_orderP_thm`.** There is `C` such that for every finite abelian group `G` of order `n` and every
`2 ≤ m ≤ n`, with `τ = (t-1)/(n-1)`, `t = |G[2]|`,
`|E N_m - n(1 - (1-1/n)^m) - τ (m-2)(1-1/n)^(m-3)/n| ≤ C log²(n+1)/n`.
For `m = n` the correction is `τ (n-2)(1-1/n)^(n-3)/n = τ/e + O(1/n)`, as in Theorem 2 of the first paper.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace Prefix

/-- `n(1 - (1-1/n)^m)` as an alternating sum (any `N ≥ m` terms). -/
theorem occ_eq_sumP (n m N : ℕ) (hn : 0 < n) (hN : m ≤ N) :
    (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m)
      = ∑ i ∈ range N, (-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : (1 - 1 / (n : ℝ)) ^ m = ∑ j ∈ range (m + 1), (-1 / (n : ℝ)) ^ j * (m.choose j : ℝ) := by
    rw [show (1 : ℝ) - 1 / n = -1 / n + 1 by ring, add_pow]
    simp
  have hext : ∑ i ∈ range N, (-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i)
      = ∑ i ∈ range m, (-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hN)
    intro i hi hni
    rw [Finset.mem_range] at hi hni
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hext, hb, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
  rw [show (1 : ℝ) - (∑ i ∈ range m, (-1 / (n : ℝ)) ^ (i + 1) * (m.choose (i + 1) : ℝ) + 1)
      = -∑ i ∈ range m, (-1 / (n : ℝ)) ^ (i + 1) * (m.choose (i + 1) : ℝ) by ring]
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_pow, pow_succ, pow_succ]
  field_simp

/-- `Σ_{k<N} (-1)^k C(s,k)/n^k = (1-1/n)^s` for `s < N`. -/
theorem alt_binom (n s N : ℕ) (hn : 0 < n) (hN : s < N) :
    ∑ k ∈ range N, (-1 : ℝ) ^ k * ((s.choose k : ℝ) / (n : ℝ) ^ k) = (1 - 1 / (n : ℝ)) ^ s := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : (1 - 1 / (n : ℝ)) ^ s = ∑ j ∈ range (s + 1), (-1 / (n : ℝ)) ^ j * (s.choose j : ℝ) := by
    rw [show (1 : ℝ) - 1 / n = -1 / n + 1 by ring, add_pow]
    simp
  rw [hb]
  symm
  have hsub : ∑ j ∈ range (s + 1), (-1 / (n : ℝ)) ^ j * (s.choose j : ℝ)
      = ∑ j ∈ range N, (-1 / (n : ℝ)) ^ j * (s.choose j : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hnj
    rw [Finset.mem_range] at hj hnj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hsub]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [div_pow]; field_simp

theorem choose_div_pow_leP (n m i : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    (m.choose (i + 1) : ℝ) / (n : ℝ) ^ i ≤ n / ((i + 1).factorial : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) (i + 1) m
  have hn' : (0 : ℝ) < (n : ℝ) ^ i := by positivity
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ (i + 1) ≤ (n : ℝ) ^ (i + 1) := pow_le_pow_left₀ (by positivity) hmn _
  rw [div_le_iff₀ hn']
  calc (m.choose (i + 1) : ℝ) ≤ (m : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ) := h
    _ ≤ (n : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (by positivity)
    _ = n / ((i + 1).factorial : ℝ) * (n : ℝ) ^ i := by ring

/-- `Σ_{i ∈ [R, N)} c/(i+1)! ≤ 2c/(R+1)!`. -/
theorem fact_tail (c : ℝ) (hc : 0 ≤ c) (R N : ℕ) :
    ∑ i ∈ Ico R N, c / ((i + 1).factorial : ℝ) ≤ 2 * c / ((R + 1).factorial : ℝ) := by
  rcases le_or_gt N R with hNR | hNR
  · rw [Finset.Ico_eq_empty_of_le hNR, Finset.sum_empty]; positivity
  calc ∑ i ∈ Ico R N, c / ((i + 1).factorial : ℝ)
      = ∑ d ∈ range (N - R), c / ((R + d + 1).factorial : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ ∑ d ∈ range (N - R), c / ((R + 1).factorial : ℝ) * ((1 : ℝ) / 2) ^ d := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        have h := factorial_mul_two_pow_le R d
        have h' : ((R + 1).factorial : ℝ) * 2 ^ d ≤ ((R + d + 1).factorial : ℝ) := by
          rw [show R + d + 1 = R + 1 + d by ring]; exact_mod_cast h
        rw [one_div_pow, div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left hc (by positivity) h'
    _ = c / ((R + 1).factorial : ℝ) * ∑ d ∈ range (N - R), ((1 : ℝ) / 2) ^ d := by
        rw [Finset.mul_sum]
    _ ≤ c / ((R + 1).factorial : ℝ) * 2 := by
        have : 0 ≤ c / ((R + 1).factorial : ℝ) := by positivity
        gcongr; exact sum_geometric_two_le _
    _ = 2 * c / ((R + 1).factorial : ℝ) := by ring

/-- Prefix version of `Cr_second_large`. -/
theorem CrP_second_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m)
    (k : ℕ) (hk : k ≤ 2 * Nat.log 2 (Fintype.card G) + 1) :
    |CrP G (Fintype.card G) m (k + 2)
        - (m.choose (k + 2) : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1)
          * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (Fintype.card G : ℝ) ^ (k + 1)|
      ≤ (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
          * Real.log (Fintype.card G + 1) ^ 2) / Fintype.card G := by
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  have hb40 : 40 ≤ b := Nat.le_log_of_pow_le (by norm_num) hlarge
  have hbn : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnb : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hlamb : lam ≤ (b : ℝ) + 1 := by
    have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hnb
    have h2 : lam ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    nlinarith
  set L := ⌈(6 * ((k : ℝ) + 2) + 3) * lam⌉₊ with hLdef
  have hLlo : (6 * ((k : ℝ) + 2) + 3) * lam ≤ L := Nat.le_ceil _
  have hLhi : (L : ℝ) ≤ (6 * ((k : ℝ) + 2) + 3) * lam + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hk' : (k : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast hk
  have hLb : L ≤ (12 * b + 21) * (b + 1) + 1 := by
    have : (L : ℝ) ≤ ((12 * (b : ℝ) + 21) * ((b : ℝ) + 1) + 1) := by
      have h1 : (6 * ((k : ℝ) + 2) + 3) ≤ 12 * (b : ℝ) + 21 := by linarith
      have h2 := mul_le_mul h1 hlamb (by linarith) (by positivity)
      linarith
    exact_mod_cast this
  have H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ n := by
    have hpoly := poly4_le_two_pow b hb40
    have hk2 : k + 2 ≤ 2 * b + 3 := by omega
    calc 3 * ((k + 2) * ((k + 2) * (L + 1)))
        ≤ 3 * ((2 * b + 3) * ((2 * b + 3) * ((12 * b + 21) * (b + 1) + 2))) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul hk2 (Nat.mul_le_mul hk2 (by omega))
      _ ≤ 2 ^ b := hpoly
      _ ≤ n := hbn
  have h := CrP_second G m k L hm hm2 hLlo H2
  refine le_trans h ?_
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc : ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4 ≤ ((k : ℝ) + 3) ^ 3 := by nlinarith
  have hL2 : (L : ℝ) ^ 2 ≤ (6 * (k : ℝ) + 16) ^ 2 * lam ^ 2 := by
    have h1 : (L : ℝ) ≤ (6 * (k : ℝ) + 16) * lam := by nlinarith
    have h0 : (0 : ℝ) ≤ L := by positivity
    calc (L : ℝ) ^ 2 ≤ ((6 * (k : ℝ) + 16) * lam) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by ring
  have hX : (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2
      ≤ ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 * lam ^ 2 := by
    calc (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2
        ≤ ((k : ℝ) + 3) ^ 3 * ((6 * (k : ℝ) + 16) ^ 2 * lam ^ 2) := by
          apply mul_le_mul hc hL2 (by positivity) (by positivity)
      _ = _ := by ring
  rw [show (1 + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) * lam ^ 2) / n
      = 1 / n + ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 * lam ^ 2 / ((k.factorial : ℝ) * n) by
    field_simp]
  have : (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n)
      ≤ ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 * lam ^ 2 / ((k.factorial : ℝ) * n) :=
    div_le_div_of_nonneg_right hX (by positivity)
  linarith

theorem ENP_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) (hm : m ≤ n)
    (hne : Nonempty (Fin n ≃ G)) : 0 ≤ ENP G n m ∧ ENP G n m ≤ m := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  refine ⟨by unfold ENP; positivity, ?_⟩
  unfold ENP
  rw [div_le_iff₀ hpos]
  calc ∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ≤ ∑ _σ : Fin n ≃ G, (m : ℝ) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have : NdistP (σ : Fin n → G) m ≤ m := by
          unfold NdistP
          calc _ ≤ (Tm n m).card := Finset.card_image_le
            _ = m := card_Tm hm
        exact_mod_cast this
    _ = m * Fintype.card (Fin n ≃ G) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
/-- **Second-order mean for the first `m` steps, large `n`.** -/
theorem second_orderP_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (m : ℕ) (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m) :
    |ENP G (Fintype.card G) m
        - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ m)
        - ((tcount G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1)
          * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (Fintype.card G : ℝ)) ^ (m - 3) / Fintype.card G)|
      ≤ 2880010 * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by
  set n := Fintype.card G with hndef
  have hnpos : 0 < n := by omega
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  set b := Nat.log 2 n with hbdef
  have hb40 : 40 ≤ b := Nat.le_log_of_pow_le (by norm_num) hlarge
  have hbn : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnb : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hb2lam : (b : ℝ) ≤ 2 * lam := by
    have h1 : ((2 : ℝ) ^ b) ≤ (n : ℝ) + 1 := by
      have : ((2 ^ b : ℕ) : ℝ) ≤ n := by exact_mod_cast hbn
      push_cast at this; linarith
    have h2 : Real.log ((2 : ℝ) ^ b) ≤ lam := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  set R := 2 * b + 2 with hRdef
  have hRn : R ≤ n := by
    have := poly4_le_two_pow b hb40
    have : 2 * b + 2 ≤ 3 * ((2 * b + 3) * ((2 * b + 3) * ((12 * b + 21) * (b + 1) + 2))) := by
      have h1 : 1 ≤ (2 * b + 3) * ((12 * b + 21) * (b + 1) + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 2 * b + 2 ≤ 3 * ((2 * b + 3) * 1) := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    omega
  have hfR1 : (n : ℝ) * n ≤ ((R + 1).factorial : ℝ) := by
    have h := two_pow_le_factorial_succ (2 * b + 2)
    have h' : n * n ≤ (R + 1).factorial := by
      have : n * n < 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_lt_mul'' hnb hnb
      have e : 2 ^ (b + 1) * 2 ^ (b + 1) = 2 ^ (2 * b + 2) := by rw [← pow_add]; ring_nf
      rw [hRdef]; omega
    exact_mod_cast h'
  have hf2b : (n : ℝ) ≤ ((2 * b).factorial : ℝ) := by
    have h := two_pow_le_factorial_succ (2 * b - 1)
    rw [show 2 * b - 1 + 1 = 2 * b by omega] at h
    have : 2 ^ (b + 1) ≤ 2 ^ (2 * b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show n ≤ (2 * b).factorial by omega)
  have hfRpos : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  -- notation
  set o : ℕ → ℝ := fun i => (m.choose (i + 1) : ℝ) / (n : ℝ) ^ i with ho
  set g : ℕ → ℝ := fun k => ((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1) with hg
  set τ := ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) with hτ
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hτ0 : 0 ≤ τ := by
    rw [hτ]; apply div_nonneg _ hn1R.le
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hn1R]
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hg0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; positivity
  set E : ℕ → ℝ := fun k => CrP G n m (k + 2) - o (k + 1) + τ * g k with hE
  set term : ℕ → ℝ := fun k => ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) with hterm
  have hEb : ∀ k, k ≤ 2 * b + 1 → |E k| ≤ (1 + term k * lam ^ 2) / n := by
    intro k hk
    have := CrP_second_large G hlarge m hm hm2 k hk
    have hk' : τ * g k = ((tcount G : ℝ) - 1) / ((n : ℝ) - 1)
        * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1) := by
      simp only [hτ, hg]; ring
    simp only [hE, ho, hterm]
    rw [hk']
    convert this using 3
  have hterm0 : ∀ k, 0 ≤ term k := fun k => by simp only [hterm]; positivity
  have hS := series_bound (2 * b + 2)
  have hterm_le : ∀ k, k < 2 * b + 2 → term k ≤ 1440000 := by
    intro k hk
    exact le_trans (Finset.single_le_sum (fun j _ => hterm0 j) (Finset.mem_range.mpr hk)) hS
  -- Bonferroni with R
  have hB := bonferroni_paperP G n m hne R (by omega)
  rw [sum_Icc_one_eq_range, show R = (2 * b + 1) + 1 by omega, Finset.sum_range_succ'] at hB
  simp only [zero_add, Nat.sub_self, pow_zero, one_mul] at hB
  rw [CrP_one G n m hm hne] at hB
  have hCk : ∀ k, (-1 : ℝ) ^ (k + 1 + 1 - 1) * CrP G n m (k + 1 + 1)
      = (-1 : ℝ) ^ (k + 1) * o (k + 1) + τ * ((-1 : ℝ) ^ k * g k) + (-1 : ℝ) ^ (k + 1) * E k := by
    intro k
    simp only [hE]
    rw [show k + 1 + 1 - 1 = k + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hCk k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hB
  -- occupancy
  have hocc := occ_eq_sumP n m (n + 1) hnpos (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ (show (2 * b + 1) + 1 ≤ n + 1 by omega), Finset.sum_range_succ'] at hocc
  have ho0 : (-1 : ℝ) ^ 0 * ((m.choose (0 + 1) : ℝ) / (n : ℝ) ^ 0) = m := by simp
  rw [ho0] at hocc
  have hocc' : ∑ i ∈ range (2 * b + 1), (-1 : ℝ) ^ (i + 1) * ((m.choose (i + 1 + 1) : ℝ) / (n : ℝ) ^ (i + 1))
      = ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * o (k + 1) := by simp [ho]
  rw [hocc'] at hocc
  -- the correction as a full alternating sum
  have hcorr : ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n
      = ∑ k ∈ range n, (-1 : ℝ) ^ k * g k := by
    rw [← alt_binom n (m - 3) n hnpos (by omega), mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hg]; rw [pow_succ]; field_simp
  rw [← Finset.sum_range_add_sum_Ico _ (show 2 * b + 1 ≤ n by omega)] at hcorr
  -- bounds
  have hCR : CrP G n m (R + 1) ≤ 2 / n + 1440000 * lam ^ 2 / n := by
    have hEk := hEb (2 * b + 1) le_rfl
    have h1 : CrP G n m (R + 1) = o (2 * b + 2) - τ * g (2 * b + 1) + E (2 * b + 1) := by
      simp only [hE]; rw [show R + 1 = 2 * b + 1 + 2 by omega]; ring
    have h2 : o (2 * b + 2) ≤ 1 / n := by
      simp only [ho]
      refine le_trans (choose_div_pow_leP n m (2 * b + 2) hnpos hm) ?_
      rw [div_le_div_iff₀ hfRpos hN]
      rw [show 2 * b + 2 + 1 = R + 1 by omega]; nlinarith
    have h3 : 0 ≤ τ * g (2 * b + 1) := mul_nonneg hτ0 (hg0 _)
    have h4 : |E (2 * b + 1)| ≤ (1 + 1440000 * lam ^ 2) / n := by
      refine le_trans hEk (div_le_div_of_nonneg_right ?_ hN.le)
      have := hterm_le (2 * b + 1) (by omega)
      have hl : 0 ≤ lam ^ 2 := sq_nonneg _
      nlinarith
    rw [h1]
    have := (abs_le.mp h4).2
    have e : (1 + 1440000 * lam ^ 2) / n = 1 / n + 1440000 * lam ^ 2 / n := by ring
    have e2 : 2 / (n : ℝ) = 1 / n + 1 / n := by ring
    linarith
  have hsumE : |∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * E k| ≤ ((2 * b + 1) + 1440000 * lam ^ 2) / n := by
    calc |∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * E k|
        ≤ ∑ k ∈ range (2 * b + 1), |(-1 : ℝ) ^ (k + 1) * E k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range (2 * b + 1), |E k| := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ k ∈ range (2 * b + 1), (1 + term k * lam ^ 2) / n :=
          Finset.sum_le_sum (fun k hk => hEb k (by have := Finset.mem_range.mp hk; omega))
      _ = ((2 * b + 1 : ℕ) + (∑ k ∈ range (2 * b + 1), term k) * lam ^ 2) / n := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_mul]; simp
      _ ≤ ((2 * b + 1) + 1440000 * lam ^ 2) / n := by
          apply div_le_div_of_nonneg_right _ hN.le
          have hs := series_bound (2 * b + 1)
          have hl : 0 ≤ lam ^ 2 := sq_nonneg _
          push_cast
          nlinarith
  have htail : |∑ i ∈ Ico ((2 * b + 1) + 1) (n + 1), (-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i)|
      ≤ 2 / n := by
    calc _ ≤ ∑ i ∈ Ico ((2 * b + 1) + 1) (n + 1), |(-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Ico ((2 * b + 1) + 1) (n + 1), (m.choose (i + 1) : ℝ) / (n : ℝ) ^ i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ i ∈ Ico ((2 * b + 1) + 1) (n + 1), (n : ℝ) / ((i + 1).factorial : ℝ) :=
          Finset.sum_le_sum (fun i _ => choose_div_pow_leP n m i hnpos hm)
      _ ≤ 2 * n / (((2 * b + 1) + 1 + 1).factorial : ℝ) := fact_tail n hN.le _ _
      _ ≤ 2 / n := by
          rw [show (2 * b + 1) + 1 + 1 = R + 1 by omega, div_le_div_iff₀ hfRpos hN]
          nlinarith
  have hgk : ∀ k, g k ≤ 1 / (k.factorial : ℝ) := by
    intro k
    simp only [hg]
    have hm2n : ((m - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m - 2 ≤ n by omega)
    have hck : ((m - 3).choose k : ℝ) / (n : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) := by
      have h := Nat.choose_le_pow_div (α := ℝ) k (m - 3)
      have hs : ((m - 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m - 3 ≤ n by omega)
      have hpow : ((m - 3 : ℕ) : ℝ) ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hs _
      have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
      rw [div_le_iff₀ hnk]
      calc ((m - 3).choose k : ℝ) ≤ ((m - 3 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := h
        _ ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
        _ = 1 / (k.factorial : ℝ) * (n : ℝ) ^ k := by ring
    calc ((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1)
        = (((m - 2 : ℕ) : ℝ) / n) * (((m - 3).choose k : ℝ) / (n : ℝ) ^ k) := by
          rw [pow_succ]; field_simp
      _ ≤ 1 * (1 / (k.factorial : ℝ)) := by
          apply mul_le_mul _ hck (by positivity) (by norm_num)
          rw [div_le_one hN]; exact hm2n
      _ = 1 / (k.factorial : ℝ) := one_mul _
  have hgtail : |τ * ∑ k ∈ Ico (2 * b + 1) n, (-1 : ℝ) ^ k * g k| ≤ 1 / n := by
    rw [abs_mul, abs_of_nonneg hτ0]
    have hsum : |∑ k ∈ Ico (2 * b + 1) n, (-1 : ℝ) ^ k * g k| ≤ 1 / n := by
      calc _ ≤ ∑ k ∈ Ico (2 * b + 1) n, |(-1 : ℝ) ^ k * g k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Ico (2 * b + 1) n, g k := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hg0 k)]
        _ ≤ ∑ k ∈ Ico (2 * b + 1) n, (1 : ℝ) / (k.factorial : ℝ) := Finset.sum_le_sum (fun k _ => hgk k)
        _ = ∑ i ∈ Ico (2 * b) (n - 1), (1 : ℝ) / ((i + 1).factorial : ℝ) := by
            rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
              show n - (2 * b + 1) = n - 1 - 2 * b by omega]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [show 2 * b + 1 + d = 2 * b + d + 1 by ring]
        _ ≤ 2 * 1 / ((2 * b + 1).factorial : ℝ) := fact_tail 1 zero_le_one _ _
        _ ≤ 1 / n := by
            rw [Nat.factorial_succ]; push_cast
            rw [div_le_div_iff₀ (by positivity) hN]
            have hb1 : (2 : ℝ) ≤ 2 * (b : ℝ) + 1 := by
              have : (40 : ℝ) ≤ b := by exact_mod_cast hb40
              linarith
            nlinarith
    calc τ * |∑ k ∈ Ico (2 * b + 1) n, (-1 : ℝ) ^ k * g k| ≤ 1 * (1 / n) :=
          mul_le_mul hτ1 hsum (abs_nonneg _) (by norm_num)
      _ = 1 / n := one_mul _
  -- combine
  set Bsum := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * o (k + 1) with hBsum
  set Se := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ k * g k with hSe
  set Te := ∑ k ∈ Ico (2 * b + 1) n, (-1 : ℝ) ^ k * g k with hTe
  set SE := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * E k with hSE
  set Tl := ∑ i ∈ Ico ((2 * b + 1) + 1) (n + 1), (-1 : ℝ) ^ i * ((m.choose (i + 1) : ℝ) / (n : ℝ) ^ i) with hTl
  have hkey : ENP G n m - (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m)
        - τ * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n)
      = (ENP G n m - (Bsum + τ * Se + SE + m)) - τ * Te + SE - Tl := by
    rw [hocc, hcorr]; ring
  rw [hkey]
  have hfin : (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / n
      ≤ 2880010 * lam ^ 2 / n := by
    have e : (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / (n : ℝ)
        = (2 + 1440000 * lam ^ 2 + 1 + ((2 * b + 1) + 1440000 * lam ^ 2) + 2) / n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (fin_arith lam (b : ℝ) hlam1 hb2lam) hN.le
  have hB' : |ENP G n m - (Bsum + τ * Se + SE + m)| ≤ CrP G n m (R + 1) := by
    rw [show R + 1 = 2 * b + 1 + 1 + 1 by omega]
    exact hB
  have h1 := abs_sub ((ENP G n m - (Bsum + τ * Se + SE + m)) - τ * Te + SE) Tl
  have h2 := abs_add_le ((ENP G n m - (Bsum + τ * Se + SE + m)) - τ * Te) SE
  have h3 := abs_sub (ENP G n m - (Bsum + τ * Se + SE + m)) (τ * Te)
  calc _ ≤ |ENP G n m - (Bsum + τ * Se + SE + m)| + |τ * Te| + |SE| + |Tl| := by linarith
    _ ≤ (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / n := by
        gcongr
        exact le_trans hB' hCR
    _ ≤ _ := hfin

/-- **Second-order mean for the first `m` steps.** -/
theorem second_orderP_thm :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ),
      2 ≤ m → m ≤ Fintype.card G →
      |ENP G (Fintype.card G) m
          - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ m)
          - ((tcount G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1)
            * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (Fintype.card G : ℝ)) ^ (m - 3) / Fintype.card G)|
        ≤ C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by
  refine ⟨2 ^ 90, ?_⟩
  intro G _ _ _ m hm2 hm
  set n := Fintype.card G with hndef
  have hn2 : 2 ≤ n := le_trans hm2 hm
  have hn1 : 1 ≤ n := by omega
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  by_cases hsmall : n < 2 ^ 40
  · obtain ⟨ht1, ht2⟩ := tcount_bounds G
    have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    set τ := ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) with hτ
    have hτ0 : 0 ≤ τ := by
      rw [hτ]; apply div_nonneg _ hn1R.le
      have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
      linarith
    have hτ1 : τ ≤ 1 := by
      rw [hτ, div_le_one hn1R]
      have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
      linarith
    have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn1
    have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hp0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ m := pow_nonneg hq0 m
    have hp1 : (1 - 1 / (n : ℝ)) ^ m ≤ 1 := pow_le_one₀ hq0 hq1
    have hp0' : 0 ≤ (1 - 1 / (n : ℝ)) ^ (m - 3) := pow_nonneg hq0 _
    have hp1' : (1 - 1 / (n : ℝ)) ^ (m - 3) ≤ 1 := pow_le_one₀ hq0 hq1
    have hmn : ((m - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m - 2 ≤ n by omega)
    have hc0 : 0 ≤ ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n := by positivity
    have hc1 : ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n ≤ 1 := by
      rw [div_le_one hN]
      calc ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) ≤ (n : ℝ) * 1 :=
            mul_le_mul hmn hp1' hp0' hN.le
        _ = n := mul_one _
    have hEN := ENP_bounds G n m hm hne
    have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
    have ho0 : 0 ≤ (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m) := by apply mul_nonneg hN.le; linarith
    have ho1 : (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m) ≤ n := by nlinarith
    have hτc : 0 ≤ τ * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n)
        ∧ τ * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n) ≤ 1 :=
      ⟨mul_nonneg hτ0 hc0, by nlinarith⟩
    have hlhs : |ENP G n m - (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ m)
        - τ * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n)| ≤ n + 1 := by
      rw [abs_le]; constructor <;> linarith [hEN.1, hEN.2]
    have hnC : (n : ℝ) + 1 ≤ 2 ^ 41 := by
      have : (n : ℝ) < 2 ^ 40 := by exact_mod_cast hsmall
      linarith
    refine le_trans hlhs ?_
    rw [le_div_iff₀ hN]
    have hl2 : (1 : ℝ) ≤ lam ^ 2 := by nlinarith
    have : ((n : ℝ) + 1) * n ≤ 2 ^ 41 * 2 ^ 40 := by
      have h40 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsmall.le
      exact mul_le_mul hnC h40 hN.le (by positivity)
    have h90 : (2 : ℝ) ^ 41 * 2 ^ 40 ≤ 2 ^ 90 := by norm_num
    calc ((n : ℝ) + 1) * n ≤ 2 ^ 41 * 2 ^ 40 := this
      _ ≤ 2 ^ 90 := h90
      _ ≤ 2 ^ 90 * lam ^ 2 := le_mul_of_one_le_right (by positivity) hl2
  · push Not at hsmall
    refine le_trans (second_orderP_large G hsmall m hm hm2) ?_
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Prefix
end LevConjecture
