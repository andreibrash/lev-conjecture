import LevConjecture.CLT.MartingaleLimit
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Rate, part 1: quantitative bounds for the quadratic variation

* `sig2n_rate`: `|σ_n² - σ²| ≤ 10/n` for `n ≥ 2`.
* `mean_abs_Vc_sum`, `mean_abs_Q_sum`: summing the errors `1/r` over the steps, instead of bounding
  each by its worst case,
  `E|Q - σ²| ≤ √(1/n) + (L_R+3)/n + √((1 + log n)/n + 3 e₁ + e₂) + 10/n`.
* `mean_Vc_ge`: `E V ≥ n σ_n² - (1 + log n) - n (2 e₁ + e₂) - (L_R + 3)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- `e⁻¹ ≤ (1 - 1/n)^(n-1)` for `n ≥ 2`. -/
theorem exp_neg_one_le_qpow (n : ℕ) (hn : 2 ≤ n) : Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  have hm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.one_add_inv_pow_le_exp (n := n - 1)
  rw [hm] at h
  have hne : (n : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hn0 : (n : ℝ) ≠ 0 := by intro h; linarith
  have hq : 1 - 1 / (n : ℝ) = ((1 + ((n : ℝ) - 1)⁻¹))⁻¹ := by
    rw [show (1 : ℝ) + ((n : ℝ) - 1)⁻¹ = n / ((n : ℝ) - 1) by field_simp; ring, inv_div]
    field_simp
  rw [hq, inv_pow, Real.exp_neg]
  have hpos : 0 < (1 + ((n : ℝ) - 1)⁻¹) ^ (n - 1) := by
    apply pow_pos; have : 0 < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith); linarith
  exact inv_anti₀ hpos h

theorem qpow_le_exp_neg_one (n : ℕ) (hn : 1 ≤ n) : (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have := Real.one_sub_div_pow_le_exp_neg (n := n) (t := 1) (by exact_mod_cast hn)
  simpa using this

/-- **`|σ_n² - σ²| ≤ 10/n`.** -/
theorem sig2n_rate (n : ℕ) (hn : 2 ≤ n) : |sig2n n - sig2| ≤ 10 / n := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [sig2n_eq n (by omega)]
  set q := 1 - 1 / (n : ℝ) with hq
  set a := q ^ (n - 1) with ha
  set E := Real.exp (-1) with hE
  have hb : q ^ n = q * a := by rw [ha, ← pow_succ']; congr 1; omega
  rw [hb]
  have hq0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hq1 : 1 / (n : ℝ) ≤ 1 / 2 := by gcongr
  have haE : E ≤ a := exp_neg_one_le_qpow n hn
  have hqa : q * a ≤ E := by rw [← hb]; exact qpow_le_exp_neg_one n (by omega)
  have hE1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.mpr (by norm_num)
  have hE0 : 0 < E := Real.exp_pos _
  have hsig : sig2 = E * (1 - E) - E ^ 2 := by
    unfold sig2
    have : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this, ← hE]; ring
  rw [hsig]
  -- `a - E ≤ a/n ≤ 2/n` and `E - q a ≤ a/n`
  have ha1 : a ≤ 2 * E := by
    have : a * (1 - 1 / (n : ℝ)) ≤ E := by rw [mul_comm]; exact hqa
    nlinarith
  have hd1 : 0 ≤ a - E := by linarith
  have hd1' : a - E ≤ 2 / n := by
    have : a - q * a = a * (1 / n) := by rw [hq]; ring
    have h2 : a * (1 / (n : ℝ)) ≤ 2 * E * (1 / n) := by gcongr
    have : 2 * E * (1 / (n : ℝ)) ≤ 2 / n := by
      rw [show 2 / (n : ℝ) = 2 * 1 * (1 / n) by ring]; gcongr
    nlinarith
  have hd2 : |q * a - E| ≤ 2 / n := by
    rw [abs_le]; constructor
    · have : a - q * a = a * (1 / n) := by rw [hq]; ring
      have h2 : a * (1 / (n : ℝ)) ≤ 2 * E * (1 / n) := by gcongr
      have : 2 * E * (1 / (n : ℝ)) ≤ 2 / n := by
        rw [show 2 / (n : ℝ) = 2 * 1 * (1 / n) by ring]; gcongr
      nlinarith
    · have : 0 ≤ 2 / (n : ℝ) := by positivity
      linarith
  have ha0 : 0 ≤ a := by linarith
  have expand : a * (1 - q * a) - a ^ 2 - (E * (1 - E) - E ^ 2)
      = (a - E) * (1 - q * a) - E * (q * a - E) - (a - E) * (a + E) := by ring
  rw [expand]
  have hqa0 : 0 ≤ q * a := by have : 0 ≤ q := by rw [hq]; linarith
                              positivity
  have h1 : |(a - E) * (1 - q * a)| ≤ 2 / n := by
    rw [abs_mul, abs_of_nonneg hd1, abs_of_nonneg (by linarith)]
    nlinarith
  have h2 : |E * (q * a - E)| ≤ 2 / n := by
    rw [abs_mul, abs_of_pos hE0]
    nlinarith [abs_nonneg (q * a - E)]
  have h3 : |(a - E) * (a + E)| ≤ 3 * (2 / n) := by
    rw [abs_mul, abs_of_nonneg hd1, abs_of_nonneg (by linarith)]
    nlinarith
  calc |(a - E) * (1 - q * a) - E * (q * a - E) - (a - E) * (a + E)|
      ≤ |(a - E) * (1 - q * a)| + |E * (q * a - E)| + |(a - E) * (a + E)| := by
        have := abs_sub (((a - E) * (1 - q * a)) - E * (q * a - E)) ((a - E) * (a + E))
        have := abs_sub ((a - E) * (1 - q * a)) (E * (q * a - E))
        linarith
    _ ≤ 2 / n + 2 / n + 3 * (2 / n) := by linarith
    _ = 10 / n := by ring

/-- `∑_{i<n} 1/(n-i) ≤ 1 + log n`. -/
theorem sum_inv_tail_le (n : ℕ) : ∑ i ∈ range n, 1 / ((n : ℝ) - i) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    unfold harmonic
    push_cast
    exact sum_congr rfl (fun j _ => by rw [one_div])
  have e2 : ∑ i ∈ range n, 1 / ((n : ℝ) - i) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    rw [← sum_range_reflect (fun j => 1 / ((j : ℝ) + 1)) n]
    refine sum_congr rfl (fun i hi => ?_)
    have hin := mem_range.mp hi
    have : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; congr 1; ring
  rw [e2, ← e]; exact h

/-- Mean square deviation of a single `piK`, indexed by the number `i` of earlier steps. -/
theorem mean_sq_piK_dev_i (e : Fin n ≃ G) (R i : ℕ) (hi1 : 1 ≤ i) (hiM : i + Mpar R n + 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, (piK (σ : Fin n → G) (i + 1) - (1 - 1 / (n : ℝ)) ^ i) ^ 2) / Fintype.card (Fin n ≃ G)
      ≤ 1 / ((n : ℝ) - i) + (3 * errG R n 1 + errG R n 2) := by
  set β : Fin n := ⟨i - 1, by omega⟩ with hβ
  have hβv : β.val = i - 1 := rfl
  have hβ1 : β.val + 1 = i := by omega
  have hβ2 : β.val + 2 = i + 1 := by omega
  have hdev := mean_piK_dev e β R (by omega) hsmall
  have hr : (n : ℝ) - β.val - 1 = n - i := by
    have : ((β.val + 1 : ℕ) : ℝ) = i := by exact_mod_cast hβ1
    push_cast at this; linarith
  rw [hβ2, hβ1, hr] at hdev
  linarith

/-- **`V/n` is close to `σ_n²`**, with the errors summed over the steps. -/
theorem mean_abs_Vc_sum (e : Fin n ≃ G) (R : ℕ)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ ((Mpar R n : ℝ) + 3) / n
        + Real.sqrt ((1 + Real.log n) / n + (3 * errG R n 1 + errG R n 2)) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hnpos : 0 < n := by unfold Mpar at hsmall; nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  set E := 3 * errG R n 1 + errG R n 2 with hE
  have hE0 : 0 ≤ E := by
    have := errG_nonneg R n 1; have := errG_nonneg R n 2; rw [hE]; linarith
  set f : ℕ → ℝ := fun i => 1 / ((n : ℝ) - i) + E with hf
  have hf0 : ∀ i ∈ range n, 0 ≤ f i := by
    intro i hi
    have : (i : ℝ) < n := by exact_mod_cast mem_range.mp hi
    have : 0 < (n : ℝ) - i := by linarith
    simp only [hf]; positivity
  set p : ℕ → ℝ := fun i => (1 - 1 / (n : ℝ)) ^ i
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hnpos
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hpt : ∀ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|
      ≤ (∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n := by
    intro σ
    unfold Vc sig2n
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
    have hin := mem_range.mp hi
    rw [← mul_sub, abs_mul]
    have hw := w_nonneg_le n (i + 1)
    have hw2 : |w n (i + 1) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hw.1 hw.2
    calc |w n (i + 1) ^ 2| * |piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) - p i * (1 - p i)|
        ≤ 1 * |piK (σ : Fin n → G) (i + 1) - p i| :=
          mul_le_mul hw2 (abs_var_sub_le _ _ (piK_nonneg _ i hin) (piK_le_one _ i hin) (hp i).1 (hp i).2)
            (abs_nonneg _) zero_le_one
      _ = |piK (σ : Fin n → G) (i + 1) - p i| := one_mul _
  have hidx : ∀ i ∈ range n,
      (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|) / Fintype.card (Fin n ≃ G)
        ≤ Real.sqrt (f i) + if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then 0 else 1 := by
    intro i hi
    have hin := mem_range.mp hi
    split_ifs with hg
    · rw [add_zero]
      refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
      exact mean_sq_piK_dev_i e R i hg.1 hg.2 hsmall
    · have h1 : (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|) / Fintype.card (Fin n ≃ G) ≤ 1 := by
        rw [div_le_one hord]
        calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := sum_le_sum (fun σ _ => by
              have h0 := piK_nonneg (σ : Fin n → G) i hin
              have h1 := piK_le_one (σ : Fin n → G) i hin
              rw [abs_le]; constructor <;> linarith [(hp i).1, (hp i).2])
          _ = Fintype.card (Fin n ≃ G) := by simp
      have := Real.sqrt_nonneg (f i)
      linarith
  -- Cauchy-Schwarz over the steps
  have hCS : ∑ i ∈ range n, Real.sqrt (f i) ≤ n * Real.sqrt ((1 + Real.log n) / n + E) := by
    have h := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => Real.sqrt (f i))
    rw [card_range] at h
    have h2 : ∑ i ∈ range n, Real.sqrt (f i) ^ 2 ≤ n * ((1 + Real.log n) / n + E) := by
      calc ∑ i ∈ range n, Real.sqrt (f i) ^ 2 = ∑ i ∈ range n, f i :=
            sum_congr rfl (fun i hi => Real.sq_sqrt (hf0 i hi))
        _ = ∑ i ∈ range n, 1 / ((n : ℝ) - i) + n * E := by
            simp only [hf]; rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        _ ≤ (1 + Real.log n) + n * E := by linarith [sum_inv_tail_le n]
        _ = n * ((1 + Real.log n) / n + E) := by field_simp
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnpos)
    have hA : 0 ≤ (1 + Real.log n) / n + E := by positivity
    apply le_of_sq_le_sq _ (by positivity)
    calc (∑ i ∈ range n, Real.sqrt (f i)) ^ 2 ≤ n * ∑ i ∈ range n, Real.sqrt (f i) ^ 2 := h
      _ ≤ n * (n * ((1 + Real.log n) / n + E)) := mul_le_mul_of_nonneg_left h2 hn.le
      _ = (n * Real.sqrt ((1 + Real.log n) / n + E)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA]; ring
  calc (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, (∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n)
          / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ i ∈ range n, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n := by
        rw [← sum_div, sum_comm, sum_div, sum_div, sum_div]
        refine sum_congr rfl (fun i _ => by ring)
    _ ≤ (∑ i ∈ range n, (Real.sqrt (f i) + if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then 0 else 1)) / n :=
        div_le_div_of_nonneg_right (sum_le_sum hidx) hn.le
    _ ≤ (n * Real.sqrt ((1 + Real.log n) / n + E) + ((Mpar R n : ℝ) + 3)) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        rw [sum_add_distrib]
        have h2 : ∑ i ∈ range n, (if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then (0 : ℝ) else 1)
            ≤ (Mpar R n : ℝ) + 3 := by
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_bad_range n (Mpar R n)
        linarith
    _ = ((Mpar R n : ℝ) + 3) / n + Real.sqrt ((1 + Real.log n) / n + E) := by field_simp; ring

/-- **The quadratic variation, quantitatively.** -/
theorem mean_abs_Q_sum (e : Fin n ≃ G) (R : ℕ) (hn2 : 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / n) + (((Mpar R n : ℝ) + 3) / n
          + Real.sqrt ((1 + Real.log n) / n + (3 * errG R n 1 + errG R n 2))) + 10 / n := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have h1 := mean_abs_Q_sub_V e
  have h2 := mean_abs_Vc_sum e R hsmall
  have h3 := sig2n_rate n hn2
  have hpt : ∀ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|
      ≤ |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Vc (σ : Fin n → G) - sig2n n| + |sig2n n - sig2| := by
    intro σ
    calc _ ≤ |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Vc (σ : Fin n → G) - sig2| := abs_sub_le _ _ _
      _ ≤ _ := by have := abs_sub_le (Vc (σ : Fin n → G)) (sig2n n) sig2; linarith
  calc _ ≤ (∑ σ : Fin n ≃ G, (|Qv (σ : Fin n → G) - Vc (σ : Fin n → G)|
          + |Vc (σ : Fin n → G) - sig2n n| + |sig2n n - sig2|)) / Fintype.card (Fin n ≃ G) :=
        div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)|) / Fintype.card (Fin n ≃ G)
        + (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
        + |sig2n n - sig2| := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        field_simp
    _ ≤ _ := by linarith

/-- Lower bound for the mean conditional variance of a single step. -/
theorem mean_var_i_ge (e : Fin n ≃ G) (R i : ℕ) (hi1 : 1 ≤ i) (hiM : i + Mpar R n + 2 ≤ n)
    (hn2 : 2 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (1 - 1 / (n : ℝ)) ^ i * (1 - (1 - 1 / (n : ℝ)) ^ i)
        - (1 / ((n : ℝ) - i) + (2 * errG R n 1 + errG R n 2))
      ≤ (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
          / Fintype.card (Fin n ≃ G) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set β : Fin n := ⟨i - 1, by omega⟩ with hβ
  have hβv : β.val = i - 1 := rfl
  have hβ1 : β.val + 1 = i := by omega
  have hβ2 : β.val + 2 = i + 1 := by omega
  have h1 := mean_piK e β R (by omega) hsmall
  have h2 := mean_piK_sq e β R (by omega) hsmall
  have hr : (n : ℝ) - β.val - 1 = n - i := by
    have : ((β.val + 1 : ℕ) : ℝ) = i := by exact_mod_cast hβ1
    push_cast at this; linarith
  rw [hβ2, hβ1] at h1
  rw [hβ2, hβ1, hr] at h2
  have hrpos : (1 : ℝ) ≤ (n : ℝ) - i := by
    have : ((i + Mpar R n + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hiM
    push_cast at this
    have : (0 : ℝ) ≤ Mpar R n := Nat.cast_nonneg _
    linarith
  set r := (n : ℝ) - i
  set p1 := (1 - 1 / (n : ℝ)) ^ i with hp1
  set p2 := (1 - 2 / (n : ℝ)) ^ i with hp2
  have hinv0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hinv1 : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
  have h2n : 2 / (n : ℝ) = 2 * (1 / n) := by ring
  have hp20 : 0 ≤ p2 := pow_nonneg (by linarith) _
  have hp21 : p2 ≤ p1 ^ 2 := by
    rw [hp1, hp2, ← pow_mul, mul_comm i 2, pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    rw [h2n]; nlinarith
  have hp1le : p1 ≤ 1 := pow_le_one₀ (by rw [h2n] at hinv1; linarith) (by linarith)
  have hir : 0 ≤ 1 / r := by positivity
  have hsplit : (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)
      = (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)) / Fintype.card (Fin n ≃ G)
        - (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) ^ 2) / Fintype.card (Fin n ≃ G) := by
    rw [← sub_div, ← sum_sub_distrib]
    congr 1; exact sum_congr rfl (fun σ _ => by ring)
  rw [hsplit]
  have a1 := (abs_le.mp h1).1
  have a2 := (abs_le.mp h2).2
  have hdiv : p1 / r ≤ 1 / r := div_le_div_of_nonneg_right hp1le (by linarith)
  have hp2r : (1 - 1 / r) * p2 ≤ p1 ^ 2 := by nlinarith [mul_nonneg hir hp20]
  nlinarith

/-- **Lower bound for the mean conditional variance**, with the errors summed over the steps. -/
theorem mean_Vc_ge (e : Fin n ≃ G) (R : ℕ) (hn2 : 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    n * sig2n n - (1 + Real.log n) - n * (2 * errG R n 1 + errG R n 2) - ((Mpar R n : ℝ) + 3)
      ≤ n * ((∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G)) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set E := 2 * errG R n 1 + errG R n 2 with hE
  have hE0 : 0 ≤ E := by
    have := errG_nonneg R n 1; have := errG_nonneg R n 2; rw [hE]; linarith
  set p : ℕ → ℝ := fun i => (1 - 1 / (n : ℝ)) ^ i
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact_mod_cast (show 1 ≤ n by omega)
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  set m : ℕ → ℝ := fun i => (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)
    * (1 - piK (σ : Fin n → G) (i + 1))) / Fintype.card (Fin n ≃ G) with hm
  set bad : ℕ → ℝ := fun i => if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then 0 else 1 with hbad
  have hidx : ∀ i ∈ range n, p i * (1 - p i) - (1 / ((n : ℝ) - i) + E) - bad i ≤ m i := by
    intro i hi
    have hin := mem_range.mp hi
    have hr : 0 < (n : ℝ) - i := by
      have : (i : ℝ) < n := by exact_mod_cast hin
      linarith
    simp only [hbad]
    split_ifs with hg
    · have := mean_var_i_ge e R i hg.1 hg.2 hn2 hsmall
      rw [sub_zero]; exact this
    · have h0 : 0 ≤ m i := by
        simp only [hm]
        apply div_nonneg _ hord.le
        exact sum_nonneg (fun σ _ => mul_nonneg (piK_nonneg _ i hin)
          (by linarith [piK_le_one (σ : Fin n → G) i hin]))
      have h1 : p i * (1 - p i) ≤ 1 := by nlinarith [(hp i).1, (hp i).2]
      have h2 : 0 ≤ 1 / ((n : ℝ) - i) := by positivity
      linarith
  have hEV : n * ((∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G))
      = ∑ i ∈ range n, w n (i + 1) ^ 2 * m i := by
    unfold Vc
    rw [← sum_div, sum_comm]
    have : ∀ i ∈ range n, w n (i + 1) ^ 2 * m i = (∑ σ : Fin n ≃ G, w n (i + 1) ^ 2
        * (piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))) / Fintype.card (Fin n ≃ G) := by
      intro i _
      simp only [hm]; rw [← mul_sum, mul_div_assoc]
    rw [sum_congr rfl this, ← sum_div]
    field_simp
  have hs2 : n * sig2n n = ∑ i ∈ range n, w n (i + 1) ^ 2 * (p i * (1 - p i)) := by
    unfold sig2n; rw [mul_div_cancel₀ _ hn.ne']
  rw [hEV, hs2]
  have hterm : ∀ i ∈ range n, w n (i + 1) ^ 2 * (p i * (1 - p i)) - (1 / ((n : ℝ) - i) + E) - bad i
      ≤ w n (i + 1) ^ 2 * m i := by
    intro i hi
    have h := hidx i hi
    have hw := w_nonneg_le n (i + 1)
    have hw0 : 0 ≤ w n (i + 1) ^ 2 := by positivity
    have hw1 : w n (i + 1) ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
    have hr : 0 < (n : ℝ) - i := by
      have : (i : ℝ) < n := by exact_mod_cast mem_range.mp hi
      linarith
    have hb0 : 0 ≤ bad i := by simp only [hbad]; split_ifs <;> norm_num
    have hq : 0 ≤ (1 / ((n : ℝ) - i) + E) + bad i := by positivity
    have h3 := mul_le_mul_of_nonneg_left h hw0
    have h4 := mul_le_mul_of_nonneg_right hw1 hq
    nlinarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hb : ∑ i ∈ range n, bad i ≤ (Mpar R n : ℝ) + 3 := by
    simp only [hbad]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_bad_range n (Mpar R n)
  have hl := sum_inv_tail_le n
  linarith

end CLT
end LevConjecture
