import LevConjecture.CLT.MartingaleLimit

/-!
# Rate, part 1: quantitative bounds for the quadratic variation

* `sig2n_rate`: `|σ_n² - σ²| ≤ 10/n` for `n ≥ 2`.
* `mean_abs_Vc_T`, `mean_abs_Q_T`: the bounds of `mean_abs_Vc`, `mean_abs_Q` with a free threshold
  `T ≥ L_R` in place of `L_R`:
  `E|Q - σ²| ≤ √(1/n) + (T+3)/n + √(1/T + 3 e₁ + e₂) + 10/n`.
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

/-- Mean deviation of a single `piK`, with a free threshold `T ≥ L_R`. -/
theorem mean_abs_piK_dev_T (e : Fin n ≃ G) (R T i : ℕ) (hT : Mpar R n ≤ T) (hi1 : 1 ≤ i) (hiT : i + T + 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - (1 - 1 / (n : ℝ)) ^ i|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / (T : ℝ) + 3 * errG R n 1 + errG R n 2) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  set β : Fin n := ⟨i - 1, by omega⟩
  have hβ1 : β.val + 1 = i := by simp [β]; omega
  have hβ2 : β.val + 2 = i + 1 := by simp [β]; omega
  have hdev := mean_piK_dev e β R (by simp [β]; omega) hsmall
  rw [hβ2, hβ1] at hdev
  refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt (hdev.trans ?_))
  have hM : 0 < Mpar R n := by unfold Mpar; omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hr : (T : ℝ) ≤ (n : ℝ) - β.val - 1 := by
    have : T + β.val + 1 ≤ n := by simp [β]; omega
    have : ((T + β.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have : 1 / ((n : ℝ) - β.val - 1) ≤ 1 / (T : ℝ) := one_div_le_one_div_of_le hT0 hr
  linarith

/-- **`V/n` is close to `σ_n²`**, with a free threshold `T ≥ L_R`. -/
theorem mean_abs_Vc_T (e : Fin n ≃ G) (R T : ℕ) (hT : Mpar R n ≤ T)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ ((T : ℝ) + 3) / n + Real.sqrt (1 / (T : ℝ) + 3 * errG R n 1 + errG R n 2) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hnpos : 0 < n := by unfold Mpar at hsmall; nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  set s := Real.sqrt (1 / (T : ℝ) + 3 * errG R n 1 + errG R n 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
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
        ≤ if 1 ≤ i ∧ i + T + 2 ≤ n then s else 1 := by
    intro i hi
    have hin := mem_range.mp hi
    split_ifs with hg
    · exact mean_abs_piK_dev_T e R T i hT hg.1 hg.2 hsmall
    · rw [div_le_one hord]
      calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := sum_le_sum (fun σ _ => by
            have h0 := piK_nonneg (σ : Fin n → G) i hin
            have h1 := piK_le_one (σ : Fin n → G) i hin
            rw [abs_le]; constructor <;> linarith [(hp i).1, (hp i).2])
        _ = Fintype.card (Fin n ≃ G) := by simp
  calc (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, (∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n)
          / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ i ∈ range n, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n := by
        rw [← sum_div, sum_comm, sum_div, sum_div, sum_div]
        refine sum_congr rfl (fun i _ => by ring)
    _ ≤ (∑ i ∈ range n, if 1 ≤ i ∧ i + T + 2 ≤ n then s else 1) / n :=
        div_le_div_of_nonneg_right (sum_le_sum hidx) hn.le
    _ ≤ (n * s + ((T : ℝ) + 3)) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        rw [sum_ite]
        have h1 : ∑ _i ∈ (range n).filter (fun i => 1 ≤ i ∧ i + T + 2 ≤ n), s ≤ n * s := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hs0
          have := card_le_card (filter_subset (fun i => 1 ≤ i ∧ i + T + 2 ≤ n) (range n))
          rw [card_range] at this; exact_mod_cast this
        have h2 : ∑ _i ∈ (range n).filter (fun i => ¬ (1 ≤ i ∧ i + T + 2 ≤ n)), (1 : ℝ)
            ≤ (T : ℝ) + 3 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_bad_range n T
        linarith
    _ = ((T : ℝ) + 3) / n + s := by field_simp; ring

/-- **The quadratic variation, quantitatively.** -/
theorem mean_abs_Q_T (e : Fin n ≃ G) (R T : ℕ) (hT : Mpar R n ≤ T) (hn2 : 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / n) + (((T : ℝ) + 3) / n
          + Real.sqrt (1 / (T : ℝ) + 3 * errG R n 1 + errG R n 2)) + 10 / n := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have h1 := mean_abs_Q_sub_V e
  have h2 := mean_abs_Vc_T e R T hT hsmall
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

end CLT
end LevConjecture
