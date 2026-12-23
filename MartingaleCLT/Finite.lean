import MartingaleCLT.Complex

/-!
# A quantitative martingale CLT on a finite uniform probability space

`Ω` is a finite set with the uniform distribution. `X 0, X 1, …, X (K-1) : Ω → ℝ` is a martingale
difference sequence for its natural filtration, in the form
`∑_ω φ(X_0 ω, …, X_{k-1} ω) X_k ω = 0` for every function `φ` (hypothesis `hmart`).
With `S = ∑ X_k` and `Q = ∑ X_k²`, if `|X_k| ≤ c` and `Q ≤ C` everywhere, then for every real `t`
and `σ² ≥ 0`
`‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2|t|³ c C + e^{t²C/2} (t²/2) E|Q - σ²|`   (`charFun_bound`).

The proof is McLeish's product argument (see `DESIGN.md`), with no logarithms.
-/

open Complex Finset

namespace MartingaleCLT

variable {Ω : Type*} [Fintype Ω]

/-- `∏_{k<K} (1 + i t X_k)` has average `1` (here: sum equal to `|Ω|`). -/
theorem sum_prod_one_add (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0) (t : ℝ) :
    ∑ ω, ∏ k ∈ range K, ((1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I) = Fintype.card Ω := by
  suffices h : ∀ K' ≤ K, ∑ ω, ∏ k ∈ range K', ((1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I) = Fintype.card Ω from
    h K le_rfl
  intro K' hK'
  induction K' with
  | zero => simp
  | succ K' ih =>
    have hlt : K' < K := by omega
    simp_rw [prod_range_succ, mul_add, mul_one, sum_add_distrib]
    rw [ih (by omega)]
    have h0 := hmart K' hlt (fun v => (∏ j : Fin K', ((1 : ℂ) + ((t * v j : ℝ) : ℂ) * I)) * (t * I))
    have e : ∀ ω, (∏ k ∈ range K', ((1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I)) * (((t * X K' ω : ℝ) : ℂ) * I)
        = (∏ j : Fin K', ((1 : ℂ) + ((t * X j ω : ℝ) : ℂ) * I)) * (t * I) * (X K' ω : ℂ) := by
      intro ω
      rw [Fin.prod_univ_eq_prod_range (fun k => (1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I) K']
      push_cast; ring
    simp_rw [e]
    rw [h0, add_zero]

/-- `‖∏ (1 + i t X_k)‖ ≤ e^{t² Q / 2}`. -/
theorem norm_prod_one_add_le (x : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    ‖∏ k ∈ range K, ((1 : ℂ) + ((t * x k : ℝ) : ℂ) * I)‖
      ≤ Real.exp (t ^ 2 * (∑ k ∈ range K, x k ^ 2) / 2) := by
  rw [norm_prod]
  calc ∏ k ∈ range K, ‖(1 : ℂ) + ((t * x k : ℝ) : ℂ) * I‖
      ≤ ∏ k ∈ range K, Real.exp ((t * x k) ^ 2 / 2) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => norm_one_add_mul_I_le _)
    _ = Real.exp (t ^ 2 * (∑ k ∈ range K, x k ^ 2) / 2) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, sum_div]; refine sum_congr rfl (fun k _ => ?_); ring

/-- The pointwise comparison `‖e^{itS} - ∏(1 + itX_k) e^{-t²Q/2}‖ ≤ 2|t|³ c Q`. -/
theorem norm_exp_sub_prod_le (x : ℕ → ℝ) (K : ℕ) (t c : ℝ) (hc : ∀ k < K, |x k| ≤ c) :
    ‖Complex.exp (((t * ∑ k ∈ range K, x k : ℝ) : ℂ) * I)
      - (∏ k ∈ range K, ((1 : ℂ) + ((t * x k : ℝ) : ℂ) * I))
        * ((Real.exp (-(t ^ 2 * (∑ k ∈ range K, x k ^ 2) / 2)) : ℝ) : ℂ)‖
      ≤ 2 * |t| ^ 3 * c * ∑ k ∈ range K, x k ^ 2 := by
  have hA : Complex.exp (((t * ∑ k ∈ range K, x k : ℝ) : ℂ) * I)
      = ∏ k ∈ range K, Complex.exp (((t * x k : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]
  have hB : (∏ k ∈ range K, ((1 : ℂ) + ((t * x k : ℝ) : ℂ) * I))
        * ((Real.exp (-(t ^ 2 * (∑ k ∈ range K, x k ^ 2) / 2)) : ℝ) : ℂ)
      = ∏ k ∈ range K, (((1 : ℂ) + ((t * x k : ℝ) : ℂ) * I)
          * ((Real.exp (-((t * x k) ^ 2 / 2)) : ℝ) : ℂ)) := by
    rw [prod_mul_distrib]; congr 1
    rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
    rw [sum_neg_distrib]; congr 1
    rw [mul_sum, sum_div]; refine sum_congr rfl (fun k _ => ?_); ring
  rw [hA, hB]
  refine (norm_prod_sub_prod_le K _ _ (fun k => (norm_exp_mul_I _).le)
    (fun k => norm_one_add_mul_I_mul_exp_le _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum (fun k hk => ?_)
  refine (norm_local (t * x k)).trans ?_
  have hck := hc k (mem_range.mp hk)
  have hxk : |x k| ^ 3 ≤ c * x k ^ 2 := by
    have : x k ^ 2 = |x k| ^ 2 := (sq_abs _).symm
    rw [this]
    calc |x k| ^ 3 = |x k| * |x k| ^ 2 := by ring
      _ ≤ c * |x k| ^ 2 := by gcongr
  rw [abs_mul, mul_pow]
  have : 0 ≤ |t| ^ 3 := by positivity
  nlinarith

/-- **Quantitative martingale CLT on a finite uniform space.** -/
theorem charFun_bound [Nonempty Ω] (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c C σ2 : ℝ) (hσ : 0 ≤ σ2) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c)
    (hC : ∀ ω, ∑ k ∈ range K, X k ω ^ 2 ≤ C) :
    ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * |t| ^ 3 * c * C
        + Real.exp (t ^ 2 * C / 2) * (t ^ 2 / 2)
          * ((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω) := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  set Q : Ω → ℝ := fun ω => ∑ k ∈ range K, X k ω ^ 2 with hQ
  set T : Ω → ℂ := fun ω => ∏ k ∈ range K, ((1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I) with hT
  set A : Ω → ℂ := fun ω => Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I) with hA
  set E : Ω → ℝ := fun ω => Real.exp (-(t ^ 2 * Q ω / 2)) with hE
  set e0 : ℝ := Real.exp (-(t ^ 2 * σ2 / 2)) with he0
  have hsumT : ∑ ω, T ω = (N : ℂ) := by
    rw [hT, hN]; exact_mod_cast sum_prod_one_add X K hmart t
  -- decomposition
  have hdec : (∑ ω, A ω) / (N : ℂ) - (e0 : ℂ)
      = (∑ ω, (A ω - T ω * (E ω : ℂ))) / N + (∑ ω, T ω * ((E ω : ℂ) - (e0 : ℂ))) / N := by
    have : (∑ ω, T ω * ((E ω : ℂ) - (e0 : ℂ))) = (∑ ω, T ω * (E ω : ℂ)) - (e0 : ℂ) * N := by
      rw [← hsumT, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl (fun ω _ => ?_); ring
    rw [this, sum_sub_distrib]
    field_simp
    ring
  rw [show (Fintype.card Ω : ℂ) = (N : ℂ) by rw [hN]; push_cast; rfl] 
  rw [hdec]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, div_le_iff₀ hNpos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ω, ‖A ω - T ω * (E ω : ℂ)‖ ≤ ∑ _ω : Ω, 2 * |t| ^ 3 * c * C := by
          refine sum_le_sum (fun ω _ => ?_)
          have h1 := norm_exp_sub_prod_le (fun k => X k ω) K t c (fun k hk => hc k hk ω)
          refine h1.trans ?_
          have : 0 ≤ 2 * |t| ^ 3 * c := by positivity
          exact mul_le_mul_of_nonneg_left (hC ω) this
      _ = 2 * |t| ^ 3 * c * C * N := by rw [sum_const, card_univ, nsmul_eq_mul, hN]; ring
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, mul_div_assoc', le_div_iff₀ hNpos,
      div_mul_cancel₀ _ hNpos.ne']
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun ω _ => ?_)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hTb : ‖T ω‖ ≤ Real.exp (t ^ 2 * C / 2) := by
      refine (norm_prod_one_add_le (fun k => X k ω) K t).trans ?_
      gcongr; exact hC ω
    have hEb : |E ω - e0| ≤ t ^ 2 / 2 * |Q ω - σ2| := by
      have hQ0 : 0 ≤ Q ω := sum_nonneg (fun k _ => sq_nonneg _)
      have := abs_exp_neg_sub_exp_neg_le (t ^ 2 * Q ω / 2) (t ^ 2 * σ2 / 2) (by positivity) (by positivity)
      calc |E ω - e0| ≤ |t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2| := this
        _ = t ^ 2 / 2 * |Q ω - σ2| := by
          rw [show t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2 = t ^ 2 / 2 * (Q ω - σ2) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
    calc ‖T ω‖ * |E ω - e0| ≤ Real.exp (t ^ 2 * C / 2) * (t ^ 2 / 2 * |Q ω - σ2|) :=
          mul_le_mul hTb hEb (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * C / 2) * (t ^ 2 / 2) * |Q ω - σ2| := by ring

end MartingaleCLT
