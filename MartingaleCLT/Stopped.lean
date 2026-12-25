import MartingaleCLT.Finite

/-!
# A sharper and a stopped version of the finite martingale CLT

* `charFun_bound_sharp`: if `Q ≤ σ² + δ` everywhere, the factor `e^{t²C/2}` of `charFun_bound`
  improves to `e^{t²δ/2}`.
* `charFun_bound_stopped`: for any martingale difference array with `|X_k| ≤ c`, and any `δ > 0`,
  with `ε = E|Q - σ²|`,
  `‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2ε/δ + 2|t|³ c (σ² + δ + c²) + e^{t²(δ + c²)/2} (t²/2) ε`.
  The proof stops the martingale when its quadratic variation exceeds `σ² + δ`.
-/

open Complex Finset

namespace MartingaleCLT

variable {Ω : Type*} [Fintype Ω]

/-- `|1 - e^x| ≤ |x| e^a` whenever `x ≤ a` and `0 ≤ a`. -/
theorem abs_one_sub_exp_le (x a : ℝ) (hx : x ≤ a) (ha : 0 ≤ a) :
    |1 - Real.exp x| ≤ |x| * Real.exp a := by
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  rcases le_or_gt 0 x with h0 | h0
  · have h1 := Real.add_one_le_exp (-x)
    have hex : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos x
    have h2 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith
    have h3 : Real.exp x ≤ Real.exp a := Real.exp_le_exp.mpr hx
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.one_le_exp h0]), abs_of_nonneg h0]
    nlinarith
  · have h1 := Real.add_one_le_exp x
    have h2 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
    rw [abs_of_nonneg (by linarith), abs_of_neg h0]
    nlinarith

/-- **Sharp form**: if `Q ≤ σ² + δ` everywhere, then
`‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2|t|³ c (σ² + δ) + e^{t²δ/2} (t²/2) E|Q - σ²|`. -/
theorem charFun_bound_sharp [Nonempty Ω] (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c σ2 δ : ℝ) (hσ : 0 ≤ σ2) (hδ : 0 ≤ δ) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c)
    (hC : ∀ ω, ∑ k ∈ range K, X k ω ^ 2 ≤ σ2 + δ) :
    ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * |t| ^ 3 * c * (σ2 + δ)
        + Real.exp (t ^ 2 * δ / 2) * (t ^ 2 / 2)
          * ((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω) := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set Q : Ω → ℝ := fun ω => ∑ k ∈ range K, X k ω ^ 2 with hQ
  set T : Ω → ℂ := fun ω => ∏ k ∈ range K, ((1 : ℂ) + ((t * X k ω : ℝ) : ℂ) * I) with hT
  set A : Ω → ℂ := fun ω => Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I) with hA
  set E : Ω → ℝ := fun ω => Real.exp (-(t ^ 2 * Q ω / 2)) with hE
  set e0 : ℝ := Real.exp (-(t ^ 2 * σ2 / 2)) with he0
  have hsumT : ∑ ω, T ω = (N : ℂ) := by
    rw [hT, hN]; exact_mod_cast sum_prod_one_add X K hmart t
  have hdec : (∑ ω, A ω) / (N : ℂ) - (e0 : ℂ)
      = (∑ ω, (A ω - T ω * (E ω : ℂ))) / N + (∑ ω, T ω * ((E ω : ℂ) - (e0 : ℂ))) / N := by
    have : (∑ ω, T ω * ((E ω : ℂ) - (e0 : ℂ))) = (∑ ω, T ω * (E ω : ℂ)) - (e0 : ℂ) * N := by
      rw [← hsumT, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl (fun ω _ => ?_); ring
    rw [this, sum_sub_distrib]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
    ring
  rw [show (Fintype.card Ω : ℂ) = (N : ℂ) by rw [hN]; push_cast; rfl]
  rw [hdec]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, div_le_iff₀ hNpos]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ω, ‖A ω - T ω * (E ω : ℂ)‖ ≤ ∑ _ω : Ω, 2 * |t| ^ 3 * c * (σ2 + δ) := by
          refine sum_le_sum (fun ω _ => ?_)
          have h1 := norm_exp_sub_prod_le (fun k => X k ω) K t c (fun k hk => hc k hk ω)
          refine h1.trans ?_
          have : 0 ≤ 2 * |t| ^ 3 * c := by positivity
          exact mul_le_mul_of_nonneg_left (hC ω) this
      _ = 2 * |t| ^ 3 * c * (σ2 + δ) * N := by rw [sum_const, card_univ, nsmul_eq_mul, hN]; ring
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, mul_div_assoc', le_div_iff₀ hNpos,
      div_mul_cancel₀ _ hNpos.ne']
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum (fun ω _ => ?_)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hQ0 : 0 ≤ Q ω := sum_nonneg (fun k _ => sq_nonneg _)
    have hTb : ‖T ω‖ ≤ Real.exp (t ^ 2 * Q ω / 2) := norm_prod_one_add_le (fun k => X k ω) K t
    have hm : Real.exp (t ^ 2 * Q ω / 2) * (E ω - e0) = 1 - Real.exp (t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2) := by
      simp only [hE, he0]
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show t ^ 2 * Q ω / 2 + -(t ^ 2 * Q ω / 2) = 0 by ring,
        Real.exp_zero, show t ^ 2 * Q ω / 2 + -(t ^ 2 * σ2 / 2) = t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2 by ring]
    have key : Real.exp (t ^ 2 * Q ω / 2) * |E ω - e0|
        = |1 - Real.exp (t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2)| := by
      rw [← hm, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hx : t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2 ≤ t ^ 2 * δ / 2 := by
      have := hC ω
      have ht : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    have hb := abs_one_sub_exp_le _ _ hx (by positivity)
    have habs : |t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2| = t ^ 2 / 2 * |Q ω - σ2| := by
      rw [show t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2 = t ^ 2 / 2 * (Q ω - σ2) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    calc ‖T ω‖ * |E ω - e0| ≤ Real.exp (t ^ 2 * Q ω / 2) * |E ω - e0| :=
          mul_le_mul_of_nonneg_right hTb (abs_nonneg _)
      _ = |1 - Real.exp (t ^ 2 * Q ω / 2 - t ^ 2 * σ2 / 2)| := key
      _ ≤ t ^ 2 / 2 * |Q ω - σ2| * Real.exp (t ^ 2 * δ / 2) := by rw [← habs]; exact hb
      _ = Real.exp (t ^ 2 * δ / 2) * (t ^ 2 / 2) * |Q ω - σ2| := by ring

/-! ### Stopping -/

/-- The level indicator `1[∑_{j<k} X_j² ≤ λ]`. -/
noncomputable def ind (X : ℕ → Ω → ℝ) (lam : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if ∑ j ∈ range k, X j ω ^ 2 ≤ lam then 1 else 0

/-- The stopped array. -/
noncomputable def stopX (X : ℕ → Ω → ℝ) (lam : ℝ) (k : ℕ) (ω : Ω) : ℝ := X k ω * ind X lam k ω

/-- Extension of a finite vector by zero. -/
noncomputable def ext {k : ℕ} (v : Fin k → ℝ) (i : ℕ) : ℝ := if h : i < k then v ⟨i, h⟩ else 0

theorem stop_mart (X : ℕ → Ω → ℝ) (K : ℕ) (lam : ℝ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0) :
    ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => stopX X lam j ω) * (stopX X lam k ω : ℂ) = 0 := by
  intro k hk φ
  set ψ : (Fin k → ℝ) → ℂ := fun v =>
    φ (fun j => ext v j * (if ∑ i ∈ range j, ext v i ^ 2 ≤ lam then 1 else 0))
      * ((if ∑ i ∈ range k, ext v i ^ 2 ≤ lam then 1 else 0 : ℝ) : ℂ) with hψ
  have hext : ∀ ω, ∀ i < k, ext (fun j : Fin k => X j ω) i = X i ω := by
    intro ω i hi; simp [ext, hi]
  have hsum : ∀ ω, ∀ j ≤ k, ∑ i ∈ range j, ext (fun j : Fin k => X j ω) i ^ 2 = ∑ i ∈ range j, X i ω ^ 2 := by
    intro ω j hj
    refine sum_congr rfl (fun i hi => ?_)
    rw [hext ω i (by have := mem_range.mp hi; omega)]
  have h := hmart k hk ψ
  rw [← h]
  refine sum_congr rfl (fun ω _ => ?_)
  simp only [hψ, stopX, ind]
  have e1 : (fun j : Fin k => X j ω * (if ∑ i ∈ range j, X i ω ^ 2 ≤ lam then (1 : ℝ) else 0))
      = (fun j : Fin k => ext (fun j : Fin k => X j ω) j
          * (if ∑ i ∈ range j, ext (fun j : Fin k => X j ω) i ^ 2 ≤ lam then 1 else 0)) := by
    funext j
    rw [hext ω j j.isLt, hsum ω j j.isLt.le]
  rw [e1, hsum ω k le_rfl]
  push_cast
  ring

theorem abs_stopX_le (X : ℕ → Ω → ℝ) (lam c : ℝ) (k : ℕ) (ω : Ω) (h : |X k ω| ≤ c) :
    |stopX X lam k ω| ≤ c := by
  unfold stopX ind
  split_ifs
  · rwa [mul_one]
  · rw [mul_zero, abs_zero]; exact (abs_nonneg _).trans h

theorem stopQ_le (X : ℕ → Ω → ℝ) (lam c : ℝ) (ω : Ω) (hlam : 0 ≤ lam) (K : ℕ)
    (hc : ∀ k < K, |X k ω| ≤ c) (m : ℕ) (hm : m ≤ K) :
    ∑ k ∈ range m, stopX X lam k ω ^ 2 ≤ lam + c ^ 2
      ∧ (∑ k ∈ range m, X k ω ^ 2 ≤ lam → ∑ k ∈ range m, stopX X lam k ω ^ 2 = ∑ k ∈ range m, X k ω ^ 2) := by
  have hc2 : ∀ k < K, X k ω ^ 2 ≤ c ^ 2 := fun k hk => by
    have := hc k hk; have h0 := abs_nonneg (X k ω)
    calc X k ω ^ 2 = |X k ω| ^ 2 := (sq_abs _).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ h0 this 2
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [sum_range_succ, sum_range_succ]
    by_cases hS : ∑ k ∈ range m, X k ω ^ 2 ≤ lam
    · have hy : stopX X lam m ω ^ 2 = X m ω ^ 2 := by simp [stopX, ind, hS]
      rw [hy, ih2 hS]
      exact ⟨by linarith [hc2 m (by omega)], fun _ => rfl⟩
    · have hy : stopX X lam m ω ^ 2 = 0 := by simp [stopX, ind, hS]
      rw [hy, add_zero]
      refine ⟨ih1, fun h => ?_⟩
      exfalso; exact hS (by linarith [sq_nonneg (X m ω)])

theorem stopX_eq (X : ℕ → Ω → ℝ) (lam : ℝ) (K : ℕ) (ω : Ω) (h : ∑ k ∈ range K, X k ω ^ 2 ≤ lam) :
    ∀ k < K, stopX X lam k ω = X k ω := by
  intro k hk
  have : ∑ j ∈ range k, X j ω ^ 2 ≤ lam := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) (fun _ _ _ => sq_nonneg _)) h
  simp [stopX, ind, this]

theorem stopQ_le_Q (X : ℕ → Ω → ℝ) (lam : ℝ) (K : ℕ) (ω : Ω) :
    ∑ k ∈ range K, stopX X lam k ω ^ 2 ≤ ∑ k ∈ range K, X k ω ^ 2 := by
  refine sum_le_sum (fun k _ => ?_)
  unfold stopX ind; split_ifs <;> simp [sq_nonneg]

/-- If the quadratic variation exceeds the level, so does the stopped one. -/
theorem stopQ_gt (X : ℕ → Ω → ℝ) (lam : ℝ) (ω : Ω) (m : ℕ) (h : lam < ∑ k ∈ range m, X k ω ^ 2) :
    lam < ∑ k ∈ range m, stopX X lam k ω ^ 2 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [sum_range_succ] at h ⊢
    by_cases hS : ∑ k ∈ range m, X k ω ^ 2 ≤ lam
    · have e : ∑ k ∈ range m, stopX X lam k ω ^ 2 = ∑ k ∈ range m, X k ω ^ 2 :=
        sum_congr rfl (fun k hk => by rw [stopX_eq X lam m ω hS k (mem_range.mp hk)])
      have hy : stopX X lam m ω ^ 2 = X m ω ^ 2 := by simp [stopX, ind, hS]
      rw [e, hy]; exact h
    · have h1 := ih (not_le.mp hS)
      have h2 := sq_nonneg (stopX X lam m ω)
      linarith

/-- **Stopped martingale CLT on a finite uniform space.** With `ε = E|Q - σ²|`, for every `δ > 0`:
`‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2ε/δ + 2|t|³ c (σ² + δ + c²) + e^{t²(δ + c²)/2} (t²/2) ε`. -/
theorem charFun_bound_stopped [Nonempty Ω] (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c σ2 δ : ℝ) (hσ : 0 ≤ σ2) (hδ : 0 < δ) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c) :
    ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * (((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω) / δ)
        + 2 * |t| ^ 3 * c * (σ2 + δ + c ^ 2)
        + Real.exp (t ^ 2 * (δ + c ^ 2) / 2) * (t ^ 2 / 2)
          * ((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω) := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set lam := σ2 + δ with hlam
  set Y := stopX X lam with hY
  set Q : Ω → ℝ := fun ω => ∑ k ∈ range K, X k ω ^ 2 with hQ
  set QY : Ω → ℝ := fun ω => ∑ k ∈ range K, Y k ω ^ 2 with hQY
  set ε := (∑ ω, |Q ω - σ2|) / N with hε
  -- pointwise facts
  have hbad : ∀ ω, ¬ (Q ω ≤ lam) → 1 ≤ |Q ω - σ2| / δ := by
    intro ω h
    rw [le_div_iff₀ hδ, one_mul]
    have : lam < Q ω := lt_of_not_ge h
    rw [abs_of_pos (by linarith)]; linarith
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => sum_nonneg (fun k _ => sq_nonneg _)
  have hQYle : ∀ ω, QY ω ≤ σ2 + (δ + c ^ 2) := by
    intro ω
    have := (stopQ_le X lam c ω (by linarith) K (fun k hk => hc k hk ω) K le_rfl).1
    simp only [hQY, hY]; linarith
  -- the stopped array satisfies the sharp bound
  have hsharp := charFun_bound_sharp Y K (stop_mart X K lam hmart) t c σ2 (δ + c ^ 2) hσ (by positivity) hc0
    (fun k hk ω => abs_stopX_le X lam c k ω (hc k hk ω)) hQYle
  -- comparison of S and S_Y
  have hcmp : ∀ ω, ‖Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)
      - Complex.exp (((t * ∑ k ∈ range K, Y k ω : ℝ) : ℂ) * I)‖ ≤ 2 * (|Q ω - σ2| / δ) := by
    intro ω
    by_cases h : Q ω ≤ lam
    · have : ∑ k ∈ range K, Y k ω = ∑ k ∈ range K, X k ω :=
        sum_congr rfl (fun k hk => stopX_eq X lam K ω h k (mem_range.mp hk))
      rw [this, sub_self, norm_zero]; positivity
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_exp_mul_I, norm_exp_mul_I]
      linarith [hbad ω h]
  have hQYdiff : ∀ ω, |QY ω - σ2| ≤ |Q ω - σ2| := by
    intro ω
    by_cases h : Q ω ≤ lam
    · have : QY ω = Q ω := by
        simp only [hQY, hQ]
        exact sum_congr rfl (fun k hk => by rw [show Y k ω = X k ω from stopX_eq X lam K ω h k (mem_range.mp hk)])
      rw [this]
    · have hle : QY ω ≤ Q ω := stopQ_le_Q X lam K ω
      have hgt : lam < QY ω := stopQ_gt X lam ω K (not_le.mp h)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  -- assemble
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hsplit : (∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)
      = (∑ ω, (Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)
          - Complex.exp (((t * ∑ k ∈ range K, Y k ω : ℝ) : ℂ) * I))) / (N : ℂ)
        + ((∑ ω, Complex.exp (((t * ∑ k ∈ range K, Y k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
          - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)) := by
    rw [show (Fintype.card Ω : ℂ) = (N : ℂ) by rw [hN]; push_cast; rfl, sum_sub_distrib, sub_div]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(∑ ω, (Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)
          - Complex.exp (((t * ∑ k ∈ range K, Y k ω : ℝ) : ℂ) * I))) / (N : ℂ)‖ ≤ 2 * (ε / δ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, div_le_iff₀ hNpos]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ ω, 2 * (|Q ω - σ2| / δ) := sum_le_sum (fun ω _ => hcmp ω)
      _ = 2 * (ε / δ) * N := by
        rw [hε, ← mul_sum, ← sum_div]; field_simp
  have hEY : (∑ ω, |QY ω - σ2|) / N ≤ ε :=
    div_le_div_of_nonneg_right (sum_le_sum (fun ω _ => hQYdiff ω)) hNpos.le
  have hB : ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, Y k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
          - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * |t| ^ 3 * c * (σ2 + δ + c ^ 2)
        + Real.exp (t ^ 2 * (δ + c ^ 2) / 2) * (t ^ 2 / 2) * ε := by
    refine hsharp.trans ?_
    have e1 : σ2 + (δ + c ^ 2) = σ2 + δ + c ^ 2 := by ring
    rw [e1]
    gcongr
  linarith
