import MartingaleCLT.Finite

/-!
# A sharper and a stopped version of the finite martingale CLT

* `charFun_bound_sharp`: if `Q ≤ σ² + δ` everywhere and `|t| c ≤ 1`, then
  `‖E e^{itS} - e^{-t²σ²/2}‖ ≤ e^{t²δ/2} (8|t| c + (t²/2) E|Q - σ²|)`. The proof compares
  `e^{itS + t²Q/2}` step by step; the weights `e^{t²Q_k/2}` telescope.
* `charFun_bound_stopped`: for any martingale difference array with `|X_k| ≤ c`, `|t| c ≤ 1`, and any
  `δ > 0`, with `ε = E|Q - σ²|`,
  `‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2ε/δ + e^{t²(δ + c²)/2} (8|t| c + (t²/2) ε)`.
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

/-- `‖e^{iy + y²/2} - 1 - iy‖ ≤ 4|y|³` for `|y| ≤ 1`: the compensated exponential has no quadratic
term. -/
theorem norm_step (y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.exp (y * I) * ((Real.exp (y ^ 2 / 2) : ℝ) : ℂ) - 1 - y * I‖ ≤ 4 * |y| ^ 3 := by
  have h := norm_local y
  have hE : ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) * ((Real.exp (y ^ 2 / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have e : Complex.exp (y * I) * ((Real.exp (y ^ 2 / 2) : ℝ) : ℂ) - 1 - y * I
      = (Complex.exp (y * I) - ((1 : ℂ) + y * I) * ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ))
        * ((Real.exp (y ^ 2 / 2) : ℝ) : ℂ) := by
    rw [sub_mul, mul_assoc ((1 : ℂ) + y * I), hE]; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg y) hy
  have h2 : Real.exp (y ^ 2 / 2) ≤ 2 := by
    have h3 : Real.exp (y ^ 2 / 2) ^ 2 = Real.exp (y ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h4 : Real.exp (y ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hy2
    have h5 := Real.exp_one_lt_d9
    have h6 := Real.exp_pos (y ^ 2 / 2)
    nlinarith
  calc _ ≤ 2 * |y| ^ 3 * 2 := mul_le_mul h h2 (Real.exp_pos _).le (by positivity)
    _ = 4 * |y| ^ 3 := by ring

/-- The compensated exponential `e^{itS_m + t²Q_m/2}`. -/
noncomputable def cW (X : ℕ → Ω → ℝ) (t : ℝ) (m : ℕ) (ω : Ω) : ℂ :=
  Complex.exp (((t * ∑ k ∈ range m, X k ω : ℝ) : ℂ) * I)
    * ((Real.exp (t ^ 2 * (∑ k ∈ range m, X k ω ^ 2) / 2) : ℝ) : ℂ)

/-- The weights `e^{t²Q_k/2}` telescope: `∑_{k<m} e^{t²Q_k/2} t²X_k² ≤ 2 e^{t²Q_m/2}`. -/
theorem sum_weight_le (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) (m : ℕ) :
    ∑ k ∈ range m, Real.exp (t ^ 2 * (∑ j ∈ range k, X j ω ^ 2) / 2) * (t ^ 2 * X k ω ^ 2)
      ≤ 2 * (Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun j => X j ω ^ 2) m]
    have e : Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2 + X m ω ^ 2) / 2)
        = Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2) * Real.exp (t ^ 2 * X m ω ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have h1 := Real.add_one_le_exp (t ^ 2 * X m ω ^ 2 / 2)
    have h0 := Real.exp_pos (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2)
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    linarith

/-- `E e^{itS_m + t²Q_m/2} = 1` up to the third-order errors. -/
theorem norm_sum_cW_sub_le (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c) (htc : |t| * c ≤ 1) (m : ℕ) (hm : m ≤ K) :
    ‖∑ ω, (cW X t m ω - 1)‖ ≤ ∑ ω, 4 * |t| * c
      * ∑ k ∈ range m, Real.exp (t ^ 2 * (∑ j ∈ range k, X j ω ^ 2) / 2) * (t ^ 2 * X k ω ^ 2) := by
  induction m with
  | zero => simp [cW]
  | succ m ih =>
    have hmK : m < K := by omega
    have ih' := ih (by omega)
    -- the linear term has mean zero
    have hlin : ∑ ω, cW X t m ω * (((t * X m ω : ℝ) : ℂ) * I) = 0 := by
      have h := hmart m hmK (fun v => Complex.exp (((t * ∑ j, v j : ℝ) : ℂ) * I)
        * ((Real.exp (t ^ 2 * (∑ j, v j ^ 2) / 2) : ℝ) : ℂ) * ((t : ℂ) * I))
      rw [← h]
      refine sum_congr rfl (fun ω _ => ?_)
      unfold cW
      rw [Finset.sum_range (fun k => X k ω), Finset.sum_range (fun k => X k ω ^ 2)]
      push_cast; ring
    have hstep : ∀ ω, cW X t (m + 1) ω = cW X t m ω
        * (Complex.exp (((t * X m ω : ℝ) : ℂ) * I) * ((Real.exp ((t * X m ω) ^ 2 / 2) : ℝ) : ℂ)) := by
      intro ω
      unfold cW
      rw [sum_range_succ, sum_range_succ]
      have e1 : Complex.exp (((t * (∑ k ∈ range m, X k ω + X m ω) : ℝ) : ℂ) * I)
          = Complex.exp (((t * ∑ k ∈ range m, X k ω : ℝ) : ℂ) * I)
            * Complex.exp (((t * X m ω : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Real.exp (t ^ 2 * (∑ k ∈ range m, X k ω ^ 2 + X m ω ^ 2) / 2)
          = Real.exp (t ^ 2 * (∑ k ∈ range m, X k ω ^ 2) / 2) * Real.exp ((t * X m ω) ^ 2 / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [e1, e2]; push_cast; ring
    have hdec : ∑ ω, (cW X t (m + 1) ω - 1) = ∑ ω, (cW X t m ω - 1)
        + ∑ ω, cW X t m ω * (Complex.exp (((t * X m ω : ℝ) : ℂ) * I)
          * ((Real.exp ((t * X m ω) ^ 2 / 2) : ℝ) : ℂ) - 1 - ((t * X m ω : ℝ) : ℂ) * I) := by
      have : ∑ ω, (cW X t (m + 1) ω - 1) = ∑ ω, (cW X t (m + 1) ω - 1)
          - ∑ ω, cW X t m ω * (((t * X m ω : ℝ) : ℂ) * I) := by rw [hlin, sub_zero]
      rw [this, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl (fun ω _ => ?_)
      rw [hstep ω]; ring
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    have hrhs : ∑ ω, 4 * |t| * c * ∑ k ∈ range (m + 1),
          Real.exp (t ^ 2 * (∑ j ∈ range k, X j ω ^ 2) / 2) * (t ^ 2 * X k ω ^ 2)
        = ∑ ω, 4 * |t| * c * ∑ k ∈ range m,
          Real.exp (t ^ 2 * (∑ j ∈ range k, X j ω ^ 2) / 2) * (t ^ 2 * X k ω ^ 2)
        + ∑ ω, 4 * |t| * c * (Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2) * (t ^ 2 * X m ω ^ 2)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun ω _ => by rw [sum_range_succ]; ring)
    rw [hrhs]
    refine add_le_add ih' ((norm_sum_le _ _).trans (sum_le_sum (fun ω _ => ?_)))
    have hX := hc m hmK ω
    have hX0 := abs_nonneg (X m ω)
    have ht0 := abs_nonneg t
    have hy : |t * X m ω| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hX ht0).trans htc
    have hW : ‖cW X t m ω‖ = Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2) := by
      unfold cW
      rw [norm_mul, norm_exp_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [norm_mul, hW]
    have h3 : 4 * |t * X m ω| ^ 3 ≤ 4 * |t| * c * (t ^ 2 * X m ω ^ 2) := by
      have e : 4 * |t * X m ω| ^ 3 = 4 * |t| * (t ^ 2 * X m ω ^ 2) * |X m ω| := by
        rw [abs_mul, mul_pow, ← sq_abs t, ← sq_abs (X m ω)]; ring
      rw [e]
      have : 0 ≤ 4 * |t| * (t ^ 2 * X m ω ^ 2) := by positivity
      calc _ ≤ 4 * |t| * (t ^ 2 * X m ω ^ 2) * c := mul_le_mul_of_nonneg_left hX this
        _ = _ := by ring
    calc _ ≤ Real.exp (t ^ 2 * (∑ j ∈ range m, X j ω ^ 2) / 2) * (4 * |t| * c * (t ^ 2 * X m ω ^ 2)) :=
          mul_le_mul_of_nonneg_left ((norm_step _ hy).trans h3) (Real.exp_pos _).le
      _ = _ := by ring

/-- **Sharp form**: if `Q ≤ σ² + δ` everywhere and `|t| c ≤ 1`, then
`‖E e^{itS} - e^{-t²σ²/2}‖ ≤ e^{t²δ/2} (8|t| c + (t²/2) E|Q - σ²|)`. -/
theorem charFun_bound_sharp [Nonempty Ω] (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c σ2 δ : ℝ) (hδ : 0 ≤ δ) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c)
    (htc : |t| * c ≤ 1) (hC : ∀ ω, ∑ k ∈ range K, X k ω ^ 2 ≤ σ2 + δ) :
    ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ Real.exp (t ^ 2 * δ / 2) * (8 * |t| * c + t ^ 2 / 2
          * ((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω)) := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  set Q : Ω → ℝ := fun ω => ∑ k ∈ range K, X k ω ^ 2 with hQ
  set A : Ω → ℂ := fun ω => Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I) with hA
  set e0 : ℝ := Real.exp (-(t ^ 2 * σ2 / 2)) with he0
  set g := Real.exp (t ^ 2 * δ / 2) with hg
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hdec : (∑ ω, A ω) / (N : ℂ) - (e0 : ℂ)
      = (∑ ω, A ω * ((1 - Real.exp (t ^ 2 * (Q ω - σ2) / 2) : ℝ) : ℂ)) / N
        + (e0 : ℂ) * (∑ ω, (cW X t K ω - 1)) / N := by
    have h1 : ∀ ω, A ω * ((Real.exp (t ^ 2 * (Q ω - σ2) / 2) : ℝ) : ℂ) = (e0 : ℂ) * cW X t K ω := by
      intro ω
      have : Real.exp (t ^ 2 * (Q ω - σ2) / 2) = e0 * Real.exp (t ^ 2 * Q ω / 2) := by
        rw [he0, ← Real.exp_add]; ring_nf
      rw [this]; simp only [cW, hA, hQ]; push_cast; ring
    have h2 : ∑ ω, A ω * ((1 - Real.exp (t ^ 2 * (Q ω - σ2) / 2) : ℝ) : ℂ)
        = ∑ ω, A ω - (e0 : ℂ) * ∑ ω, cW X t K ω := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun ω _ => ?_)
      rw [← h1 ω]; push_cast; ring
    have h3 : ∑ ω, (cW X t K ω - 1) = ∑ ω, cW X t K ω - (N : ℂ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hN]; push_cast; rfl
    rw [h2, h3]; field_simp; ring
  rw [show (Fintype.card Ω : ℂ) = (N : ℂ) by rw [hN]; push_cast; rfl, hdec]
  refine (norm_add_le _ _).trans ?_
  -- the quadratic variation
  have hB1 : ‖(∑ ω, A ω * ((1 - Real.exp (t ^ 2 * (Q ω - σ2) / 2) : ℝ) : ℂ)) / (N : ℂ)‖
      ≤ g * (t ^ 2 / 2 * ((∑ ω, |Q ω - σ2|) / N)) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, div_le_iff₀ hNpos]
    have e : g * (t ^ 2 / 2 * ((∑ ω, |Q ω - σ2|) / N)) * N = ∑ ω, g * (t ^ 2 / 2 * |Q ω - σ2|) := by
      rw [← mul_sum, ← mul_sum]; field_simp
    rw [e]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun ω _ => ?_))
    rw [norm_mul, norm_exp_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx : t ^ 2 * (Q ω - σ2) / 2 ≤ t ^ 2 * δ / 2 := by have := hC ω; nlinarith
    have hb := abs_one_sub_exp_le _ _ hx (by positivity)
    have habs : |t ^ 2 * (Q ω - σ2) / 2| = t ^ 2 / 2 * |Q ω - σ2| := by
      rw [show t ^ 2 * (Q ω - σ2) / 2 = t ^ 2 / 2 * (Q ω - σ2) by ring, abs_mul,
        abs_of_nonneg (by positivity)]
    rw [habs] at hb; linarith
  -- the compensated exponential
  have hB2 : ‖(e0 : ℂ) * (∑ ω, (cW X t K ω - 1)) / (N : ℂ)‖ ≤ g * (8 * |t| * c) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hNpos, abs_of_pos (Real.exp_pos _), div_le_iff₀ hNpos]
    have h1 := norm_sum_cW_sub_le X K hmart t c hc0 hc htc K le_rfl
    have h2 : ∀ ω, 4 * |t| * c * ∑ k ∈ range K, Real.exp (t ^ 2 * (∑ j ∈ range k, X j ω ^ 2) / 2)
        * (t ^ 2 * X k ω ^ 2) ≤ 8 * |t| * c * Real.exp (t ^ 2 * (σ2 + δ) / 2) := by
      intro ω
      have h3 := sum_weight_le X t ω K
      have h4 : Real.exp (t ^ 2 * (∑ j ∈ range K, X j ω ^ 2) / 2) ≤ Real.exp (t ^ 2 * (σ2 + δ) / 2) := by
        apply Real.exp_le_exp.mpr; have := hC ω; nlinarith
      have h5 : 0 ≤ 4 * |t| * c := by positivity
      calc _ ≤ 4 * |t| * c * (2 * Real.exp (t ^ 2 * (σ2 + δ) / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) h5
        _ = _ := by ring
    have h6 : ‖∑ ω, (cW X t K ω - 1)‖ ≤ N * (8 * |t| * c * Real.exp (t ^ 2 * (σ2 + δ) / 2)) := by
      refine h1.trans ((sum_le_sum (fun ω _ => h2 ω)).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul]
    have h7 : e0 * Real.exp (t ^ 2 * (σ2 + δ) / 2) = g := by
      rw [he0, hg, ← Real.exp_add]; ring_nf
    calc e0 * ‖∑ ω, (cW X t K ω - 1)‖
        ≤ e0 * (N * (8 * |t| * c * Real.exp (t ^ 2 * (σ2 + δ) / 2))) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = (e0 * Real.exp (t ^ 2 * (σ2 + δ) / 2)) * (8 * |t| * c) * N := by ring
      _ = g * (8 * |t| * c) * N := by rw [h7]
  calc _ ≤ g * (t ^ 2 / 2 * ((∑ ω, |Q ω - σ2|) / N)) + g * (8 * |t| * c) := add_le_add hB1 hB2
    _ = _ := by ring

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
`‖E e^{itS} - e^{-t²σ²/2}‖ ≤ 2ε/δ + e^{t²(δ + c²)/2} (8|t| c + (t²/2) ε)`, if `|t| c ≤ 1`. -/
theorem charFun_bound_stopped [Nonempty Ω] (X : ℕ → Ω → ℝ) (K : ℕ)
    (hmart : ∀ k < K, ∀ φ : (Fin k → ℝ) → ℂ, ∑ ω, φ (fun j => X j ω) * (X k ω : ℂ) = 0)
    (t c σ2 δ : ℝ) (hσ : 0 ≤ σ2) (hδ : 0 < δ) (hc0 : 0 ≤ c) (hc : ∀ k < K, ∀ ω, |X k ω| ≤ c)
    (htc : |t| * c ≤ 1) :
    ‖(∑ ω, Complex.exp (((t * ∑ k ∈ range K, X k ω : ℝ) : ℂ) * I)) / (Fintype.card Ω : ℂ)
        - ((Real.exp (-(t ^ 2 * σ2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * (((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω) / δ)
        + Real.exp (t ^ 2 * (δ + c ^ 2) / 2) * (8 * |t| * c + t ^ 2 / 2
          * ((∑ ω, |∑ k ∈ range K, X k ω ^ 2 - σ2|) / Fintype.card Ω)) := by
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
  have hsharp := charFun_bound_sharp Y K (stop_mart X K lam hmart) t c σ2 (δ + c ^ 2) (by positivity) hc0
    (fun k hk ω => abs_stopX_le X lam c k ω (hc k hk ω)) htc hQYle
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
      ≤ Real.exp (t ^ 2 * (δ + c ^ 2) / 2) * (8 * |t| * c + t ^ 2 / 2 * ε) := by
    refine hsharp.trans ?_
    gcongr
  linarith

end MartingaleCLT
