import Mathlib
open Finset Complex

namespace LevConjecture


/-- Step 1: sums of powers of a primitive N-th root of unity. -/
theorem rootSum {ζ : ℂ} {N : ℕ} (hz : IsPrimitiveRoot ζ N) (a : ℕ) :
    ∑ j ∈ range N, ζ ^ (j * a) = if N ∣ a then (N : ℂ) else 0 := by
  have hpow : ∀ j, ζ ^ (j * a) = (ζ ^ a) ^ j := fun j => by rw [← pow_mul, mul_comm]
  simp_rw [hpow]
  split_ifs with h
  · have : ζ ^ a = 1 := (hz.pow_eq_one_iff_dvd a).mpr h
    simp [this]
  · have hne : ζ ^ a ≠ 1 := fun h1 => h ((hz.pow_eq_one_iff_dvd a).mp h1)
    rw [geom_sum_eq hne]
    have : (ζ ^ a) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    simp [this]

theorem exists_primRoot (N : ℕ) (hN : N ≠ 0) : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
  ⟨_, Complex.isPrimitiveRoot_exp N hN⟩

/-- Step 2: averaging over a grid of roots of unity extracts the coefficient of `t^w`. -/
theorem coeff_extract {C : Type*} [Fintype C] {K N m : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ N) (hmN : m < N)
    (a : C → ℂ) (e : C → Fin K → ℕ) (w : Fin K → ℕ)
    (he : ∀ c i, e c i ≤ m) (hw : ∀ i, w i ≤ m) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin K => range N),
        (∑ c, a c * ∏ i, ζ ^ (j i * e c i)) * ∏ i, ζ ^ (j i * (N - w i))
      = (N : ℂ) ^ K * ∑ c ∈ univ.filter (fun c => e c = w), a c := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hcomb : ∀ j : Fin K → ℕ, a c * (∏ i, ζ ^ (j i * e c i)) * ∏ i, ζ ^ (j i * (N - w i))
      = a c * ∏ i, ζ ^ (j i * (e c i + (N - w i))) := by
    intro j
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_add, mul_add]
  simp_rw [hcomb, ← Finset.mul_sum]
  rw [← Finset.prod_univ_sum (fun _ : Fin K => range N)
    (fun i j => ζ ^ (j * (e c i + (N - w i))))]
  simp_rw [rootSum hz]
  have hdvd : ∀ i, (N ∣ e c i + (N - w i) ↔ e c i = w i) := by
    intro i
    have h1 := he c i
    have h2 := hw i
    constructor
    · intro h
      have hx : e c i + (N - w i) = N :=
        Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · intro h
      rw [h, Nat.add_sub_cancel' (by omega)]
  simp_rw [hdvd]
  by_cases hcw : e c = w
  · have : ∀ i, e c i = w i := fun i => by rw [hcw]
    simp [this, hcw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  · have : ∃ i, e c i ≠ w i := by
      by_contra hall
      push Not at hall
      exact hcw (funext hall)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [hcw]

/-- Step 2b: the extracted coefficient is bounded by the maximum on the grid. -/
theorem coeff_bound {C : Type*} [Fintype C] {K N m : ℕ} {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ N) (hmN : m < N)
    (a : C → ℂ) (e : C → Fin K → ℕ) (w : Fin K → ℕ)
    (he : ∀ c i, e c i ≤ m) (hw : ∀ i, w i ≤ m) (B : ℝ)
    (hB : ∀ j ∈ Fintype.piFinset (fun _ : Fin K => range N),
      ‖∑ c, a c * ∏ i, ζ ^ (j i * e c i)‖ ≤ B) :
    ‖∑ c ∈ univ.filter (fun c => e c = w), a c‖ ≤ B := by
  have hN : N ≠ 0 := by omega
  have hζ : ‖ζ‖ = 1 := hz.norm'_eq_one hN
  have hid := coeff_extract hz hmN a e w he hw
  have hNpos : (0 : ℝ) < (N : ℝ) ^ K := by positivity
  have hcard : (Fintype.piFinset (fun _ : Fin K => range N)).card = N ^ K := by
    simp [Fintype.card_piFinset]
  have key : ‖(N : ℂ) ^ K * ∑ c ∈ univ.filter (fun c => e c = w), a c‖ ≤ (N : ℝ) ^ K * B := by
    rw [← hid]
    calc _ ≤ ∑ j ∈ Fintype.piFinset (fun _ : Fin K => range N),
            ‖(∑ c, a c * ∏ i, ζ ^ (j i * e c i)) * ∏ i, ζ ^ (j i * (N - w i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Fintype.piFinset (fun _ : Fin K => range N), B := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [norm_mul, norm_prod]
          simp only [norm_pow, hζ, one_pow, Finset.prod_const_one, mul_one]
          exact hB j hj
      _ = (N : ℝ) ^ K * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  rw [norm_mul, norm_pow, Complex.norm_natCast] at key
  exact le_of_mul_le_mul_left key hNpos

/-- Phase cancellation with an arbitrary unit `u` in place of `e^{iφ}`. -/
theorem phase_cancellation' {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 1) (W : Finset G) (u : ℂ) (hu1 : ‖u‖ = 1) :
    (2 : ℝ) * ((W.card : ℝ) - (Wᶜ.card : ℝ)) ≤ ∑ x ∈ W, ‖1 - u * ψ x‖ ^ 2 := by
  have hpsi : ∀ x, ‖ψ x‖ = 1 := fun x => AddChar.norm_apply ψ x
  have hu : ∀ x, ‖u * ψ x‖ = 1 := by intro x; rw [norm_mul, hu1, hpsi x, one_mul]
  have key : ∀ x, ‖1 - u * ψ x‖ ^ 2 = 2 - 2 * (u * ψ x).re := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq (u * ψ x), hu x, one_mul, Complex.conj_re]
    ring
  rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
  have hall : ∑ x, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have hsum : ∑ x ∈ W, ψ x = - ∑ x ∈ Wᶜ, ψ x := by
    have h := Finset.sum_add_sum_compl W (fun x => ψ x)
    rw [hall] at h
    linear_combination h
  have hb : (u * ∑ x ∈ W, ψ x).re ≤ (Wᶜ.card : ℝ) := by
    calc (u * ∑ x ∈ W, ψ x).re ≤ ‖u * ∑ x ∈ W, ψ x‖ := Complex.re_le_norm _
      _ = ‖∑ x ∈ Wᶜ, ψ x‖ := by rw [norm_mul, hu1, one_mul, hsum, norm_neg]
      _ ≤ ∑ x ∈ Wᶜ, ‖ψ x‖ := norm_sum_le _ _
      _ = (Wᶜ.card : ℝ) := by simp [hpsi]
  rw [nsmul_eq_mul]
  linarith

theorem pairwise_identity {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖∑ i, (w i : ℂ) * z i‖ ^ 2
      = (∑ i, w i) ^ 2 - (1/2) * ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 := by
  have hn : ∀ i, Complex.normSq (z i) = 1 := by
    intro i; rw [Complex.normSq_eq_norm_sq, hz i]; norm_num
  have key : ∀ i j, ‖z i - z j‖ ^ 2 = 2 - 2 * (z i * (starRingEnd ℂ) (z j)).re := by
    intro i j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, hn i, hn j]; ring
  have lhs : ‖∑ i, (w i : ℂ) * z i‖ ^ 2
      = ∑ i, ∑ j, w i * w j * (z i * (starRingEnd ℂ) (z j)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, Complex.conj_ofReal]
    have : (↑(w i) * z i * (↑(w j) * (starRingEnd ℂ) (z j)))
        = ((w i * w j : ℝ) : ℂ) * (z i * (starRingEnd ℂ) (z j)) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [lhs]
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- `ρ ≤ exp((ρ² - 1)/2)` for `ρ ≥ 0`. -/
theorem le_exp_half (ρ : ℝ) (hρ : 0 ≤ ρ) : ρ ≤ Real.exp ((ρ ^ 2 - 1) / 2) := by
  have h1 : ρ ^ 2 ≤ Real.exp (ρ ^ 2 - 1) := by
    have := Real.add_one_le_exp (ρ ^ 2 - 1); linarith
  have h2 : Real.exp (ρ ^ 2 - 1) = (Real.exp ((ρ ^ 2 - 1) / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ hρ (Real.exp_pos _).le (by norm_num)).mp h1

/-- The difference of two unit-weighted character values, rewritten with the
    single character `χᵢ · χⱼ⁻¹`. -/
theorem norm_sq_diff {G : Type*} [AddCommGroup G] [Fintype G]
    (χ₁ χ₂ : AddChar G ℂ) (u₁ u₂ : ℂ) (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (x : G) :
    ‖u₁ * χ₁ x - u₂ * χ₂ x‖ ^ 2
      = ‖1 - (u₁ * (starRingEnd ℂ) u₂) * (χ₁ * χ₂⁻¹) x‖ ^ 2 := by
  have n1 : Complex.normSq (u₁ * χ₁ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, h₁, AddChar.norm_apply, one_mul, one_pow]
  have n2 : Complex.normSq (u₂ * χ₂ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, h₂, AddChar.norm_apply, one_mul, one_pow]
  have n3 : Complex.normSq ((u₁ * (starRingEnd ℂ) u₂) * (χ₁ * χ₂⁻¹) x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_mul, h₁, Complex.norm_conj, h₂,
      AddChar.norm_apply, one_mul, one_mul, one_pow]
  have hψ : (χ₁ * χ₂⁻¹) x = χ₁ x * (starRingEnd ℂ) (χ₂ x) := by
    rw [mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_sub, n1, n2, n3, Complex.normSq_one, one_mul, Complex.conj_re, hψ]
  congr 2
  simp only [map_mul]
  ring_nf

theorem sum_sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Finset ι) (f g : ι → ℝ) :
    ∑ i, ∑ j, f i * g j * (if i ∈ A ∧ j ∈ B then (1:ℝ) else 0)
      = (∑ i ∈ A, f i) * (∑ j ∈ B, g j) := by
  have h1 : ∀ i j, f i * g j * (if i ∈ A ∧ j ∈ B then (1:ℝ) else 0)
      = (if i ∈ A then f i else 0) * (if j ∈ B then g j else 0) := by
    intro i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ B <;> simp [hi, hj]
  simp_rw [h1]
  rw [← Finset.sum_mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.univ_inter]

/-- Step 3: the product over `W` of the torus values is exponentially small. -/
theorem torus_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (W : Finset G) {k : ℕ} (p : Fin (k + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (χ : Fin (k + 1) → AddChar G ℂ) (hχ0 : χ 0 = 1) (i₀ : Fin (k + 1)) (hi₀ : χ i₀ ≠ 1)
    (u : Fin (k + 1) → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (μ : ℝ) (hμ : ∀ i, μ ≤ p i) (hs : (Wᶜ.card : ℝ) ≤ W.card) :
    ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(μ * ((W.card : ℝ) - Wᶜ.card)) / 2) := by
  set m : ℝ := (W.card : ℝ) with hm
  set s : ℝ := (Wᶜ.card : ℝ) with hsdef
  -- D i j = ∑_x ‖z_i - z_j‖²
  set D : Fin (k + 1) → Fin (k + 1) → ℝ :=
    fun i j => ∑ x ∈ W, ‖u i * χ i x - u j * χ j x‖ ^ 2 with hD
  have hz : ∀ x i, ‖u i * χ i x‖ = 1 := fun x i => by rw [norm_mul, hu i, AddChar.norm_apply, one_mul]
  -- pointwise: ρ(x) ≤ exp(-Q(x)/4)
  have hpt : ∀ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) := by
    intro x _
    have hpi := pairwise_identity p (fun i => u i * χ i x) (fun i => hz x i)
    rw [hp1] at hpi
    calc _ ≤ Real.exp ((‖∑ i, (p i : ℂ) * (u i * χ i x)‖ ^ 2 - 1) / 2) := le_exp_half _ (norm_nonneg _)
      _ = _ := by rw [hpi]; ring_nf
  have hprod : ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(∑ i, ∑ j, p i * p j * D i j) / 4) := by
    calc _ ≤ ∏ x ∈ W, Real.exp (-(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) := by
          gcongr with x hx
          exact hpt x hx
      _ = Real.exp (∑ x ∈ W, -(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) :=
          (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hD]; simp only; rw [Finset.mul_sum]
  -- each D i j ≥ 0, and ≥ 2(m - s) when the characters differ
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j => Finset.sum_nonneg (fun x _ => by positivity)
  have hDne : ∀ i j, χ i ≠ χ j → 2 * (m - s) ≤ D i j := by
    intro i j hij
    have hψ : χ i * (χ j)⁻¹ ≠ 1 := by
      intro h; exact hij (mul_inv_eq_one.mp h)
    have hv : ‖u i * (starRingEnd ℂ) (u j)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hu i, hu j, one_mul]
    have := phase_cancellation' (χ i * (χ j)⁻¹) hψ W _ hv
    calc 2 * (m - s) ≤ _ := this
      _ = D i j := by
          rw [hD]; simp only
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_sq_diff _ _ _ _ (hu i) (hu j)]
  -- split indices by whether the character is trivial
  set X := univ.filter (fun i : Fin (k + 1) => χ i = 1) with hX
  set PX := ∑ i ∈ X, p i
  set PY := ∑ i ∈ Xᶜ, p i
  have hsplit : PX + PY = 1 := by rw [Finset.sum_add_sum_compl, hp1]
  have h0X : (0 : Fin (k + 1)) ∈ X := by simp [hX, hχ0]
  have hi₀X : i₀ ∈ Xᶜ := by simp [hX, hi₀]
  have hPX : μ ≤ PX := le_trans (hμ 0) (Finset.single_le_sum (fun i _ => hp i) h0X)
  have hPY : μ ≤ PY := le_trans (hμ i₀) (Finset.single_le_sum (fun i _ => hp i) hi₀X)
  have hcross : 2 * (m - s) * (2 * (PX * PY)) ≤ ∑ i, ∑ j, p i * p j * D i j := by
    have hterm : ∀ i j, 2 * (m - s) * (p i * p j *
        ((if i ∈ X ∧ j ∈ Xᶜ then 1 else 0) + (if i ∈ Xᶜ ∧ j ∈ X then 1 else 0)))
        ≤ p i * p j * D i j := by
      intro i j
      have hms : 0 ≤ m - s := by linarith
      by_cases h1 : i ∈ X ∧ j ∈ Xᶜ
      · have hne : χ i ≠ χ j := by
          have hi : χ i = 1 := by simpa [hX] using h1.1
          have hj : χ j ≠ 1 := by simpa [hX] using h1.2
          rw [hi]; exact fun h => hj h.symm
        have h2 : ¬ (i ∈ Xᶜ ∧ j ∈ X) := by
          intro h; exact (Finset.mem_compl.mp h.1) h1.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have := hDne i j hne
        have := mul_nonneg (hp i) (hp j)
        nlinarith
      · by_cases h2 : i ∈ Xᶜ ∧ j ∈ X
        · have hne : χ i ≠ χ j := by
            have hi : χ i ≠ 1 := by simpa [hX] using h2.1
            have hj : χ j = 1 := by simpa [hX] using h2.2
            rw [hj]; exact hi
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          have := hDne i j hne
          have := mul_nonneg (hp i) (hp j)
          nlinarith
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
          have := hD0 i j
          have := mul_nonneg (hp i) (hp j)
          nlinarith
    have hsum2 : ∑ i, ∑ j, p i * p j *
        ((if i ∈ X ∧ j ∈ Xᶜ then (1:ℝ) else 0) + (if i ∈ Xᶜ ∧ j ∈ X then 1 else 0))
        = 2 * (PX * PY) := by
      have e1 := sum_sum_indicator X Xᶜ p p
      have e2 := sum_sum_indicator Xᶜ X p p
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [e1, e2]; ring
    calc 2 * (m - s) * (2 * (PX * PY))
        = ∑ i, ∑ j, 2 * (m - s) * (p i * p j *
            ((if i ∈ X ∧ j ∈ Xᶜ then 1 else 0) + (if i ∈ Xᶜ ∧ j ∈ X then 1 else 0))) := by
          rw [← hsum2, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have hPXnn : 0 ≤ PX := Finset.sum_nonneg (fun i _ => hp i)
  have hPYnn : 0 ≤ PY := Finset.sum_nonneg (fun i _ => hp i)
  have hPXY : μ / 2 ≤ PX * PY := by
    by_cases hμ0 : 0 ≤ μ
    · have hh := mul_nonneg (sub_nonneg.mpr hPX) (sub_nonneg.mpr hPY)
      have hhalf : μ ≤ 1 / 2 := by linarith
      have hh2 := mul_nonneg hμ0 (sub_nonneg.mpr hhalf)
      nlinarith
    · push Not at hμ0
      have := mul_nonneg hPXnn hPYnn
      linarith
  have hms : 0 ≤ m - s := by linarith
  have h4 := mul_le_mul_of_nonneg_left hPXY (by positivity : (0:ℝ) ≤ 4 * (m - s))
  calc _ ≤ Real.exp (-(∑ i, ∑ j, p i * p j * D i j) / 4) := hprod
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [hm, hsdef] at *
        nlinarith




/-- The type (fiber sizes) of a labeling `c : Fin m → Fin K`. -/
def typeOf {m K : ℕ} (c : Fin m → Fin K) : Fin K → ℕ :=
  fun i => (univ.filter (fun x => c x = i)).card

theorem typeOf_cons {m K : ℕ} (a : Fin K) (t : Fin m → Fin K) :
    typeOf (Fin.cons a t : Fin (m + 1) → Fin K) = typeOf t + Pi.single a 1 := by
  funext i
  simp only [typeOf, Pi.add_apply, Pi.single_apply, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : i = a
  · subst h; simp; ring
  · simp [h, Ne.symm h]

theorem typeOf_sum {m K : ℕ} (c : Fin m → Fin K) : ∑ i, typeOf c i = m := by
  simp only [typeOf]
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))]
  simp

/-- Number of labelings of `Fin m` with a given type. -/
def cnt (m K : ℕ) (v : Fin K → ℕ) : ℕ :=
  (univ.filter (fun c : Fin m → Fin K => typeOf c = v)).card

theorem cnt_succ (m K : ℕ) (v : Fin K → ℕ) :
    cnt (m + 1) K v = ∑ a, (univ.filter (fun t : Fin m → Fin K => typeOf t + Pi.single a 1 = v)).card := by
  simp only [cnt, Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin K)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, typeOf_cons]

theorem cnt_eq_zero (m K : ℕ) (v : Fin K → ℕ) (hv : ∑ i, v i ≠ m) : cnt m K v = 0 := by
  simp only [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  exact hv (by rw [← hc, typeOf_sum])

/-- Removing one element of class `a` from the type. -/
theorem filter_add_single (m K : ℕ) (v : Fin K → ℕ) (a : Fin K) :
    (univ.filter (fun t : Fin m → Fin K => typeOf t + Pi.single a 1 = v)).card
      = if 1 ≤ v a then cnt m K (v - Pi.single a 1) else 0 := by
  split_ifs with ha
  · simp only [cnt]
    congr 1
    refine Finset.filter_congr (fun t _ => ?_)
    constructor
    · intro h; funext i; rw [← h]; simp
    · intro h; funext i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this ⊢
      by_cases hi : i = a
      · subst hi; simp at this ⊢; omega
      · simp [hi] at this ⊢; omega
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ h
    have := congrFun h a
    simp at this
    omega

theorem cnt_mul_prod_factorial (m K : ℕ) (v : Fin K → ℕ) (hv : ∑ i, v i = m) :
    cnt m K v * ∏ i, (v i).factorial = m.factorial := by
  induction m generalizing v with
  | zero =>
    have hv0 : ∀ i, v i = 0 := fun i => by
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)
      omega
    have : cnt 0 K v = 1 := by
      simp only [cnt]
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext x; exact x.elim0
      · intro _; funext i; simp [typeOf, hv0 i]
    simp [this, hv0]
  | succ m ih =>
    rw [cnt_succ, Finset.sum_mul]
    have hterm : ∀ a, (univ.filter (fun t : Fin m → Fin K => typeOf t + Pi.single a 1 = v)).card
        * ∏ i, (v i).factorial = v a * m.factorial := by
      intro a
      rw [filter_add_single]
      split_ifs with ha
      · have hsum : ∑ i, (v - Pi.single a 1 : Fin K → ℕ) i = m := by
          have h1 : ∑ i, (v - Pi.single a 1 : Fin K → ℕ) i + 1 = ∑ i, v i := by
            rw [Fintype.sum_eq_add_sum_compl a, Fintype.sum_eq_add_sum_compl a (f := v)]
            have hrest : ∑ i ∈ {a}ᶜ, (v - Pi.single a 1 : Fin K → ℕ) i = ∑ i ∈ {a}ᶜ, v i := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have : i ≠ a := by simpa using hi
              simp [this]
            rw [hrest]; simp; omega
          omega
        have hprod : ∏ i, (v i).factorial = v a * ∏ i, ((v - Pi.single a 1 : Fin K → ℕ) i).factorial := by
          rw [Fintype.prod_eq_mul_prod_compl a]
          conv_rhs => rw [Fintype.prod_eq_mul_prod_compl a]
          have hrest : ∏ i ∈ {a}ᶜ, ((v - Pi.single a 1 : Fin K → ℕ) i).factorial = ∏ i ∈ {a}ᶜ, (v i).factorial := by
            refine Finset.prod_congr rfl (fun i hi => ?_)
            have : i ≠ a := by simpa using hi
            simp [this]
          rw [hrest]
          simp only [Pi.sub_apply, Pi.single_eq_same]
          rw [← mul_assoc, Nat.mul_factorial_pred (by omega)]
        rw [hprod, mul_left_comm, ih _ hsum]
      · have : v a = 0 := by omega
        simp [this]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, hv, Nat.factorial_succ]

/-- `n ↦ wⁿ / n!` is maximized at `n = w`. -/
theorem pow_div_factorial_le (w n : ℕ) :
    (w : ℝ) ^ n / n.factorial ≤ (w : ℝ) ^ w / w.factorial := by
  set f : ℕ → ℝ := fun n => (w : ℝ) ^ n / n.factorial with hf
  have hstep : ∀ n, f (n + 1) = f n * (w / (n + 1)) := by
    intro n; simp only [hf]; rw [pow_succ, Nat.factorial_succ]; push_cast
    field_simp
  have hnn : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  show f n ≤ f w
  rcases le_total n w with h | h
  · have up : ∀ d, ∀ n, n + d = w → f n ≤ f w := by
      intro d
      induction d with
      | zero => intro n hn; rw [show n = w by omega]
      | succ d ihd =>
        intro n hn
        have h1 := ihd (n + 1) (by omega)
        have h2 : f n ≤ f (n + 1) := by
          rw [hstep]
          have : (1 : ℝ) ≤ w / (n + 1) := by
            rw [le_div_iff₀ (by positivity)]
            have : (n : ℝ) + 1 ≤ w := by exact_mod_cast (show n + 1 ≤ w by omega)
            linarith
          nlinarith [hnn n]
        linarith
    exact up (w - n) n (by omega)
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ihn =>
      have : f (n + 1) ≤ f n := by
        rw [hstep]
        have : w / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (w : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        nlinarith [hnn n]
      linarith

/-- The probability of type `v` under independent labeling with `p i = w i / m`. -/
noncomputable def Q (m K : ℕ) (w v : Fin K → ℕ) : ℝ :=
  (cnt m K v : ℝ) * ∏ i, ((w i : ℝ) / m) ^ v i

theorem Q_nonneg (m K : ℕ) (w v : Fin K → ℕ) : 0 ≤ Q m K w v := by
  unfold Q; positivity

theorem Q_le (m K : ℕ) (hm : 0 < m) (w v : Fin K → ℕ) (hw : ∑ i, w i = m) :
    Q m K w v ≤ Q m K w w := by
  by_cases hv : ∑ i, v i = m
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hform : ∀ u : Fin K → ℕ, ∑ i, u i = m →
        Q m K w u = (m.factorial : ℝ) / (m : ℝ) ^ m * ∏ i, (w i : ℝ) ^ u i / (u i).factorial := by
      intro u hu
      have hc := cnt_mul_prod_factorial m K u hu
      have hcR : (cnt m K u : ℝ) * ∏ i, ((u i).factorial : ℝ) = m.factorial := by exact_mod_cast hc
      have hfac : (0 : ℝ) < ∏ i, ((u i).factorial : ℝ) :=
        Finset.prod_pos (fun i _ => by positivity)
      unfold Q
      have hcnt : (cnt m K u : ℝ) = m.factorial / ∏ i, ((u i).factorial : ℝ) := by
        field_simp; linarith
      rw [hcnt]
      have hpow : ∏ i, ((w i : ℝ) / m) ^ u i = (∏ i, (w i : ℝ) ^ u i) / (m : ℝ) ^ m := by
        simp_rw [div_pow]
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hu]
      rw [hpow, Finset.prod_div_distrib]
      field_simp
    rw [hform v hv, hform w hw]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => pow_div_factorial_le (w i) (v i))
  · unfold Q
    rw [cnt_eq_zero m K v hv]
    simp only [Nat.cast_zero, zero_mul]
    exact Q_nonneg m K w w

/-- Step 4: the type-class lower bound. -/
theorem Q_lower (m K : ℕ) (hm : 0 < m) (w : Fin K → ℕ) (hw : ∑ i, w i = m) :
    1 / ((m : ℝ) + 1) ^ K ≤ Q m K w w := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set p : Fin K → ℝ := fun i => (w i : ℝ) / m with hpdef
  have hp1 : ∑ i, p i = 1 := by
    have hwR : ∑ i, (w i : ℝ) = m := by exact_mod_cast hw
    simp only [hpdef]; rw [← Finset.sum_div, hwR, div_self hmR.ne']
  have h1 : ∑ c : Fin m → Fin K, ∏ x, p (c x) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin K) => p i)]
    simp [hp1]
  have h2 : ∀ c : Fin m → Fin K, ∏ x, p (c x) = ∏ i, p i ^ typeOf c i := by
    intro c
    rw [← Finset.prod_fiberwise univ c (fun x => p (c x))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.prod_const]
    rfl
  set T := Fintype.piFinset (fun _ : Fin K => range (m + 1)) with hT
  have hmaps : ∀ c ∈ (univ : Finset (Fin m → Fin K)), typeOf c ∈ T := by
    intro c _
    rw [hT, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc typeOf c i ≤ (univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have h3 : ∑ c : Fin m → Fin K, ∏ i, p i ^ typeOf c i = ∑ v ∈ T, Q m K w v := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]),
      Finset.sum_const, nsmul_eq_mul]
    rfl
  have hcardT : (T.card : ℝ) = ((m : ℝ) + 1) ^ K := by
    rw [hT, Fintype.card_piFinset]; simp
  have hsum : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ K * Q m K w w := by
    calc (1 : ℝ) = ∑ v ∈ T, Q m K w v := by rw [← h3, ← h1]; simp_rw [h2]
      _ ≤ ∑ v ∈ T, Q m K w w := Finset.sum_le_sum (fun v _ => Q_le m K hm w v hw)
      _ = ((m : ℝ) + 1) ^ K * Q m K w w := by rw [Finset.sum_const, nsmul_eq_mul, hcardT]
  rw [div_le_iff₀ (by positivity)]
  linarith



/-- **Lemma 1** (assembled).  `g` enumerates the set `W ⊆ G` of size `m`; labelings are
    `c : Fin m → Fin (k+1)` of type `w`; `S` is the joint character sum over all labelings of type `w`,
    and `S / cnt` is the average over a uniformly random partition of `W` with sizes `w`. -/
theorem lemma1 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 0 < m) (g : Fin m → G) (hg : Function.Injective g)
    (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = m) (M : ℕ) (hM : ∀ i, M ≤ w i)
    (χ : Fin (k + 1) → AddChar G ℂ) (hχ0 : χ 0 = 1) (i₀ : Fin (k + 1)) (hi₀ : χ i₀ ≠ 1)
    (hs : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m) :
    ‖∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), ∏ r, χ (c r) (g r)‖
        / (cnt m (k + 1) w : ℝ)
      ≤ ((m : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / m *
          ((m : ℝ) - (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ))) / 2) := by
  set W : Finset G := (univ : Finset (Fin m)).map ⟨g, hg⟩ with hW
  have hWcard : W.card = m := by simp [hW]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨ζ, hζ⟩ := exists_primRoot (m + 1) (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  set p : Fin (k + 1) → ℝ := fun i => (w i : ℝ) / m with hpdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp only [hpdef]; positivity
  have hp1 : ∑ i, p i = 1 := by
    have hwR : ∑ i, (w i : ℝ) = m := by exact_mod_cast hw
    simp only [hpdef]; rw [← Finset.sum_div, hwR, div_self hmR.ne']
  set μ : ℝ := (M : ℝ) / m with hμdef
  have hμ : ∀ i, μ ≤ p i := fun i => by
    simp only [hμdef, hpdef]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hM i) hmR.le
  have hsW : (Wᶜ.card : ℝ) ≤ W.card := by rw [hWcard]; exact hs
  set a : (Fin m → Fin (k + 1)) → ℂ := fun c => ∏ r, ((p (c r) : ℂ) * χ (c r) (g r)) with hadef
  set B : ℝ := Real.exp (-(μ * ((W.card : ℝ) - Wᶜ.card)) / 2) with hBdef
  have hpr : ∀ c : Fin m → Fin (k + 1), ∏ r, p (c r) = ∏ i, p i ^ typeOf c i := by
    intro c
    rw [← Finset.prod_fiberwise univ c (fun r => p (c r))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const]
    rfl
  have hB : ∀ j ∈ Fintype.piFinset (fun _ : Fin (k + 1) => range (m + 1)),
      ‖∑ c, a c * ∏ i, ζ ^ (j i * typeOf c i)‖ ≤ B := by
    intro j _
    have hfib : ∀ c : Fin m → Fin (k + 1), ∏ i, ζ ^ (j i * typeOf c i) = ∏ r, ζ ^ (j (c r)) := by
      intro c
      rw [← Finset.prod_fiberwise univ c (fun r => ζ ^ (j (c r)))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const,
        ← pow_mul]
      congr 1
    have hexp : ∑ c, a c * ∏ i, ζ ^ (j i * typeOf c i)
        = ∏ r, ∑ i, (p i : ℂ) * (ζ ^ j i * χ i (g r)) := by
      rw [Fintype.prod_sum (fun r i => (p i : ℂ) * (ζ ^ j i * χ i (g r)))]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hfib, hadef]
      simp only
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      ring
    rw [hexp, norm_prod]
    have hmap : ∏ r, ‖∑ i, (p i : ℂ) * (ζ ^ j i * χ i (g r))‖
        = ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (ζ ^ j i * χ i x)‖ := by
      rw [hW, Finset.prod_map]; rfl
    rw [hmap]
    exact torus_bound W p hp0 hp1 χ hχ0 i₀ hi₀ (fun i => ζ ^ j i)
      (fun i => by rw [norm_pow, hζ1, one_pow]) μ hμ hsW
  have he : ∀ (c : Fin m → Fin (k + 1)) (i : Fin (k + 1)), typeOf c i ≤ m := fun c i => by
    calc typeOf c i ≤ (univ : Finset (Fin m)).card := Finset.card_filter_le univ (fun r => c r = i)
      _ = m := by simp
  have hw' : ∀ i, w i ≤ m := fun i => by
    rw [← hw]; exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
  have hcb := coeff_bound hζ (Nat.lt_succ_self m) a typeOf w he hw' B hB
  set S := ∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), ∏ r, χ (c r) (g r)
    with hSdef
  set P : ℝ := ∏ i, p i ^ w i with hPdef
  have hfac : ∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), a c = (P : ℂ) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have htype := (Finset.mem_filter.mp hc).2
    rw [hadef]; simp only
    rw [Finset.prod_mul_distrib]
    congr 1
    have : ∏ r, p (c r) = P := by rw [hpr, htype]
    rw [← this]; push_cast; rfl
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hcb
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun i _ => pow_nonneg (hp0 i) _)
  rw [abs_of_nonneg hP0] at hcb
  have hQ := Q_lower m (k + 1) hm w hw
  have hQdef : Q m (k + 1) w w = (cnt m (k + 1) w : ℝ) * P := rfl
  rw [hQdef] at hQ
  have hK : (0 : ℝ) < ((m : ℝ) + 1) ^ (k + 1) := by positivity
  have hcP : 1 ≤ ((m : ℝ) + 1) ^ (k + 1) * ((cnt m (k + 1) w : ℝ) * P) := by
    rw [div_le_iff₀ hK] at hQ; linarith
  have hcnt : (0 : ℝ) < cnt m (k + 1) w := by
    rcases (Nat.cast_nonneg (cnt m (k + 1) w) : (0:ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← h] at hcP; simp at hcP; linarith
  rw [div_le_iff₀ hcnt]
  have hS0 : 0 ≤ ‖S‖ := norm_nonneg _
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖S‖ ≤ ‖S‖ * (((m : ℝ) + 1) ^ (k + 1) * ((cnt m (k + 1) w : ℝ) * P)) := by nlinarith
    _ = ((m : ℝ) + 1) ^ (k + 1) * (cnt m (k + 1) w : ℝ) * (P * ‖S‖) := by ring
    _ ≤ ((m : ℝ) + 1) ^ (k + 1) * (cnt m (k + 1) w : ℝ) * B := by
        apply mul_le_mul_of_nonneg_left hcb (by positivity)
    _ = _ := by rw [hBdef, hWcard, hμdef]; ring

#print axioms lemma1


/-! ## Lemma 2: zero-sum probabilities via character orthogonality -/

/-- The sum of the elements in class `i` of a labeling. -/
def blockSum {G : Type*} [AddCommGroup G] {m K : ℕ} (g : Fin m → G) (c : Fin m → Fin K) (i : Fin K) : G :=
  ∑ r ∈ univ.filter (fun r => c r = i), g r

/-- The joint character sum of Lemma 1. -/
def charSum {G : Type*} [AddCommGroup G] {m k : ℕ} (g : Fin m → G) (w : Fin (k + 1) → ℕ)
    (χ : Fin (k + 1) → AddChar G ℂ) : ℂ :=
  ∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), ∏ r, χ (c r) (g r)

theorem addChar_map_sum {G : Type*} [AddCommGroup G] {ι : Type*} [DecidableEq ι]
    (ψ : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    ψ (∑ r ∈ s, f r) = ∏ r ∈ s, ψ (f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem prod_blockChars {G : Type*} [AddCommGroup G] {m k : ℕ} (g : Fin m → G)
    (c : Fin m → Fin (k + 1)) (ψ : Fin k → AddChar G ℂ) :
    ∏ i : Fin k, ψ i (blockSum g c i.succ)
      = ∏ r, (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) (c r) (g r) := by
  rw [← Finset.prod_fiberwise univ c
    (fun r => (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) (c r) (g r))]
  rw [Fin.prod_univ_succ]
  have h0 : ∏ r ∈ univ.filter (fun r => c r = 0),
      (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) (c r) (g r) = 1 := by
    refine Finset.prod_eq_one (fun r hr => ?_)
    rw [(Finset.mem_filter.mp hr).2]; simp
  rw [h0, one_mul]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [blockSum, addChar_map_sum]
  refine Finset.prod_congr rfl (fun r hr => ?_)
  rw [(Finset.mem_filter.mp hr).2]; simp

#print axioms prod_blockChars


/-- Orthogonality applied to every block: counting the labelings whose blocks hit the targets. -/
theorem event_identity {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m k : ℕ}
    (g : Fin m → G) (w : Fin (k + 1) → ℕ) (h : Fin k → G) :
    (((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℂ) * (Fintype.card G : ℂ) ^ k
      = ∑ ψ : Fin k → AddChar G ℂ,
          (∏ i, ψ i (-h i)) * charSum g w (Fin.cons (1 : AddChar G ℂ) ψ) := by
  set F := univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w) with hF
  have hind : ∀ a b : G,
      (if a = b then (Fintype.card G : ℂ) else 0) = ∑ ψ : AddChar G ℂ, ψ a * ψ (-b) := by
    intro a b
    have : ∀ ψ : AddChar G ℂ, ψ a * ψ (-b) = ψ (a - b) := fun ψ => by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp_rw [this]
    rw [AddChar.sum_apply_eq_ite]
    simp [sub_eq_zero]
  have hstep : ∀ c : Fin m → Fin (k + 1),
      (if ∀ i : Fin k, blockSum g c i.succ = h i then (1 : ℂ) else 0) * (Fintype.card G : ℂ) ^ k
        = ∑ ψ : Fin k → AddChar G ℂ,
            (∏ i, ψ i (-h i)) * ∏ r, (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) (c r) (g r) := by
    intro c
    have h1 : (if ∀ i : Fin k, blockSum g c i.succ = h i then (1 : ℂ) else 0) * (Fintype.card G : ℂ) ^ k
        = ∏ i : Fin k, (if blockSum g c i.succ = h i then (Fintype.card G : ℂ) else 0) := by
      by_cases hall : ∀ i : Fin k, blockSum g c i.succ = h i
      · rw [if_pos hall, one_mul]
        rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i))]
        simp
      · rw [if_neg hall, zero_mul]
        push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    rw [h1]
    simp_rw [hind]
    rw [Fintype.prod_sum (fun (i : Fin k) (ψ : AddChar G ℂ) => ψ (blockSum g c i.succ) * ψ (-h i))]
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    rw [Finset.prod_mul_distrib, mul_comm, prod_blockChars]
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  rw [charSum, ← hF, Finset.mul_sum]

#print axioms event_identity


/-- **Lemma 2 (core).** If every nontrivial character tuple has average at most `β`, then the
    probability that all `k` conditioned blocks hit their targets is `n^{-k}` up to `(1 - n^{-k}) β`. -/
theorem lemma2_core {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m k : ℕ}
    (g : Fin m → G) (w : Fin (k + 1) → ℕ) (h : Fin k → G) (β : ℝ)
    (hcnt : 0 < cnt m (k + 1) w)
    (hβ : ∀ ψ : Fin k → AddChar G ℂ, ψ ≠ 1 →
      ‖charSum g w (Fin.cons (1 : AddChar G ℂ) ψ)‖ / (cnt m (k + 1) w : ℝ) ≤ β) :
    |((((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℝ) / (cnt m (k + 1) w : ℝ)
        - 1 / (Fintype.card G : ℝ) ^ k)|
      ≤ ((Fintype.card G : ℝ) ^ k - 1) / (Fintype.card G : ℝ) ^ k * β := by
  set n : ℕ := Fintype.card G with hndef
  have hn : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hcntR : (0 : ℝ) < cnt m (k + 1) w := by exact_mod_cast hcnt
  set E := ((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)) with hEdef
  have hid := event_identity g w h
  rw [← hEdef, Fintype.sum_eq_add_sum_compl 1] at hid
  have h1 : (Fin.cons (1 : AddChar G ℂ) (1 : Fin k → AddChar G ℂ) : Fin (k + 1) → AddChar G ℂ) = 1 := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  have hS1 : charSum g w (Fin.cons (1 : AddChar G ℂ) (1 : Fin k → AddChar G ℂ)) = cnt m (k + 1) w := by
    rw [h1, charSum]; simp [cnt]
  rw [hS1] at hid
  simp only [Pi.one_apply, AddChar.one_apply, Finset.prod_const_one, one_mul] at hid
  set R := ∑ ψ ∈ ({1} : Finset (Fin k → AddChar G ℂ))ᶜ,
      (∏ i, ψ i (-h i)) * charSum g w (Fin.cons (1 : AddChar G ℂ) ψ) with hRdef
  have hcard : (({1} : Finset (Fin k → AddChar G ℂ))ᶜ.card : ℝ) = (n : ℝ) ^ k - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fun, Fintype.card_fin,
      AddChar.card_eq]
    have : 1 ≤ (Fintype.card G) ^ k := Nat.one_le_pow _ _ hn
    rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_one]
  have hR : ‖R‖ ≤ ((n : ℝ) ^ k - 1) * (β * cnt m (k + 1) w) := by
    calc ‖R‖ ≤ ∑ ψ ∈ ({1} : Finset (Fin k → AddChar G ℂ))ᶜ,
          ‖(∏ i, ψ i (-h i)) * charSum g w (Fin.cons (1 : AddChar G ℂ) ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ ({1} : Finset (Fin k → AddChar G ℂ))ᶜ, β * cnt m (k + 1) w := by
          refine Finset.sum_le_sum (fun ψ hψ => ?_)
          rw [norm_mul, norm_prod]
          simp only [AddChar.norm_apply, Finset.prod_const_one, one_mul]
          have hne : ψ ≠ 1 := by simpa using hψ
          have := hβ ψ hne
          rwa [div_le_iff₀ hcntR] at this
      _ = ((n : ℝ) ^ k - 1) * (β * cnt m (k + 1) w) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  set x : ℝ := (E.card : ℝ) / cnt m (k + 1) w - 1 / (n : ℝ) ^ k with hxdef
  have hx : ((x * (cnt m (k + 1) w * (n : ℝ) ^ k) : ℝ) : ℂ) = R := by
    have hxr : x * (cnt m (k + 1) w * (n : ℝ) ^ k) = (E.card : ℝ) * (n : ℝ) ^ k - cnt m (k + 1) w := by
      rw [hxdef]; field_simp
    rw [hxr]; push_cast
    linear_combination hid
  have hpos : (0 : ℝ) < cnt m (k + 1) w * (n : ℝ) ^ k := mul_pos hcntR hnR
  have hnorm : |x| * (cnt m (k + 1) w * (n : ℝ) ^ k) = ‖R‖ := by
    rw [← hx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  have : |x| ≤ ((n : ℝ) ^ k - 1) * β / (n : ℝ) ^ k := by
    rw [le_div_iff₀ hnR]
    have h2 : |x| * (cnt m (k + 1) w * (n : ℝ) ^ k) ≤ ((n : ℝ) ^ k - 1) * β * cnt m (k + 1) w := by
      rw [hnorm]; linarith
    nlinarith
  calc |x| ≤ ((n : ℝ) ^ k - 1) * β / (n : ℝ) ^ k := this
    _ = ((n : ℝ) ^ k - 1) / (n : ℝ) ^ k * β := by ring

#print axioms lemma2_core


theorem cnt_pos (m K : ℕ) (hm : 0 < m) (w : Fin K → ℕ) (hw : ∑ i, w i = m) : 0 < cnt m K w := by
  have hQ := Q_lower m K hm w hw
  have hpos : (0 : ℝ) < Q m K w w := lt_of_lt_of_le (by positivity) hQ
  by_contra h0
  push Not at h0
  have : cnt m K w = 0 := by omega
  simp [Q, this] at hpos

/-- **Lemma 2.** For a uniformly random partition of `W = g(Fin m)` into classes of sizes `w`
    (class `0` free), the probability that classes `1, …, k` have prescribed sums `h` is
    `n^{-k}` up to a relative error controlled by Lemma 1. -/
theorem lemma2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 0 < m) (g : Fin m → G) (hg : Function.Injective g)
    (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = m) (M : ℕ) (hM : ∀ i, M ≤ w i)
    (hs : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m) (h : Fin k → G) :
    |((((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℝ) / (cnt m (k + 1) w : ℝ)
        - 1 / (Fintype.card G : ℝ) ^ k)|
      ≤ ((Fintype.card G : ℝ) ^ k - 1) / (Fintype.card G : ℝ) ^ k *
        (((m : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / m *
          ((m : ℝ) - (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ))) / 2)) := by
  apply lemma2_core g w h _ (cnt_pos m (k + 1) hm w hw)
  intro ψ hψ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  have hχ0 : (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) 0 = 1 := by simp
  have hχi : (Fin.cons (1 : AddChar G ℂ) ψ : Fin (k + 1) → AddChar G ℂ) i.succ ≠ 1 := by simpa using hi
  exact lemma1 hm g hg w hw M hM _ hχ0 i.succ hχi hs

#print axioms lemma2


/-! ## Lemma 3 (swap bound) -/

theorem typeOf_comp_perm {m K : ℕ} (c : Fin m → Fin K) (σ : Equiv.Perm (Fin m)) :
    typeOf (c ∘ σ) = typeOf c := by
  funext i
  simp only [typeOf, Finset.card_filter, Function.comp]
  exact Equiv.sum_comp σ (fun r => if c r = i then 1 else 0)

theorem blockSum_eq_sum_ite {G : Type*} [AddCommGroup G] {m K : ℕ} (g : Fin m → G)
    (c : Fin m → Fin K) (i : Fin K) :
    blockSum g c i = ∑ r, if c r = i then g r else 0 := by
  rw [blockSum, Finset.sum_filter]

theorem blockSum_swap {G : Type*} [AddCommGroup G] {m K : ℕ} (g : Fin m → G)
    (c : Fin m → Fin K) (t p : Fin K) (htp : t ≠ p) (x y : Fin m) (hx : c x = t) (hy : c y = p) :
    blockSum g (c ∘ Equiv.swap x y) t = blockSum g c t - g x + g y := by
  have hxy : x ≠ y := by intro h; rw [h] at hx; exact htp (hx.symm.trans hy)
  rw [blockSum_eq_sum_ite, blockSum_eq_sum_ite]
  have hre : (∑ r, if (c ∘ Equiv.swap x y) r = t then g r else 0)
      = ∑ r, if c r = t then g (Equiv.swap x y r) else 0 := by
    rw [← Equiv.sum_comp (Equiv.swap x y)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [Function.comp, Equiv.swap_apply_self]
  rw [hre]
  have hdiff : (∑ r, if c r = t then g (Equiv.swap x y r) else 0)
      - (∑ r, if c r = t then g r else 0) = g y - g x := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x]
    · simp [hx, Equiv.swap_apply_left]
    · intro r _ hrx
      by_cases hry : r = y
      · subst hry; simp [hy, Ne.symm htp]
      · simp [Equiv.swap_apply_of_ne_of_ne hrx hry]
    · simp
  rw [sub_eq_iff_eq_add] at hdiff
  rw [hdiff]
  abel

#print axioms blockSum_swap


/-- **Swap bound.** Among labelings in a swap-closed family `T`, those whose class `t` hits a
    target are a `1/b` fraction at most, where `b` is the size of another class `p`. -/
theorem swap_bound {G : Type*} [AddCommGroup G] [DecidableEq G] {m K : ℕ}
    (g : Fin m → G) (hg : Function.Injective g)
    (T : Finset (Fin m → Fin K)) (hT : ∀ c ∈ T, ∀ x y, c ∘ Equiv.swap x y ∈ T)
    (t p : Fin K) (htp : t ≠ p) (a b : ℕ)
    (ha : ∀ c ∈ T, typeOf c t = a) (hb : ∀ c ∈ T, typeOf c p = b) (hapos : 0 < a)
    (Q : (Fin m → Fin K) → Prop) [DecidablePred Q]
    (hQ : ∀ c x y, c x = t → c y = p → (Q (c ∘ Equiv.swap x y) ↔ Q c)) (h : G) :
    (T.filter (fun c => Q c ∧ blockSum g c t = h)).card * b ≤ (T.filter Q).card := by
  set Good := T.filter (fun c => Q c ∧ blockSum g c t = h) with hGood
  set D := (Good ×ˢ (univ ×ˢ univ : Finset (Fin m × Fin m))).filter
    (fun z => z.1 z.2.1 = t ∧ z.1 z.2.2 = p) with hDdef
  set f : (Fin m → Fin K) × (Fin m × Fin m) → (Fin m → Fin K) :=
    fun z => z.1 ∘ Equiv.swap z.2.1 z.2.2 with hf
  have hD : D.card = Good.card * (a * b) := by
    have hfib' : ∀ c ∈ Good,
        ((univ ×ˢ univ : Finset (Fin m × Fin m)).filter (fun xy => c xy.1 = t ∧ c xy.2 = p)).card
          = a * b := by
      intro c hc
      have hcT : c ∈ T := (Finset.mem_filter.mp hc).1
      have hprod : (univ ×ˢ univ : Finset (Fin m × Fin m)).filter (fun xy => c xy.1 = t ∧ c xy.2 = p)
          = (univ.filter (fun x => c x = t)) ×ˢ (univ.filter (fun y => c y = p)) := by
        ext ⟨x, y⟩; simp
      rw [hprod, Finset.card_product]
      have h1 := ha c hcT
      have h2 := hb c hcT
      simp only [typeOf] at h1 h2
      rw [h1, h2]
    rw [hDdef, Finset.card_filter, Finset.sum_product]
    rw [Finset.card_eq_sum_ones Good, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [← hfib' c hc, Finset.card_filter, one_mul]
  have hswap2 : ∀ (c : Fin m → Fin K) (x y : Fin m), (c ∘ Equiv.swap x y) ∘ Equiv.swap x y = c := by
    intro c x y; funext r; simp [Function.comp, Equiv.swap_apply_self]
  have himg : D.image f ⊆ T.filter Q := by
    intro c' hc'
    obtain ⟨⟨c, x, y⟩, hz, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨hzP, hxt, hyp⟩ := Finset.mem_filter.mp hz
    have hcG : c ∈ Good := (Finset.mem_product.mp hzP).1
    obtain ⟨hcT, hQc, _⟩ := Finset.mem_filter.mp hcG
    exact Finset.mem_filter.mpr ⟨hT c hcT x y, (hQ c x y hxt hyp).mpr hQc⟩
  have hfib : ∀ c' ∈ D.image f, (D.filter (fun z => f z = c')).card ≤ a := by
    intro c' hc'
    have hc'T : c' ∈ T := (Finset.mem_filter.mp (himg hc')).1
    calc (D.filter (fun z => f z = c')).card ≤ (univ.filter (fun y => c' y = t)).card := by
          apply Finset.card_le_card_of_injOn (fun z => z.2.2)
          · intro z hz
            obtain ⟨hzD, hfz⟩ := Finset.mem_filter.mp hz
            obtain ⟨_, hxt, _⟩ := Finset.mem_filter.mp hzD
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            rw [← hfz]
            simp [hf, Equiv.swap_apply_right, hxt]
          · intro z1 hz1 z2 hz2 heq
            obtain ⟨hz1D, hf1⟩ := Finset.mem_filter.mp hz1
            obtain ⟨hz2D, hf2⟩ := Finset.mem_filter.mp hz2
            obtain ⟨hz1P, hx1, hy1⟩ := Finset.mem_filter.mp hz1D
            obtain ⟨hz2P, hx2, hy2⟩ := Finset.mem_filter.mp hz2D
            have hc1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz1P).1).2.2
            have hc2 := (Finset.mem_filter.mp (Finset.mem_product.mp hz2P).1).2.2
            obtain ⟨c1, x1, y1⟩ := z1
            obtain ⟨c2, x2, y2⟩ := z2
            simp only at heq hf1 hf2 hx1 hy1 hx2 hy2 hc1 hc2
            subst heq
            have e1 := blockSum_swap g c1 t p htp x1 y1 hx1 hy1
            have e2 := blockSum_swap g c2 t p htp x2 y1 hx2 hy2
            simp only [hf] at hf1 hf2
            rw [hf1] at e1
            rw [hf2] at e2
            rw [hc1] at e1
            rw [hc2] at e2
            have hgx : g x1 = g x2 := by
              have := e1.symm.trans e2
              have h3 : h - g x1 = h - g x2 := by
                have := congrArg (fun v => v - g y1) this
                simpa using this
              have := congrArg (fun v => h - v) h3
              simpa using this
            have hx : x1 = x2 := hg hgx
            subst hx
            have : c1 = c2 := by
              rw [← hswap2 c1 x1 y1, ← hswap2 c2 x1 y1, hf1, hf2]
            rw [this]
      _ = a := ha c' hc'T
  have hle := Finset.card_le_mul_card_image D a hfib
  have h2 := Finset.card_le_card himg
  rw [hD] at hle
  have : a * (Good.card * b) ≤ a * (T.filter Q).card := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hapos

#print axioms swap_bound


theorem blockSum_swap_other {G : Type*} [AddCommGroup G] {m K : ℕ} (g : Fin m → G)
    (c : Fin m → Fin K) (t p i : Fin K) (hit : i ≠ t) (hip : i ≠ p) (x y : Fin m)
    (hx : c x = t) (hy : c y = p) :
    blockSum g (c ∘ Equiv.swap x y) i = blockSum g c i := by
  rw [blockSum_eq_sum_ite, blockSum_eq_sum_ite]
  rw [← Equiv.sum_comp (Equiv.swap x y)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [Function.comp, Equiv.swap_apply_self]
  by_cases hrx : r = x
  · subst hrx; simp [hx, Ne.symm hit]
  · by_cases hry : r = y
    · subst hry; simp [hy, Ne.symm hip]
    · simp [Equiv.swap_apply_of_ne_of_ne hrx hry]

/-- **Swap bound (used in Lemma 3).** For labelings of type `w`, the number hitting prescribed
    sums on a set `S` of nonempty classes, all different from `p`, times `w p ^ |S|`, is at most
    the number of all labelings of type `w`. -/
theorem swap_bound_iter {G : Type*} [AddCommGroup G] [DecidableEq G] {m K : ℕ}
    (g : Fin m → G) (hg : Function.Injective g) (w : Fin K → ℕ) (p : Fin K) (h : Fin K → G)
    (S : Finset (Fin K)) (hpS : p ∉ S) (hS : ∀ i ∈ S, 0 < w i) :
    ((univ.filter (fun c : Fin m → Fin K => typeOf c = w)).filter
        (fun c => ∀ i ∈ S, blockSum g c i = h i)).card * (w p) ^ S.card
      ≤ cnt m K w := by
  set T := univ.filter (fun c : Fin m → Fin K => typeOf c = w) with hTdef
  have hT : ∀ c ∈ T, ∀ x y, c ∘ Equiv.swap x y ∈ T := by
    intro c hc x y
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [typeOf_comp_perm, hc]
  induction S using Finset.induction_on with
  | empty => simp [cnt, hTdef]
  | insert t S' htS' ih =>
    have hpS' : p ∉ S' := fun h' => hpS (Finset.mem_insert_of_mem h')
    have htp : t ≠ p := fun h' => hpS (h' ▸ Finset.mem_insert_self t S')
    have ih' := ih hpS' (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have hsw := swap_bound g hg T hT t p htp (w t) (w p)
      (fun c hc => by simp only [hTdef, Finset.mem_filter] at hc; rw [hc.2])
      (fun c hc => by simp only [hTdef, Finset.mem_filter] at hc; rw [hc.2])
      (hS t (Finset.mem_insert_self t S'))
      (fun c => ∀ i ∈ S', blockSum g c i = h i)
      (by
        intro c x y hx hy
        constructor
        · intro H i hi
          have hit : i ≠ t := fun e => htS' (e ▸ hi)
          have hip : i ≠ p := fun e => hpS' (e ▸ hi)
          rw [← blockSum_swap_other g c t p i hit hip x y hx hy]; exact H i hi
        · intro H i hi
          have hit : i ≠ t := fun e => htS' (e ▸ hi)
          have hip : i ≠ p := fun e => hpS' (e ▸ hi)
          rw [blockSum_swap_other g c t p i hit hip x y hx hy]; exact H i hi)
      (h t)
    have hfilt : T.filter (fun c => ∀ i ∈ insert t S', blockSum g c i = h i)
        = T.filter (fun c => (∀ i ∈ S', blockSum g c i = h i) ∧ blockSum g c t = h t) := by
      refine Finset.filter_congr (fun c _ => ?_)
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hfilt, Finset.card_insert_of_notMem htS', pow_succ]
    calc _ = (T.filter (fun c => (∀ i ∈ S', blockSum g c i = h i) ∧ blockSum g c t = h t)).card
            * w p * w p ^ S'.card := by ring
      _ ≤ (T.filter (fun c => ∀ i ∈ S', blockSum g c i = h i)).card * w p ^ S'.card :=
          Nat.mul_le_mul_right _ hsw
      _ ≤ cnt m K w := ih'

#print axioms swap_bound_iter


/-! ## From random orderings to random labelings -/

theorem exists_perm_of_typeOf_eq {m K : ℕ} (c c' : Fin m → Fin K) (h : typeOf c = typeOf c') :
    ∃ π : Equiv.Perm (Fin m), ∀ x, c' (π x) = c x := by
  have hf : ∀ j, Fintype.card {x // c x = j} = Fintype.card {x // c' x = j} := by
    intro j
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun h j
  exact ⟨Equiv.ofFiberEquiv (fun j => Fintype.equivOfCardEq (hf j)),
    fun x => Equiv.ofFiberEquiv_map _ x⟩

/-- The labeling of group elements induced by an ordering `σ` and a labeling `L` of positions:
    the class of `e x` is the class of its position. -/
def posLabel {G : Type*} {n K : ℕ} (e : Fin n ≃ G) (L : Fin n → Fin K) (σ : Fin n ≃ G) :
    Fin n → Fin K :=
  fun x => L (σ.symm (e x))

theorem typeOf_posLabel {G : Type*} {n K : ℕ} (e : Fin n ≃ G) (L : Fin n → Fin K) (σ : Fin n ≃ G) :
    typeOf (posLabel e L σ) = typeOf L := by
  have : posLabel e L σ = L ∘ (e.trans σ.symm) := by funext x; rfl
  rw [this, typeOf_comp_perm]

theorem blockSum_posLabel {G : Type*} [AddCommGroup G] {n K : ℕ} (e : Fin n ≃ G)
    (L : Fin n → Fin K) (σ : Fin n ≃ G) (j : Fin K) :
    blockSum e (posLabel e L σ) j = ∑ q ∈ univ.filter (fun q => L q = j), σ q := by
  rw [blockSum_eq_sum_ite, Finset.sum_filter]
  rw [← Equiv.sum_comp (σ.trans e.symm)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp [posLabel]

theorem fiber_card_le {G : Type*} [Fintype G] [DecidableEq G] {n K : ℕ} (e : Fin n ≃ G)
    (L : Fin n → Fin K) (c c' : Fin n → Fin K) (h : typeOf c = typeOf c') :
    (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = c)).card
      ≤ (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = c')).card := by
  obtain ⟨π, hπ⟩ := exists_perm_of_typeOf_eq c' c h.symm
  -- hπ : ∀ x, c (π x) = c' x
  set Φ : (Fin n ≃ G) → (Fin n ≃ G) := fun σ => (e.symm.trans (π.trans (e.trans σ.symm))).symm
    with hΦ
  apply Finset.card_le_card_of_injOn Φ
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    funext x
    simp only [posLabel, hΦ, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← hπ x, ← hσ]
    rfl
  · intro σ1 _ σ2 _ heq
    simp only [hΦ] at heq
    have h2 := congrArg Equiv.symm heq
    simp only [Equiv.symm_symm] at h2
    apply Equiv.symm_bijective.injective
    refine Equiv.ext (fun y => ?_)
    have := congrArg (fun f => f (e (π.symm (e.symm y)))) (congrArg DFunLike.coe h2)
    simpa using this

theorem fiber_card_eq {G : Type*} [Fintype G] [DecidableEq G] {n K : ℕ} (e : Fin n ≃ G)
    (L : Fin n → Fin K) (c c' : Fin n → Fin K) (h : typeOf c = typeOf c') :
    (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = c)).card
      = (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = c')).card :=
  le_antisymm (fiber_card_le e L c c' h) (fiber_card_le e L c' c h.symm)

#print axioms fiber_card_eq


/-- **Bridge.** For any event `E` about labelings, the proportion of orderings `σ` whose induced
    labeling satisfies `E` equals the proportion of labelings of type `typeOf L` satisfying `E`. -/
theorem ordering_to_labeling {G : Type*} [Fintype G] [DecidableEq G] {n K : ℕ} (e : Fin n ≃ G)
    (L : Fin n → Fin K) (E : (Fin n → Fin K) → Prop) [DecidablePred E] :
    (univ.filter (fun σ : Fin n ≃ G => E (posLabel e L σ))).card * cnt n K (typeOf L)
      = ((univ.filter (fun c : Fin n → Fin K => typeOf c = typeOf L)).filter E).card
          * Fintype.card (Fin n ≃ G) := by
  set T := univ.filter (fun c : Fin n → Fin K => typeOf c = typeOf L) with hT
  set F := (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = L)).card with hF
  have hfib : ∀ c ∈ T, (univ.filter (fun σ : Fin n ≃ G => posLabel e L σ = c)).card = F := by
    intro c hc
    exact fiber_card_eq e L c L (Finset.mem_filter.mp hc).2
  have h1 : (univ.filter (fun σ : Fin n ≃ G => E (posLabel e L σ))).card = (T.filter E).card * F := by
    rw [Finset.card_eq_sum_card_fiberwise (f := posLabel e L) (t := T.filter E)]
    · rw [Finset.card_eq_sum_ones (T.filter E), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcE := (Finset.mem_filter.mp hc).2
      have hcT := (Finset.mem_filter.mp hc).1
      rw [Finset.filter_filter, one_mul, ← hfib c hcT]
      congr 1
      refine Finset.filter_congr (fun σ _ => ?_)
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hcE, h⟩
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, typeOf_posLabel e L σ⟩, ?_⟩
      exact (Finset.mem_filter.mp hσ).2
  have h2 : Fintype.card (Fin n ≃ G) = cnt n K (typeOf L) * F := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := posLabel e L) (t := T)]
    · rw [show cnt n K (typeOf L) = T.card from rfl, Finset.card_eq_sum_ones T, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [one_mul, hfib c hc]
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, typeOf_posLabel e L σ⟩
  rw [h1, h2]
  ring

#print axioms ordering_to_labeling


/-! ## Partial sums and blocks -/

/-- Number of chosen times strictly before position `q`. -/
def cntBelow {n : ℕ} (K : Finset (Fin n)) (q : Fin n) : ℕ := (K.filter (· < q)).card

/-- Partial sum `σ 0 + ⋯ + σ k`. -/
def psum {G : Type*} [AddCommGroup G] {n : ℕ} (σ : Fin n → G) (k : Fin n) : G :=
  ∑ q ∈ univ.filter (fun q => q ≤ k), σ q

theorem le_iff_cntBelow {n : ℕ} (K : Finset (Fin n)) {k : Fin n} (hk : k ∈ K) (q : Fin n) :
    q ≤ k ↔ cntBelow K q ≤ cntBelow K k := by
  constructor
  · intro hqk
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hqk⟩
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : insert k (K.filter (· < k)) ⊆ K.filter (· < q) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨hxK, hxk⟩
      · exact ⟨hk, hlt⟩
      · exact ⟨hxK, lt_trans hxk hlt⟩
    have hnot : k ∉ K.filter (· < k) := by simp
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    simp only [cntBelow] at h
    omega

theorem cntBelow_lt {n : ℕ} (K : Finset (Fin n)) {k : Fin n} (hk : k ∈ K) : cntBelow K k < K.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h hk
  simp at this

theorem cntBelow_le {n : ℕ} (K : Finset (Fin n)) (q : Fin n) : cntBelow K q ≤ K.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem cntBelow_strictMono {n : ℕ} (K : Finset (Fin n)) {k k' : Fin n} (hk : k ∈ K) (hk' : k' ∈ K)
    (h : k < k') : cntBelow K k < cntBelow K k' := by
  have h1 := (le_iff_cntBelow K hk' k).mp h.le
  have h2 : cntBelow K k ≠ cntBelow K k' := by
    intro heq
    have := (le_iff_cntBelow K hk k').mpr (le_of_eq heq.symm)
    exact absurd (le_antisymm this h.le) (ne_of_gt h)
  omega

theorem cntBelow_surj {n : ℕ} (K : Finset (Fin n)) (j : ℕ) (hj : j < K.card) :
    ∃ k ∈ K, cntBelow K k = j := by
  have hinj : Set.InjOn (cntBelow K) K := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (ne_of_lt (cntBelow_strictMono K ha hb h))
    · exact h
    · exact absurd hab (ne_of_gt (cntBelow_strictMono K hb ha h))
  have hmaps : ∀ k ∈ K, cntBelow K k ∈ range K.card := fun k hk => Finset.mem_range.mpr (cntBelow_lt K hk)
  have himg : K.image (cntBelow K) = range K.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps k hk
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have : j ∈ K.image (cntBelow K) := by rw [himg]; exact Finset.mem_range.mpr hj
  obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp this
  exact ⟨k, hk, hkj⟩

/-- Partial sums are constant on `K` exactly when each intermediate block sums to zero. -/
theorem const_iff_blocks {G : Type*} [AddCommGroup G] {n : ℕ} (σ : Fin n → G) (K : Finset (Fin n)) :
    (∀ k ∈ K, ∀ k' ∈ K, psum σ k = psum σ k') ↔
      (∀ j, 1 ≤ j → j < K.card → ∑ q ∈ univ.filter (fun q => cntBelow K q = j), σ q = 0) := by
  set F : ℕ → G := fun i => ∑ q ∈ univ.filter (fun q => cntBelow K q ≤ i), σ q with hF
  have hpsum : ∀ k ∈ K, psum σ k = F (cntBelow K k) := by
    intro k hk
    simp only [psum, hF]
    exact Finset.sum_congr (Finset.filter_congr (fun q _ => le_iff_cntBelow K hk q)) (fun _ _ => rfl)
  have hstep : ∀ j, F (j + 1) = F j + ∑ q ∈ univ.filter (fun q => cntBelow K q = j + 1), σ q := by
    intro j
    simp only [hF]
    rw [← Finset.sum_union]
    · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  constructor
  · intro H j hj1 hjr
    obtain ⟨k, hk, hkj⟩ := cntBelow_surj K j hjr
    obtain ⟨k', hk', hk'j⟩ := cntBelow_surj K (j - 1) (by omega)
    have := H k hk k' hk'
    rw [hpsum k hk, hpsum k' hk', hkj, hk'j] at this
    have hs := hstep (j - 1)
    rw [show j - 1 + 1 = j by omega] at hs
    rw [hs] at this
    have := congrArg (fun v => v - F (j - 1)) this
    simpa using this
  · intro H
    have hconst : ∀ i, i < K.card → F i = F 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [hstep i, H (i + 1) (by omega) hi, add_zero]
        exact ih (by omega)
    intro k hk k' hk'
    rw [hpsum k hk, hpsum k' hk', hconst _ (cntBelow_lt K hk), hconst _ (cntBelow_lt K hk')]

#print axioms const_iff_blocks


/-- The position labeling for a set `K` of `k+1` chosen times: block index `cntBelow mod (k+1)`,
    so the complement (before the first time and after the last) is class `0`. -/
def Llab {n k : ℕ} (K : Finset (Fin n)) : Fin n → Fin (k + 1) :=
  fun q => ⟨cntBelow K q % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem Llab_eq_succ_iff {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (q : Fin n) (i : Fin k) :
    Llab (k := k) K q = i.succ ↔ cntBelow K q = i.val + 1 := by
  have hle := cntBelow_le K q
  rw [hK] at hle
  simp only [Llab, Fin.ext_iff, Fin.val_succ]
  constructor
  · intro h
    rcases Nat.lt_or_ge (cntBelow K q) (k + 1) with h1 | h1
    · rwa [Nat.mod_eq_of_lt h1] at h
    · have : cntBelow K q = k + 1 := le_antisymm hle h1
      rw [this, Nat.mod_self] at h; omega
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega)]

/-- The collision event at `K`, written as zero block sums of the induced labeling. -/
theorem collision_iff {G : Type*} [AddCommGroup G] {n k : ℕ} (e : Fin n ≃ G) (K : Finset (Fin n))
    (hK : K.card = k + 1) (σ : Fin n ≃ G) :
    (∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b) ↔
      ∀ i : Fin k, blockSum e (posLabel e (Llab (k := k) K) σ) i.succ = 0 := by
  rw [const_iff_blocks]
  simp_rw [blockSum_posLabel]
  constructor
  · intro H i
    have := H (i.val + 1) (by omega) (by rw [hK]; omega)
    rw [← this]
    exact Finset.sum_congr (Finset.filter_congr (fun q _ => Llab_eq_succ_iff K hK q i)) (fun _ _ => rfl)
  · intro H j hj1 hjr
    rw [hK] at hjr
    have := H ⟨j - 1, by omega⟩
    rw [← this]
    refine Finset.sum_congr (Finset.filter_congr (fun q _ => ?_)) (fun _ _ => rfl)
    rw [Llab_eq_succ_iff K hK q ⟨j - 1, by omega⟩]
    simp only
    omega

/-- **Collision probability in labeling form.** -/
theorem collision_prob {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (K : Finset (Fin n)) (hK : K.card = k + 1) :
    ((univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
      = (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf (Llab (k := k) K))).filter
          (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 1) (typeOf (Llab (k := k) K)) := by
  have hbr := ordering_to_labeling e (Llab (k := k) K)
    (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)
  have hfilt : univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)
      = univ.filter (fun σ : Fin n ≃ G =>
          ∀ i : Fin k, blockSum e (posLabel e (Llab (k := k) K) σ) i.succ = 0) :=
    Finset.filter_congr (fun σ _ => collision_iff e K hK σ)
  rw [hfilt]
  have hcnt : 0 < cnt n (k + 1) (typeOf (Llab (k := k) K)) := by
    apply Finset.card_pos.mpr
    exact ⟨Llab K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hord : 0 < Fintype.card (Fin n ≃ G) := Fintype.card_pos_iff.mpr ⟨e⟩
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast hbr

#print axioms collision_prob


theorem bonferroni_identity (H R : ℕ) (hH : 1 ≤ H) :
    (∑ r ∈ Icc 1 R, (-1 : ℤ) ^ (r - 1) * (H.choose r : ℤ))
      = 1 - (-1 : ℤ) ^ R * ((H - 1).choose R : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, H = m + 1 := ⟨H - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel,
      Nat.choose_succ_succ']
    push_cast
    ring

/-! ## Per-ordering identities -/

/-- `H σ g`: how many partial sums equal `g`. -/
def Hcount {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) (g : G) : ℕ :=
  (univ.filter (fun k => psum σ k = g)).card

/-- `A σ r`: the number of `r`-sets of times on which the partial sums are constant. -/
def Acount {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) (r : ℕ) : ℕ :=
  (((univ : Finset (Fin n)).powersetCard r).filter
    (fun K => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)).card

/-- Number of distinct partial sums. -/
def Ndist {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) : ℕ :=
  (univ.image (psum σ)).card

theorem sum_choose_H {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (r : ℕ) (hr : 1 ≤ r) :
    ∑ g, (Hcount σ g).choose r = Acount σ r := by
  have hset : ((univ : Finset (Fin n)).powersetCard r).filter
      (fun K => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)
      = (univ : Finset G).biUnion (fun g => (univ.filter (fun k => psum σ k = g)).powersetCard r) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.subset_univ]
    constructor
    · rintro ⟨hc, hK⟩
      obtain ⟨a, ha⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨psum σ a, ?_, hc⟩
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hK b hb a ha
    · rintro ⟨g, hsub, hc⟩
      refine ⟨hc, fun a ha b hb => ?_⟩
      have h1 := hsub ha
      have h2 := hsub hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1, h2]
  have hdisj : Set.PairwiseDisjoint (univ : Finset G)
      (fun g => (univ.filter (fun k => psum σ k = g)).powersetCard r) := by
    intro g _ g' _ hgg'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK hK'
    rw [Finset.mem_powersetCard] at hK hK'
    obtain ⟨a, ha⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hK.1 ha
    have h2 := hK'.1 ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hgg' (h1.symm.trans h2)
  rw [Acount, hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.card_powersetCard]
  rfl

theorem Ndist_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) :
    Ndist σ = (univ.filter (fun g => 1 ≤ Hcount σ g)).card := by
  rw [Ndist]
  congr 1
  ext g
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show 0 < (univ.filter (fun k => psum σ k = g)).card
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  · intro h
    have h1 : 0 < (univ.filter (fun k => psum σ k = g)).card := (Finset.mem_filter.mp h).2
    obtain ⟨k, hk⟩ := Finset.card_pos.mp h1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩

/-- **Pointwise Bonferroni.** -/
theorem pointwise_bonferroni {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (R : ℕ) (hR : 1 ≤ R) :
    |(Ndist σ : ℝ) - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount σ r : ℝ)| ≤ Acount σ R := by
  have hA : ∀ r ∈ Icc 1 R, (Acount σ r : ℝ) = ∑ g, ((Hcount σ g).choose r : ℝ) := by
    intro r hr
    rw [← sum_choose_H σ r (Finset.mem_Icc.mp hr).1]
    push_cast; rfl
  rw [Finset.sum_congr rfl (fun r hr => by rw [hA r hr]), Ndist_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  -- per g: 1[H ≥ 1] - Σ_r (-1)^(r-1) C(H,r) = (-1)^R C(H-1,R) [H ≥ 1], and 0 if H = 0
  have hper : ∀ g, ((if 1 ≤ Hcount σ g then 1 else 0 : ℝ)
      - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((Hcount σ g).choose r : ℝ))
      = (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0) := by
    intro g
    by_cases hH : 1 ≤ Hcount σ g
    · have hb := bonferroni_identity (Hcount σ g) R hH
      have hbR : (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((Hcount σ g).choose r : ℝ))
          = 1 - (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) := by
        exact_mod_cast hb
      rw [if_pos hH, hbR]; ring
    · have h0 : Hcount σ g = 0 := by omega
      rw [if_neg hH, h0]
      simp only [mul_zero, sub_zero]
      rw [Finset.sum_eq_zero]
      · simp
      · intro r hr
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hr).1; omega)]
        simp
  have hcard : ((univ.filter (fun g => 1 ≤ Hcount σ g)).card : ℝ)
      = ∑ g, (if 1 ≤ Hcount σ g then 1 else 0 : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun g _ => hper g)]
  calc |∑ g, (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0)|
      ≤ ∑ g, |(-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, ((Hcount σ g).choose R : ℝ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        have hmono : (Hcount σ g - 1).choose R ≤ (Hcount σ g).choose R :=
          Nat.choose_le_choose R (Nat.sub_le _ _)
        split_ifs <;> simp <;> exact_mod_cast hmono
    _ = Acount σ R := by rw [← sum_choose_H σ R hR]; push_cast; rfl

#print axioms pointwise_bonferroni


/-! ## Averaging over orderings -/

/-- Expected number of distinct partial sums over orderings `Fin n ≃ G`. -/
noncomputable def EN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G)

/-- `C_r`: expected number of `r`-sets of times with constant partial sums. -/
noncomputable def Cr (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n r : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (Acount (σ : Fin n → G) r : ℝ)) / Fintype.card (Fin n ≃ G)

theorem averaged_bonferroni (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) (hR : 1 ≤ R) :
    |EN G n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r| ≤ Cr G n R := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : EN G n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r
      = (∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount (σ : Fin n → G) r : ℝ)))
        / Fintype.card (Fin n ≃ G) := by
    simp only [EN, Cr, Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsplit, abs_div, abs_of_pos hpos, Cr, div_le_div_iff_of_pos_right hpos]
  calc _ ≤ ∑ σ : Fin n ≃ G, |(Ndist (σ : Fin n → G) : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount (σ : Fin n → G) r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun σ _ => pointwise_bonferroni (σ : Fin n → G) R hR)

/-- `C_r` as a sum of collision probabilities over the `r`-sets of times. -/
theorem Cr_eq_sum (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n r : ℕ) :
    Cr G n r = ∑ K ∈ (univ : Finset (Fin n)).powersetCard r,
      ((univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K,
          psum (σ : Fin n → G) a = psum (σ : Fin n → G) b)).card : ℝ)
        / Fintype.card (Fin n ≃ G) := by
  rw [Cr, ← Finset.sum_div]
  congr 1
  simp only [Acount, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]

#print axioms averaged_bonferroni
#print axioms Cr_eq_sum


/-! ## Crude bound for every set of times -/

theorem sum_blockSum {G : Type*} [AddCommGroup G] {m K : ℕ} (g : Fin m → G) (c : Fin m → Fin K) :
    ∑ i, blockSum g c i = ∑ r, g r := by
  simp only [blockSum]
  exact Finset.sum_fiberwise univ c g

theorem Llab_classes_nonempty {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (i : Fin (k + 1)) :
    0 < typeOf (Llab (k := k) K) i := by
  obtain ⟨b, hb, hbi⟩ := cntBelow_surj K i.val (by rw [hK]; exact i.isLt)
  apply Finset.card_pos.mpr
  refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [Llab, Fin.ext_iff, hbi]
  exact Nat.mod_eq_of_lt i.isLt

/-- **Crude bound.** Every collision probability is at most `((k+1)/n)^k`. -/
theorem crude_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (hn : 0 < n) (e : Fin n ≃ G) (K : Finset (Fin n)) (hK : K.card = k + 1) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf (Llab (k := k) K))).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 1) (typeOf (Llab (k := k) K))
      ≤ (((k : ℝ) + 1) / n) ^ k := by
  set w := typeOf (Llab (k := k) K) with hw
  have hsum : ∑ i, w i = n := typeOf_sum _
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (univ : Finset (Fin (k + 1))) w ⟨0, Finset.mem_univ _⟩
  have hwp : n ≤ (k + 1) * w p := by
    calc n = ∑ i, w i := hsum.symm
      _ ≤ ∑ _i : Fin (k + 1), w p := Finset.sum_le_sum (fun i hi => hp i hi)
      _ = (k + 1) * w p := by simp
  set total : G := ∑ r, e r
  set h : Fin (k + 1) → G := fun i => if i = 0 then total else 0 with hh
  have hincl : ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0))
      ⊆ ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i ∈ univ.erase p, blockSum e c i = h i)) := by
    intro c hc
    obtain ⟨hcT, hE⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hcT, fun i _ => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · have hs := sum_blockSum e c
      rw [Fin.sum_univ_succ] at hs
      have : ∑ j : Fin k, blockSum e c j.succ = 0 := Finset.sum_eq_zero (fun j _ => hE j)
      rw [this, add_zero] at hs
      simp [hh, hs, total]
    · simp [hh, hE j, Fin.succ_ne_zero]
  have hl3 := swap_bound_iter e e.injective w p h (univ.erase p) (by simp)
    (fun i _ => Llab_classes_nonempty K hK i)
  rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at hl3
  have hle := Finset.card_le_card hincl
  have hcnt : (0 : ℝ) < cnt n (k + 1) w := by
    have : 0 < cnt n (k + 1) w := Finset.card_pos.mpr
      ⟨Llab K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hwp0 : 0 < w p := Llab_classes_nonempty K hK p
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hcnt]
  have key : ((((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℕ) : ℝ) * (w p : ℝ) ^ k
      ≤ cnt n (k + 1) w := by
    have := Nat.mul_le_mul_right (w p ^ k) hle
    exact_mod_cast this.trans hl3
  have hpow : (1 : ℝ) ≤ (((k : ℝ) + 1) / n) ^ k * (w p : ℝ) ^ k := by
    rw [← mul_pow]
    apply one_le_pow₀
    rw [div_mul_eq_mul_div, le_div_iff₀ hnR, one_mul]
    exact_mod_cast hwp
  set X : ℝ := ((((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℕ) : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have ha : 0 ≤ (((k : ℝ) + 1) / n) ^ k := by positivity
  calc X ≤ X * ((((k : ℝ) + 1) / n) ^ k * (w p : ℝ) ^ k) := le_mul_of_one_le_right hX0 hpow
    _ = (((k : ℝ) + 1) / n) ^ k * (X * (w p : ℝ) ^ k) := by ring
    _ ≤ (((k : ℝ) + 1) / n) ^ k * cnt n (k + 1) w := mul_le_mul_of_nonneg_left key ha

#print axioms crude_bound


/-! ## Spread sets of times -/

/-- `K` is `L`-spread: chosen times are at least `L` apart and the first is at position `≥ L`. -/
def Spread {n : ℕ} (K : Finset (Fin n)) (L : ℕ) : Prop :=
  (∀ a ∈ K, ∀ b ∈ K, a < b → a.val + L ≤ b.val) ∧ (∀ a ∈ K, L ≤ a.val)

instance {n : ℕ} (K : Finset (Fin n)) (L : ℕ) : Decidable (Spread K L) := by
  unfold Spread; infer_instance

theorem lt_of_cntBelow_lt {n : ℕ} (K : Finset (Fin n)) {a q : Fin n} (ha : a ∈ K) (h : a < q) :
    cntBelow K a + 1 ≤ cntBelow K q := by
  have := (le_iff_cntBelow K ha q).not.mp (not_le.mpr h)
  omega

theorem spread_classes {n k L : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (hs : Spread K L)
    (i : Fin (k + 1)) : L ≤ typeOf (Llab (k := k) K) i := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · -- class 0 contains every position up to the first chosen time
    obtain ⟨a, ha, ha0⟩ := cntBelow_surj K 0 (by rw [hK]; omega)
    have hsub : Finset.Iic a ⊆ univ.filter (fun q => Llab (k := k) K q = i) := by
      intro q hq
      rw [Finset.mem_Iic] at hq
      have h1 := (le_iff_cntBelow K ha q).mp hq
      rw [ha0] at h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Llab, Fin.ext_iff, hi0]
      rw [show cntBelow K q = 0 by omega]; simp
    calc L ≤ a.val := hs.2 a ha
      _ ≤ (Finset.Iic a).card := by rw [Fin.card_Iic]; omega
      _ ≤ _ := Finset.card_le_card hsub
  · obtain ⟨a, ha, haj⟩ := cntBelow_surj K (i.val - 1) (by rw [hK]; omega)
    obtain ⟨b, hb, hbj⟩ := cntBelow_surj K i.val (by rw [hK]; exact i.isLt)
    have hab : a < b := by
      by_contra h
      push Not at h
      have := (le_iff_cntBelow K ha b).mp h
      omega
    have hsub : Finset.Ioc a b ⊆ univ.filter (fun q => Llab (k := k) K q = i) := by
      intro q hq
      rw [Finset.mem_Ioc] at hq
      have h1 := (le_iff_cntBelow K hb q).mp hq.2
      have h2 := lt_of_cntBelow_lt K ha hq.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Llab, Fin.ext_iff]
      rw [show cntBelow K q = i.val by omega]
      exact Nat.mod_eq_of_lt i.isLt
    calc L ≤ b.val - a.val := by have := hs.1 a ha b hb hab; omega
      _ = (Finset.Ioc a b).card := by rw [Fin.card_Ioc]
      _ ≤ _ := Finset.card_le_card hsub

#print axioms spread_classes

/-- Sets containing two prescribed times. -/
theorem card_containing_two {n k : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => a ∈ K ∧ b ∈ K)).card ≤ n ^ k := by
  calc _ ≤ ((univ : Finset (Fin n)).powersetCard k).card := by
        apply Finset.card_le_card_of_injOn (fun K => (K.erase a).erase b)
        · intro K hK
          obtain ⟨hKP, haK, hbK⟩ := Finset.mem_filter.mp hK
          rw [Finset.mem_powersetCard] at hKP
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hbK⟩),
            Finset.card_erase_of_mem haK, hKP.2]
          omega
        · intro K1 hK1 K2 hK2 h
          obtain ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp hK1
          obtain ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp hK2
          simp only at h
          have e1 : K1 = insert a (insert b ((K1.erase a).erase b)) := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab, hb1⟩), Finset.insert_erase ha1]
          have e2 : K2 = insert a (insert b ((K2.erase a).erase b)) := by
            rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab, hb2⟩), Finset.insert_erase ha2]
          rw [e1, e2, h]
    _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ n ^ k := Nat.choose_le_pow n k

/-- Sets containing one prescribed time. -/
theorem card_containing_one {n k : ℕ} (a : Fin n) :
    (((univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun K => a ∈ K)).card ≤ n ^ k := by
  calc _ ≤ ((univ : Finset (Fin n)).powersetCard k).card := by
        apply Finset.card_le_card_of_injOn (fun K => K.erase a)
        · intro K hK
          obtain ⟨hKP, haK⟩ := Finset.mem_filter.mp hK
          rw [Finset.mem_powersetCard] at hKP
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem haK, hKP.2]
          omega
        · intro K1 hK1 K2 hK2 h
          obtain ⟨_, ha1⟩ := Finset.mem_filter.mp hK1
          obtain ⟨_, ha2⟩ := Finset.mem_filter.mp hK2
          simp only at h
          rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, h]
    _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ n ^ k := Nat.choose_le_pow n k

#print axioms card_containing_two


/-- **Few sets are not spread.** -/
theorem card_not_spread {n k L : ℕ} :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => ¬ Spread K L)).card
      ≤ 2 * L * n ^ (k + 1) := by
  set P := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter
    (fun ab => ab.1 < ab.2 ∧ ab.2.val < ab.1.val + L) with hP
  set A := (univ : Finset (Fin n)).filter (fun a => a.val < L) with hA
  have hsub : ((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => ¬ Spread K L)
      ⊆ (P.biUnion (fun ab => ((univ : Finset (Fin n)).powersetCard (k + 2)).filter
            (fun K => ab.1 ∈ K ∧ ab.2 ∈ K)))
        ∪ (A.biUnion (fun a => ((univ : Finset (Fin n)).powersetCard (k + 2)).filter
            (fun K => a ∈ K))) := by
    intro K hK
    obtain ⟨hKP, hns⟩ := Finset.mem_filter.mp hK
    simp only [Spread, not_and_or] at hns
    rw [Finset.mem_union]
    rcases hns with h | h
    · left
      push Not at h
      obtain ⟨a, ha, b, hb, hab, hlt⟩ := h
      rw [Finset.mem_biUnion]
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hab, by omega⟩, Finset.mem_filter.mpr ⟨hKP, ha, hb⟩⟩
    · right
      push Not at h
      obtain ⟨a, ha, hlt⟩ := h
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_filter.mpr ⟨hKP, ha⟩⟩
  have hPcard : P.card ≤ n * L := by
    rw [hP, Finset.card_filter, Finset.sum_product]
    calc ∑ a : Fin n, ∑ b : Fin n, (if a < b ∧ b.val < a.val + L then 1 else 0)
        ≤ ∑ _a : Fin n, L := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          rw [← Finset.card_filter]
          calc _ ≤ (Finset.Ioo a.val (a.val + L)).card := by
                apply Finset.card_le_card_of_injOn (fun b : Fin n => b.val)
                · intro b hb
                  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hb
                  rw [Finset.mem_coe, Finset.mem_Ioo]
                  exact ⟨h1, h2⟩
                · intro b1 _ b2 _ h; exact Fin.ext h
            _ ≤ L := by rw [Nat.card_Ioo]; omega
      _ = n * L := by simp
  have hAcard : A.card ≤ L := by
    calc A.card ≤ (range L).card := by
          apply Finset.card_le_card_of_injOn (fun a : Fin n => a.val)
          · intro a ha
            rw [Finset.mem_coe, Finset.mem_range]
            exact (Finset.mem_filter.mp ha).2
          · intro a1 _ a2 _ h; exact Fin.ext h
      _ = L := Finset.card_range L
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ P.card * n ^ k + A.card * n ^ (k + 1) := by
        apply add_le_add
        · calc _ ≤ ∑ ab ∈ P, (((univ : Finset (Fin n)).powersetCard (k + 2)).filter
                  (fun K => ab.1 ∈ K ∧ ab.2 ∈ K)).card := Finset.card_biUnion_le
            _ ≤ ∑ _ab ∈ P, n ^ k := by
                refine Finset.sum_le_sum (fun ab hab => ?_)
                exact card_containing_two ab.1 ab.2 (ne_of_lt (Finset.mem_filter.mp hab).2.1)
            _ = P.card * n ^ k := by rw [Finset.sum_const, smul_eq_mul]
        · calc _ ≤ ∑ a ∈ A, (((univ : Finset (Fin n)).powersetCard (k + 2)).filter
                  (fun K => a ∈ K)).card := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ A, n ^ (k + 1) := Finset.sum_le_sum (fun a _ => card_containing_one a)
            _ = A.card * n ^ (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * L * n ^ k + L * n ^ (k + 1) := by
        apply add_le_add
        · exact Nat.mul_le_mul_right _ hPcard
        · exact Nat.mul_le_mul_right _ hAcard
    _ = 2 * L * n ^ (k + 1) := by ring

#print axioms card_not_spread


/-! ## The master inequality for `C_r` -/

theorem collision_spread {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (hn : 0 < n) (hcard : Fintype.card G = n) (e : Fin n ≃ G) (K : Finset (Fin n))
    (hK : K.card = k + 2) (hs : Spread K L) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = typeOf (Llab (k := k + 1) K))).filter
        (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) - 1 / (n : ℝ) ^ (k + 1)|
      ≤ ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) := by
  have hcomp : ((((univ : Finset (Fin n)).map ⟨e, e.injective⟩)ᶜ).card : ℝ) = 0 := by
    have : ((univ : Finset (Fin n)).map ⟨e, e.injective⟩) = univ := by
      apply Finset.eq_univ_of_forall
      intro x
      rw [Finset.mem_map]
      exact ⟨e.symm x, Finset.mem_univ _, by simp⟩
    rw [this, Finset.compl_univ, Finset.card_empty, Nat.cast_zero]
  have hl2 := lemma2 (k := k + 1) hn e e.injective (typeOf (Llab (k := k + 1) K)) (typeOf_sum _) L
    (fun i => spread_classes K hK hs i) (by rw [hcomp]; positivity) (fun _ => 0)
  rw [hcard, hcomp] at hl2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : -((L : ℝ) / n * ((n : ℝ) - 0)) / 2 = -(L : ℝ) / 2 := by
    rw [sub_zero, div_mul_cancel₀ _ hnR.ne']
  rw [hexp] at hl2
  refine le_trans hl2 ?_
  have hfrac : ((n : ℝ) ^ (k + 1) - 1) / (n : ℝ) ^ (k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hfrac0 : 0 ≤ ((n : ℝ) ^ (k + 1) - 1) / (n : ℝ) ^ (k + 1) := by
    apply div_nonneg _ (by positivity)
    have : (1 : ℝ) ≤ (n : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast hn)
    linarith
  calc _ ≤ 1 * (((n : ℝ) + 1) ^ (k + 1 + 1) * Real.exp (-(L : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by ring

theorem abs_sub_le_of_bounds {a b c : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b) :
    |a - b| ≤ c + b := by
  rw [abs_le]; constructor <;> linarith

theorem Cr_master {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (hn : 0 < n) (hcard : Fintype.card G = n) (e : Fin n ≃ G) (L : ℕ) :
    |Cr G n (k + 2) - (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)|
      ≤ (n.choose (k + 2) : ℝ) * (((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2))
        + (2 * L * n ^ (k + 1) : ℕ) * ((((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1)) := by
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  set prob : Finset (Fin n) → ℝ := fun K =>
    ((univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K,
        psum (σ : Fin n → G) a = psum (σ : Fin n → G) b)).card : ℝ) / Fintype.card (Fin n ≃ G)
    with hprob
  have hCr : Cr G n (k + 2) = ∑ K ∈ P, prob K := Cr_eq_sum G n (k + 2)
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmain : (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1) = ∑ K ∈ P, 1 / (n : ℝ) ^ (k + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, hP]; ring
  rw [hCr, hmain, ← Finset.sum_sub_distrib]
  set ε : ℝ := ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) with hε
  set δ : ℝ := (((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1) with hδ
  have hterm : ∀ K ∈ P, |prob K - 1 / (n : ℝ) ^ (k + 1)|
      ≤ (if Spread K L then ε else δ) := by
    intro K hK
    have hKc : K.card = k + 2 := (Finset.mem_powersetCard.mp hK).2
    have hpk : prob K = _ := collision_prob (k := k + 1) e K hKc
    rw [hpk]
    split_ifs with hs
    · exact collision_spread hn hcard e K hKc hs
    · have hcb := crude_bound (k := k + 1) hn e K hKc
      have hb : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (k + 1) := by positivity
      have key := abs_sub_le_of_bounds (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hcb hb
      refine le_trans key (le_of_eq ?_)
      rw [hδ]; push_cast; ring_nf
  calc |∑ K ∈ P, (prob K - 1 / (n : ℝ) ^ (k + 1))|
      ≤ ∑ K ∈ P, |prob K - 1 / (n : ℝ) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ P, (if Spread K L then ε else δ) := Finset.sum_le_sum hterm
    _ = ∑ K ∈ P.filter (fun K => Spread K L), ε + ∑ K ∈ P.filter (fun K => ¬ Spread K L), δ := by
        rw [Finset.sum_ite]
    _ ≤ (P.card : ℝ) * ε + ((2 * L * n ^ (k + 1) : ℕ) : ℝ) * δ := by
        have hε0 : 0 ≤ ε := by positivity
        have hδ0 : 0 ≤ δ := by positivity
        apply add_le_add
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hε0
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_not_spread) hδ0
    _ = _ := by rw [hP]

#print axioms Cr_master


/-! ## Analytic helpers -/

theorem choose_ratio_bound (n r : ℕ) (hr : r ≤ n) (hn : 0 < n) :
    |(n.choose r : ℝ) / (n : ℝ) ^ r - 1 / (r.factorial : ℝ)| ≤ (r : ℝ) ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hup : (n.choose r : ℝ) / (n : ℝ) ^ r ≤ 1 / (r.factorial : ℝ) := by
    have := Nat.choose_le_pow_div (α := ℝ) r n
    rw [div_le_iff₀ (by positivity)]
    calc (n.choose r : ℝ) ≤ (n : ℝ) ^ r / r.factorial := by exact_mod_cast this
      _ = 1 / (r.factorial : ℝ) * (n : ℝ) ^ r := by ring
  have hlow : 1 / (r.factorial : ℝ) - (r : ℝ) ^ 2 / n ≤ (n.choose r : ℝ) / (n : ℝ) ^ r := by
    have h1 := Nat.pow_le_choose (α := ℝ) r n
    have hcast : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - r := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at h1
    have hbern : 1 + (r : ℝ) * (-(r : ℝ) / n) ≤ (1 + (-(r : ℝ) / n)) ^ r := by
      apply one_add_mul_le_pow
      have : (r : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hr
      have : -(r : ℝ) / n = -((r : ℝ) / n) := by ring
      linarith
    have hbase : 1 + (-(r : ℝ) / n) ≤ ((n : ℝ) + 1 - r) / n := by
      rw [le_div_iff₀ hnR]; field_simp; linarith
    have hbase0 : 0 ≤ 1 + (-(r : ℝ) / n) := by
      have : (r : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact_mod_cast hr
      have : -(r : ℝ) / n = -((r : ℝ) / n) := by ring
      linarith
    have hpow : (1 + (-(r : ℝ) / n)) ^ r ≤ (((n : ℝ) + 1 - r) / n) ^ r :=
      pow_le_pow_left₀ hbase0 hbase r
    have hratio : (((n : ℝ) + 1 - r) / n) ^ r / r.factorial ≤ (n.choose r : ℝ) / (n : ℝ) ^ r := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      calc ((n : ℝ) + 1 - r) ^ r / ((n : ℝ) ^ r * r.factorial) * (n : ℝ) ^ r
          = ((n : ℝ) + 1 - r) ^ r / r.factorial := by field_simp
        _ ≤ n.choose r := h1
    have hstep : 1 / (r.factorial : ℝ) - (r : ℝ) ^ 2 / n
        ≤ (1 + (r : ℝ) * (-(r : ℝ) / n)) / r.factorial := by
      have : (1 + (r : ℝ) * (-(r : ℝ) / n)) / r.factorial
          = 1 / (r.factorial : ℝ) - (r : ℝ) ^ 2 / n / r.factorial := by ring
      rw [this]
      have h2 : (r : ℝ) ^ 2 / n / r.factorial ≤ (r : ℝ) ^ 2 / n := by
        apply div_le_self (by positivity)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
      linarith
    calc _ ≤ (1 + (r : ℝ) * (-(r : ℝ) / n)) / r.factorial := hstep
      _ ≤ (1 + (-(r : ℝ) / n)) ^ r / r.factorial := div_le_div_of_nonneg_right hbern hf.le
      _ ≤ (((n : ℝ) + 1 - r) / n) ^ r / r.factorial := div_le_div_of_nonneg_right hpow hf.le
      _ ≤ _ := hratio
  rw [abs_le]
  constructor <;> linarith

theorem exp_neg_half_le (x : ℝ) (hx : 0 < x) (m : ℕ) :
    Real.exp (-x / 2) ≤ (m.factorial : ℝ) * 2 ^ m / x ^ m := by
  have h := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) m
  have hpos : (0 : ℝ) < (x / 2) ^ m / m.factorial := by positivity
  have he : Real.exp (-x / 2) = (Real.exp (x / 2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [he]
  calc (Real.exp (x / 2))⁻¹ ≤ ((x / 2) ^ m / m.factorial)⁻¹ := inv_anti₀ hpos h
    _ = (m.factorial : ℝ) * 2 ^ m / x ^ m := by rw [div_pow]; field_simp

#print axioms choose_ratio_bound
#print axioms exp_neg_half_le


/-- The explicit constant in the `C_r` estimate. -/
noncomputable def Ck (k : ℕ) : ℝ :=
  2 ^ (k + 2) * 4 ^ (2 * (k + 2)) * ((4 * (k + 2) + 1).factorial : ℝ) * 2 ^ (4 * (k + 2) + 1)
    + 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) + ((k : ℝ) + 2) ^ 2

theorem Cr_ratio {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ)
    (hn4 : 4 ≤ Fintype.card G) (hkn : k + 2 ≤ Fintype.card G) :
    |Cr G (Fintype.card G) (k + 2) / Fintype.card G - 1 / ((k + 2).factorial : ℝ)|
      ≤ Ck k / Nat.sqrt (Fintype.card G) := by
  set n := Fintype.card G with hndef
  set s := Nat.sqrt n with hsdef
  have hn : 0 < n := by omega
  have hs2 : 2 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hns : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hsR0 : (0 : ℝ) < s := by linarith
  have hsnR : (s : ℝ) ^ 2 ≤ n := by rw [sq]; exact_mod_cast hsn
  have hnsR : (n : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
    have : n ≤ 4 * (s * s) := by nlinarith
    have h' : (n : ℝ) ≤ 4 * ((s : ℝ) * s) := by exact_mod_cast this
    nlinarith
  set e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hM := Cr_master (k := k) hn rfl e s
  set r := k + 2 with hr
  have hchoose := choose_ratio_bound n r hkn hn
  -- bound the three pieces
  set C := (n.choose r : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hCle : C ≤ (n : ℝ) ^ r := by rw [hC]; exact_mod_cast Nat.choose_le_pow n r
  have hE := exp_neg_half_le (s : ℝ) hsR0 (4 * r + 1)
  have hexp0 : 0 ≤ Real.exp (-(s : ℝ) / 2) := (Real.exp_pos _).le
  have hT1 : C * (((n : ℝ) + 1) ^ r * Real.exp (-(s : ℝ) / 2)) / n
      ≤ (2 ^ r * 4 ^ (2 * r) * ((4 * r + 1).factorial : ℝ) * 2 ^ (4 * r + 1)) / s := by
    have h1 : C * (((n : ℝ) + 1) ^ r * Real.exp (-(s : ℝ) / 2)) / n
        ≤ (n : ℝ) ^ r * ((2 * (n : ℝ)) ^ r * Real.exp (-(s : ℝ) / 2)) := by
      rw [div_le_iff₀ hnR]
      have hn1'' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
      have hp : ((n : ℝ) + 1) ^ r ≤ (2 * (n : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hn1 r
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc C * (((n : ℝ) + 1) ^ r * Real.exp (-(s : ℝ) / 2))
          ≤ (n : ℝ) ^ r * ((2 * (n : ℝ)) ^ r * Real.exp (-(s : ℝ) / 2)) := by
            apply mul_le_mul hCle _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hp hexp0
        _ ≤ (n : ℝ) ^ r * ((2 * (n : ℝ)) ^ r * Real.exp (-(s : ℝ) / 2)) * n := by
            apply le_mul_of_one_le_right (by positivity) hn1'
    have h2 : (n : ℝ) ^ r * ((2 * (n : ℝ)) ^ r * Real.exp (-(s : ℝ) / 2))
        = 2 ^ r * ((n : ℝ) ^ 2) ^ r * Real.exp (-(s : ℝ) / 2) := by ring
    have h3 : ((n : ℝ) ^ 2) ^ r ≤ (16 * (s : ℝ) ^ 4) ^ r := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have h4 : (16 * (s : ℝ) ^ 4) ^ r = 4 ^ (2 * r) * (s : ℝ) ^ (4 * r) := by
      rw [mul_pow, ← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 2 ^ r * (4 ^ (2 * r) * (s : ℝ) ^ (4 * r)) *
            (((4 * r + 1).factorial : ℝ) * 2 ^ (4 * r + 1) / (s : ℝ) ^ (4 * r + 1)) := by
          rw [← h4]
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hE hexp0 (by positivity)
      _ = _ := by
          rw [pow_succ]; field_simp; ring
  have hT2 : ((2 * s * n ^ (k + 1) : ℕ) : ℝ) * ((((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1)) / n
      ≤ 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) / s := by
    push_cast
    have : (2 * (s : ℝ) * (n : ℝ) ^ (k + 1)) * ((((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1)) / n
        = 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) * ((s : ℝ) / n) := by
      rw [div_pow]; field_simp
    rw [this]
    have hsn' : (s : ℝ) / n ≤ 1 / s := by
      rw [div_le_div_iff₀ hnR hsR0]; nlinarith
    calc 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) * ((s : ℝ) / n)
        ≤ 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) * (1 / s) :=
          mul_le_mul_of_nonneg_left hsn' (by positivity)
      _ = _ := by ring
  have hT3 : ((r : ℕ) : ℝ) ^ 2 / n ≤ ((k : ℝ) + 2) ^ 2 / s := by
    have hr' : ((r : ℕ) : ℝ) = (k : ℝ) + 2 := by rw [hr]; push_cast; ring
    rw [hr']
    apply div_le_div_of_nonneg_left (by positivity) hsR0
    nlinarith
  -- combine
  have hsplit : |Cr G n r / n - 1 / (r.factorial : ℝ)|
      ≤ |Cr G n r - C / (n : ℝ) ^ (k + 1)| / n + |C / (n : ℝ) ^ r - 1 / (r.factorial : ℝ)| := by
    have : Cr G n r / n - 1 / (r.factorial : ℝ)
        = (Cr G n r - C / (n : ℝ) ^ (k + 1)) / n + (C / (n : ℝ) ^ r - 1 / (r.factorial : ℝ)) := by
      rw [hr]; field_simp; ring
    rw [this]
    calc _ ≤ |(Cr G n r - C / (n : ℝ) ^ (k + 1)) / n| + |C / (n : ℝ) ^ r - 1 / (r.factorial : ℝ)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_div, abs_of_pos hnR]
  calc |Cr G n r / n - 1 / (r.factorial : ℝ)|
      ≤ |Cr G n r - C / (n : ℝ) ^ (k + 1)| / n + |C / (n : ℝ) ^ r - 1 / (r.factorial : ℝ)| := hsplit
    _ ≤ (C * (((n : ℝ) + 1) ^ r * Real.exp (-(s : ℝ) / 2))
          + ((2 * s * n ^ (k + 1) : ℕ) : ℝ) * ((((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1))) / n
        + ((r : ℕ) : ℝ) ^ 2 / n := by
        apply add_le_add (div_le_div_of_nonneg_right hM hnR.le) hchoose
    _ = C * (((n : ℝ) + 1) ^ r * Real.exp (-(s : ℝ) / 2)) / n
        + ((2 * s * n ^ (k + 1) : ℕ) : ℝ) * ((((k : ℝ) + 2) / n) ^ (k + 1) + 1 / (n : ℝ) ^ (k + 1)) / n
        + ((r : ℕ) : ℝ) ^ 2 / n := by ring
    _ ≤ (2 ^ r * 4 ^ (2 * r) * ((4 * r + 1).factorial : ℝ) * 2 ^ (4 * r + 1)) / s
        + 2 * (((k : ℝ) + 2) ^ (k + 1) + 1) / s + ((k : ℝ) + 2) ^ 2 / s := by
        gcongr
    _ = Ck k / s := by rw [Ck, hr]; ring

#print axioms Cr_ratio


/-! ## Lev's conjecture -/

theorem Cr_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) : Cr G n 1 = n := by
  have hA : ∀ σ : Fin n → G, Acount σ 1 = n := by
    intro σ
    rw [Acount, Finset.filter_true_of_mem]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
    · intro K hK a ha b hb
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hK).2
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb]
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [Cr]
  simp_rw [hA]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem alt_sum_eq (R : ℕ) :
    ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ))
      = 1 - ∑ i ∈ range (R + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ (n := R + 1)]
    rw [show R + 1 - 1 = R by omega, pow_succ]
    ring

theorem exp_neg_one_tail (R : ℕ) (hR : 1 ≤ R) :
    |Real.exp (-1) - ∑ i ∈ range (R + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ)| ≤ 1 / (R.factorial : ℝ) := by
  have h := Real.exp_bound (x := -1) (by simp) (n := R + 1) (by omega)
  refine le_trans h ?_
  simp only [abs_neg, abs_one, one_pow, one_mul]
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast Nat.factorial_pos R
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hf]
  have key : (R : ℝ) + 1 + 1 ≤ ((R : ℝ) + 1) * ((R : ℝ) + 1) := by nlinarith
  calc ((R : ℝ) + 1 + 1) * R.factorial ≤ ((R : ℝ) + 1) * ((R : ℝ) + 1) * R.factorial :=
        mul_le_mul_of_nonneg_right key hf.le
    _ = 1 * (((R : ℝ) + 1) * R.factorial * ((R : ℝ) + 1)) := by ring

/-- **Lev's conjecture.** For every `ε > 0` there is `n₀` such that every finite abelian group
    of order `n ≥ n₀` satisfies `|E(N)/n - (1 - 1/e)| < ε`, where `E(N)` is the expected number
    of distinct partial sums of a uniformly random ordering of the group. -/
theorem lev_conjecture :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G →
        |EN G (Fintype.card G) / Fintype.card G - (1 - Real.exp (-1))| < ε := by
  intro ε hε
  set R : ℕ := ⌈4 / ε⌉₊ + 2 with hRdef
  have hR2 : 2 ≤ R := by omega
  have hRf : 2 / (R.factorial : ℝ) < ε / 2 := by
    have h1 : (R : ℝ) ≤ R.factorial := by exact_mod_cast Nat.self_le_factorial R
    have h2 : 4 / ε < R := by
      have := Nat.le_ceil (4 / ε)
      have : (⌈4 / ε⌉₊ : ℝ) + 2 = R := by rw [hRdef]; push_cast; ring
      linarith
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at h2
    nlinarith
  set δ : ℝ := ε / (4 * ((R : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set Cmax : ℝ := ∑ k ∈ range R, Ck k with hCmax
  have hCk0 : ∀ k, 0 ≤ Ck k := fun k => by unfold Ck; positivity
  have hCkle : ∀ k < R, Ck k ≤ Cmax := fun k hk =>
    Finset.single_le_sum (fun j _ => hCk0 j) (Finset.mem_range.mpr hk)
  set S : ℕ := ⌈Cmax / δ⌉₊ + 1 with hSdef
  refine ⟨max (max 4 R) (S * S), ?_⟩
  intro G _ _ _ hN
  set n := Fintype.card G with hndef
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hnR' : R ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hnS : S * S ≤ n := le_trans (le_max_right _ _) hN
  have hsqrt : S ≤ Nat.sqrt n := Nat.le_sqrt.mpr hnS
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  -- each C_r/n is within δ of 1/r! for 2 ≤ r ≤ R
  have hCr : ∀ r ∈ Icc 1 R, |Cr G n r / n - 1 / (r.factorial : ℝ)| ≤ δ := by
    intro r hr
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have : r = 1 := by omega
      subst this
      rw [Cr_one G n hne]; field_simp; simp; exact hδ.le
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
      have hb := Cr_ratio (G := G) k hn4 (by omega)
      refine le_trans hb ?_
      have hs : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (by omega : 0 < Nat.sqrt n)
      rw [div_le_iff₀ hs]
      have h1 : Ck k ≤ Cmax := hCkle k (by omega)
      have h2 : Cmax / δ ≤ (S : ℝ) := by
        have := Nat.le_ceil (Cmax / δ)
        have : ((⌈Cmax / δ⌉₊ + 1 : ℕ) : ℝ) = (⌈Cmax / δ⌉₊ : ℝ) + 1 := by push_cast; ring
        rw [hSdef]; linarith
      have h3 : (S : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hsqrt
      rw [div_le_iff₀ hδ] at h2
      nlinarith
  -- Bonferroni
  have hB := averaged_bonferroni G n hne R (by omega)
  have hB' : |EN G n / n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n)| ≤ Cr G n R / n := by
    have : EN G n / n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n)
        = (EN G n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r) / n := by
      rw [sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_); ring
    rw [this, abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right hB hnR.le
  have hCR : Cr G n R / n ≤ 1 / (R.factorial : ℝ) + δ := by
    have := hCr R (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [abs_le] at this; linarith
  have hdiff : |∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n)
      - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ))| ≤ R * δ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ r ∈ Icc 1 R, |(-1 : ℝ) ^ (r - 1) * (Cr G n r / n)
            - (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Icc 1 R, δ := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hCr r hr
      _ = R * δ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hfac : (1 : ℝ) / R.factorial ≤ 2 / R.factorial := by
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hRδ : ((R : ℝ) + 1) * δ ≤ ε / 4 := by
    rw [hδdef]; field_simp; ring_nf; linarith
  calc |EN G n / n - (1 - Real.exp (-1))|
      ≤ |EN G n / n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n)|
        + |∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n)
            - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ))|
        + |∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ)) - (1 - Real.exp (-1))| := by
        have := abs_sub_le (EN G n / n) (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n))
          (1 - Real.exp (-1))
        have := abs_sub_le (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Cr G n r / n))
          (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ))) (1 - Real.exp (-1))
        linarith
    _ ≤ (1 / (R.factorial : ℝ) + δ) + R * δ + 1 / (R.factorial : ℝ) := by
        have h3 : |∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ)) - (1 - Real.exp (-1))|
            = |Real.exp (-1) - (1 - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ)))| := by
          congr 1; ring
        rw [h3]
        have h4 : |Real.exp (-1) - (1 - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ)))|
            ≤ 1 / (R.factorial : ℝ) := by
          have : (1 - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (1 / (r.factorial : ℝ)))
              = ∑ i ∈ range (R + 1), (-1 : ℝ) ^ i / (i.factorial : ℝ) := by rw [alt_sum_eq]; ring
          rw [this]; exact exp_neg_one_tail R (by omega)
        linarith [le_trans hB' hCR]
    _ < ε := by
        have : 2 / (R.factorial : ℝ) = 1 / R.factorial + 1 / R.factorial := by ring
        linarith

#print axioms lev_conjecture

/-! ## Conditioning on the small blocks (paper Lemma 3)

`mergeL S p c` keeps the classes in `S` and merges every other class into `p`. -/

def mergeL {n K : ℕ} (S : Finset (Fin K)) (p : Fin K) (c : Fin n → Fin K) : Fin n → Fin K :=
  fun x => if c x ∈ S then c x else p

theorem mergeL_eq_iff_mem {n K : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    (c : Fin n → Fin K) (x : Fin n) (i : Fin K) (hi : i ∈ S) : mergeL S p c x = i ↔ c x = i := by
  unfold mergeL
  split_ifs with h
  · rfl
  · constructor
    · intro h'; subst h'; exact absurd hi hp
    · intro h'; rw [h'] at h; exact absurd hi h

theorem mergeL_eq_p_iff {n K : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    (c : Fin n → Fin K) (x : Fin n) : mergeL S p c x = p ↔ c x ∉ S := by
  unfold mergeL
  split_ifs with h
  · constructor
    · intro h'; rw [h'] at h; exact absurd h hp
    · intro h'; exact absurd h h'
  · exact ⟨fun _ => h, fun _ => rfl⟩

theorem blockSum_mergeL {G : Type*} [AddCommGroup G] {n K : ℕ} (g : Fin n → G)
    {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S) (c : Fin n → Fin K) (i : Fin K) (hi : i ∈ S) :
    blockSum g (mergeL S p c) i = blockSum g c i := by
  unfold blockSum
  congr 1
  exact Finset.filter_congr (fun x _ => mergeL_eq_iff_mem hp c x i hi)

theorem typeOf_mergeL_mem {n K : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    (c : Fin n → Fin K) (i : Fin K) (hi : i ∈ S) :
    typeOf (mergeL S p c) i = typeOf c i := by
  unfold typeOf
  congr 1
  exact Finset.filter_congr (fun x _ => mergeL_eq_iff_mem hp c x i hi)

theorem typeOf_mergeL_p {n K : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    (c : Fin n → Fin K) :
    typeOf (mergeL S p c) p = ∑ j ∈ Sᶜ, typeOf c j := by
  unfold typeOf
  rw [Finset.filter_congr (fun x _ => mergeL_eq_p_iff hp c x)]
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Sᶜ)]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr (fun x _ => ?_)
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; exact Finset.mem_compl.mp hj
  · intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2

theorem typeOf_mergeL_other {n K : ℕ} {S : Finset (Fin K)} {p : Fin K}
    (c : Fin n → Fin K) (i : Fin K) (hi : i ∉ S) (hip : i ≠ p) :
    typeOf (mergeL S p c) i = 0 := by
  unfold typeOf
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  unfold mergeL at hx
  split_ifs at hx with h
  · rw [hx] at h; exact hi h
  · exact hip hx.symm

/-- Restriction of a labeling to the merged class, relabelled by `Fin (j+1)`. -/
def restrictL {n K m j : ℕ} (S : Finset (Fin K)) (p : Fin K) (d : Fin n → Fin K)
    (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S}) (c : Fin n → Fin K) :
    Fin m → Fin (j + 1) :=
  fun a => if h : c (eD a).1 ∈ S then 0 else eL.symm ⟨c (eD a).1, h⟩

theorem restrictL_not_mem {n K m : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (c : Fin n → Fin K)
    (hc : mergeL S p c = d) (a : Fin m) : c (eD a).1 ∉ S := by
  have h : d (eD a).1 = p := (eD a).2
  have h' : mergeL S p c (eD a).1 = p := by rw [hc]; exact h
  exact (mergeL_eq_p_iff hp c _).mp h'

theorem restrictL_spec {n K m j : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c : Fin n → Fin K) (hc : mergeL S p c = d) (a : Fin m) :
    (eL (restrictL S p d eD eL c a)).1 = c (eD a).1 := by
  unfold restrictL
  rw [dif_neg (restrictL_not_mem hp eD c hc a)]
  simp

theorem restrictL_sum {M : Type*} [AddCommMonoid M] {n K m j : ℕ} {S : Finset (Fin K)}
    {p : Fin K} (hp : p ∉ S) {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p})
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (c : Fin n → Fin K) (hc : mergeL S p c = d)
    (f : Fin n → M) (b : Fin (j + 1)) :
    ∑ a, (if restrictL S p d eD eL c a = b then f (eD a).1 else 0)
      = ∑ x, if c x = (eL b).1 then f x else 0 := by
  have h1 : ∀ a, (restrictL S p d eD eL c a = b ↔ c (eD a).1 = (eL b).1) := by
    intro a
    rw [← restrictL_spec hp eD eL c hc a]
    constructor
    · intro h; rw [h]
    · intro h; exact eL.injective (Subtype.ext h)
  simp_rw [h1]
  rw [eD.sum_comp (fun y : {x // d x = p} => if c y.1 = (eL b).1 then f y.1 else 0)]
  rw [← Finset.sum_subtype (univ.filter (fun x => d x = p)) (by simp)
    (fun x => if c x = (eL b).1 then f x else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : c x = (eL b).1
  · have : d x = p := by
      rw [← hc]; exact (mergeL_eq_p_iff hp c x).mpr (by rw [hx]; exact (eL b).2)
    simp [this, hx]
  · simp [hx]

theorem typeOf_restrictL {n K m j : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c : Fin n → Fin K) (hc : mergeL S p c = d) (b : Fin (j + 1)) :
    typeOf (restrictL S p d eD eL c) b = typeOf c (eL b).1 := by
  unfold typeOf
  rw [Finset.card_filter, Finset.card_filter]
  exact restrictL_sum hp eD eL c hc (fun _ => 1) b

theorem blockSum_restrictL {G : Type*} [AddCommGroup G] {n K m j : ℕ} (g : Fin n → G)
    {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c : Fin n → Fin K) (hc : mergeL S p c = d) (b : Fin (j + 1)) :
    blockSum (fun a => g (eD a).1) (restrictL S p d eD eL c) b = blockSum g c (eL b).1 := by
  rw [blockSum_eq_sum_ite, blockSum_eq_sum_ite]
  exact restrictL_sum hp eD eL c hc g b

theorem restrictL_injOn {n K m j : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c₁ c₂ : Fin n → Fin K) (h₁ : mergeL S p c₁ = d) (h₂ : mergeL S p c₂ = d)
    (h : restrictL S p d eD eL c₁ = restrictL S p d eD eL c₂) : c₁ = c₂ := by
  funext x
  by_cases hx : d x = p
  · set a := eD.symm ⟨x, hx⟩
    have hax : (eD a).1 = x := by simp [a]
    rw [← hax, ← restrictL_spec hp eD eL c₁ h₁ a, ← restrictL_spec hp eD eL c₂ h₂ a, h]
  · have e1 : mergeL S p c₁ x = d x := by rw [h₁]
    have e2 : mergeL S p c₂ x = d x := by rw [h₂]
    unfold mergeL at e1 e2
    split_ifs at e1 e2 with g1 g2 g2
    · rw [e1, e2]
    · exact absurd e2.symm hx
    · exact absurd e1.symm hx
    · exact absurd e1.symm hx

#print axioms restrictL_injOn
#print axioms blockSum_restrictL
#print axioms typeOf_mergeL_p

/-- The merged type. -/
def mergedType {K : ℕ} (S : Finset (Fin K)) (p : Fin K) (w : Fin K → ℕ) (m' : ℕ) : Fin K → ℕ :=
  fun i => if i ∈ S then w i else if i = p then m' else 0

theorem typeOf_mergeL {n K : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    (c : Fin n → Fin K) :
    typeOf (mergeL S p c) = mergedType S p (typeOf c) (∑ j ∈ Sᶜ, typeOf c j) := by
  funext i
  unfold mergedType
  by_cases hi : i ∈ S
  · rw [if_pos hi, typeOf_mergeL_mem hp c i hi]
  · rw [if_neg hi]
    by_cases hip : i = p
    · subst hip; rw [if_pos rfl, typeOf_mergeL_p hp c]
    · rw [if_neg hip, typeOf_mergeL_other c i hi hip]

/-- A relabelling of the classes outside `S` by `Fin (j+1)`, sending `0` to `p`. -/
theorem exists_eL {K j : ℕ} (S : Finset (Fin K)) (p : Fin K) (hp : p ∉ S) (hj : Sᶜ.card = j + 1) :
    ∃ eL : Fin (j + 1) ≃ {i // i ∉ S}, (eL 0).1 = p := by
  have hc : Fintype.card {i // i ∉ S} = j + 1 := by
    rw [Fintype.card_subtype, ← hj]; congr 1; ext i; simp
  let f0 : {i // i ∉ S} ≃ Fin (j + 1) := Fintype.equivFinOfCardEq hc
  refine ⟨(f0.trans (Equiv.swap (f0 ⟨p, hp⟩) 0)).symm, ?_⟩
  simp [Equiv.symm_trans_apply, Equiv.swap_apply_right]

theorem cnt_split {n K j : ℕ} (w : Fin K → ℕ) (hw : ∑ i, w i = n) (S : Finset (Fin K))
    (p : Fin K) (hp : p ∉ S) (eL : Fin (j + 1) ≃ {i // i ∉ S}) (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) :
    cnt n K w = cnt n K (mergedType S p w m') * cnt m' (j + 1) (fun b => w (eL b).1) := by
  have hsum1 : ∑ i, mergedType S p w m' i = n := by
    rw [← Finset.sum_add_sum_compl S, ← hw, ← Finset.sum_add_sum_compl S w]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by simp [mergedType, hi])
    · rw [Finset.sum_congr rfl (fun i hi => show mergedType S p w m' i = if i = p then m' else 0 by
        simp [mergedType, Finset.mem_compl.mp hi])]
      rw [Finset.sum_ite_eq' Sᶜ p, if_pos (Finset.mem_compl.mpr hp), hm']
  have hprodS : ∏ i, (w i).factorial = (∏ i ∈ S, (w i).factorial) * ∏ i ∈ Sᶜ, (w i).factorial :=
    (Finset.prod_mul_prod_compl S _).symm
  have hprod1 : ∏ i, (mergedType S p w m' i).factorial = (∏ i ∈ S, (w i).factorial) * m'.factorial := by
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by simp [mergedType, hi])
    · rw [Finset.prod_congr rfl (fun i hi => show (mergedType S p w m' i).factorial
          = if i = p then m'.factorial else 1 by
        by_cases hip : i = p <;> simp [mergedType, Finset.mem_compl.mp hi, hip, hp])]
      rw [Finset.prod_ite_eq' Sᶜ p, if_pos (Finset.mem_compl.mpr hp)]
  have hprod2 : ∏ b, (w (eL b).1).factorial = ∏ i ∈ Sᶜ, (w i).factorial := by
    rw [eL.prod_comp (fun i : {i // i ∉ S} => (w i.1).factorial)]
    rw [← Finset.prod_subtype Sᶜ (fun i => by simp) (fun i => (w i).factorial)]
  have hsum2 : ∑ b, w (eL b).1 = m' := by
    rw [eL.sum_comp (fun i : {i // i ∉ S} => w i.1), hm']
    rw [← Finset.sum_subtype Sᶜ (fun i => by simp) w]
  have A := cnt_mul_prod_factorial n K w hw
  have B := cnt_mul_prod_factorial n K _ hsum1
  have C := cnt_mul_prod_factorial m' (j + 1) _ hsum2
  rw [hprodS] at A
  rw [hprod1] at B
  rw [hprod2] at C
  have hpos : 0 < (∏ i ∈ S, (w i).factorial) * ∏ i ∈ Sᶜ, (w i).factorial :=
    Nat.mul_pos (Finset.prod_pos (fun i _ => Nat.factorial_pos _))
      (Finset.prod_pos (fun i _ => Nat.factorial_pos _))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc cnt n K w * ((∏ i ∈ S, (w i).factorial) * ∏ i ∈ Sᶜ, (w i).factorial) = n.factorial := A
    _ = cnt n K (mergedType S p w m') * ((∏ i ∈ S, (w i).factorial) * m'.factorial) := B.symm
    _ = cnt n K (mergedType S p w m') * cnt m' (j + 1) (fun b => w (eL b).1) *
          ((∏ i ∈ S, (w i).factorial) * ∏ i ∈ Sᶜ, (w i).factorial) := by
        rw [← C]; ring

#print axioms cnt_split
#print axioms exists_eL

theorem fiber_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (heL0 : (eL 0).1 = p)
    (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (h : Fin (k + 1) → G) (d : Fin n → Fin (k + 1)) (hd : typeOf d = mergedType S p w m') :
    ((((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i)).filter
          (fun c => mergeL S p c = d)).card : ℝ))
      ≤ (1 / (n : ℝ) ^ j + ((m' : ℝ) + 1) ^ (j + 1) *
            Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2))
        * (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ) := by
  classical
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  have hDcard : Fintype.card {x // d x = p} = m' := by
    rw [Fintype.card_subtype]
    have := congrFun hd p
    simp only [typeOf, mergedType, if_neg hp, if_pos rfl] at this
    exact this
  let eD : Fin m' ≃ {x // d x = p} := (Fintype.equivFinOfCardEq hDcard).symm
  let g : Fin m' → G := fun a => e (eD a).1
  have hg : Function.Injective g := by
    intro a b hab
    exact eD.injective (Subtype.ext (e.injective hab))
  have hsum : ∑ b, w (eL b).1 = m' := by
    rw [eL.sum_comp (fun i : {i // i ∉ S} => w i.1), hm']
    rw [← Finset.sum_subtype Sᶜ (fun i => by simp) w]
  have hMb : ∀ b, M ≤ w (eL b).1 := fun b => hM _ (eL b).2
  have hcompl : (((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card : ℝ) = ((n - m' : ℕ) : ℝ) := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, hcardG]
  have hs' : (((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m' := by
    rw [hcompl]; exact_mod_cast hs
  have L2 := lemma2 hm0 g hg (fun b => w (eL b).1) hsum M hMb hs' (fun a => h (eL a.succ).1)
  rw [hcompl, hcardG] at L2
  set X := cnt m' (j + 1) (fun b => w (eL b).1) with hX
  set E' := (univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
      (fun c => ∀ a : Fin j, blockSum g c a.succ = h (eL a.succ).1) with hE'
  set B : ℝ := ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  have hXpos : (0 : ℝ) < X := by exact_mod_cast cnt_pos m' (j + 1) hm0 _ hsum
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hmn : m' ≤ n := by
    rw [← hDcard]; exact (Fintype.card_subtype_le _).trans (by simp)
  have hnpos : (0 : ℝ) < (n : ℝ) ^ j := by
    have : 0 < n := by omega
    positivity
  have hE'le : (E'.card : ℝ) ≤ (1 / (n : ℝ) ^ j + B) * X := by
    have h1 := (abs_le.mp L2).2
    have hfac : ((n : ℝ) ^ j - 1) / (n : ℝ) ^ j * B ≤ B := by
      have : ((n : ℝ) ^ j - 1) / (n : ℝ) ^ j ≤ 1 := by
        rw [div_le_one hnpos]; linarith
      nlinarith
    have h2 : (E'.card : ℝ) / X ≤ 1 / (n : ℝ) ^ j + B := by linarith
    rwa [div_le_iff₀ hXpos] at h2
  refine le_trans ?_ hE'le
  exact_mod_cast Finset.card_le_card_of_injOn (restrictL S p d eD eL)
    (by
      intro c hc
      rw [Finset.mem_coe] at hc ⊢
      rw [hE']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨⟨hcw, hcE⟩, hcd⟩ := hc
      refine ⟨?_, ?_⟩
      · funext b
        rw [typeOf_restrictL hp eD eL c hcd b, hcw]
      · intro a
        rw [blockSum_restrictL e hp eD eL c hcd a.succ]
        apply hcE
        intro hpa
        rw [← heL0] at hpa
        have := eL.injective (Subtype.ext hpa)
        exact Fin.succ_ne_zero a this)
    (by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe] at hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact restrictL_injOn hp eD eL c₁ c₂ hc₁.2 hc₂.2 heq)

#print axioms fiber_bound

/-- **Paper Lemma 3, structural form.** Conditioning on the small classes `S`: each costs a
    factor `1/m'`, and the large classes (with `p` free) are handled by Lemma 2. -/
theorem cond_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S) (hS : ∀ i ∈ S, 0 < w i)
    (hj : Sᶜ.card = j + 1) (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (h : Fin (k + 1) → G) :
    ((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i)).card : ℝ)
      ≤ (cnt n (k + 1) w : ℝ) * ((1 / (m' : ℝ)) ^ S.card *
          (1 / (n : ℝ) ^ j + ((m' : ℝ) + 1) ^ (j + 1) *
            Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2))) := by
  classical
  obtain ⟨eL, heL0⟩ := exists_eL S p hp hj
  set ρ : ℝ := 1 / (n : ℝ) ^ j + ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hρ
  set X := cnt m' (j + 1) (fun b => w (eL b).1) with hX
  set E := univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i) with hE
  set T := (univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m')).filter
      (fun d => ∀ i ∈ S, blockSum e d i = h i) with hT
  have hmaps : ∀ c ∈ E, mergeL S p c ∈ T := by
    intro c hc
    simp only [hE, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨?_, ?_⟩
    · rw [typeOf_mergeL hp c, hc.1, hm']
    · intro i hi
      rw [blockSum_mergeL e hp c i hi]
      exact hc.2 i (fun hip => hp (hip ▸ hi))
  have h1 : (E.card : ℝ) ≤ T.card * (ρ * X) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro d hd
    have hdT := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    exact fiber_bound e w S p hp eL heL0 M hM m' hm' hm0 hs h d hdT
  have hS' : ∀ i ∈ S, 0 < mergedType S p w m' i := by
    intro i hi; simp only [mergedType, if_pos hi]; exact hS i hi
  have L3 := swap_bound_iter (⇑e) e.injective (mergedType S p w m') p h S hp hS'
  have hwp : mergedType S p w m' p = m' := by simp [mergedType, hp]
  rw [hwp] at L3
  have hsplit := cnt_split w hw S p hp eL m' hm'
  have hm'pos : (0 : ℝ) < m' := by exact_mod_cast hm0
  have hT : (T.card : ℝ) * (m' : ℝ) ^ S.card ≤ cnt n (k + 1) (mergedType S p w m') := by
    exact_mod_cast L3
  have hρ0 : 0 ≤ ρ * X := by
    have : 0 ≤ ρ := by rw [hρ]; positivity
    positivity
  calc (E.card : ℝ) ≤ T.card * (ρ * X) := h1
    _ = (T.card * (m' : ℝ) ^ S.card) * (1 / (m' : ℝ)) ^ S.card * (ρ * X) := by
        rw [one_div, inv_pow]; field_simp
    _ ≤ cnt n (k + 1) (mergedType S p w m') * (1 / (m' : ℝ)) ^ S.card * (ρ * X) := by
        gcongr
    _ = (cnt n (k + 1) w : ℝ) * ((1 / (m' : ℝ)) ^ S.card * ρ) := by
        rw [hsplit]; push_cast; ring

#print axioms cond_bound

theorem exp_neg_nat_mul_log (N : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-((N : ℝ) * Real.log x)) = 1 / x ^ N := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx, one_div]

/-- Any class can serve as the free class: the targets are `0` on classes `1..k`, and the total
    `∑ e` on class `0`. -/
theorem event_iff_free {G : Type*} [AddCommGroup G] {n k : ℕ} (g : Fin n → G)
    (c : Fin n → Fin (k + 1)) (p : Fin (k + 1)) :
    (∀ i : Fin k, blockSum g c i.succ = 0) ↔
      (∀ i, i ≠ p → blockSum g c i = (Fin.cons (∑ x, g x) (fun _ => 0) : Fin (k + 1) → G) i) := by
  have htot := sum_blockSum g c
  rw [Fin.sum_univ_succ] at htot
  constructor
  · intro h i hip
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero]
      simp only [h, Finset.sum_const_zero, add_zero] at htot
      exact htot
    · simp only [Fin.cons_succ]; exact h i'
  · intro h i
    by_cases hip : i.succ = p
    · have h0 : blockSum g c 0 = ∑ x, g x := by
        have := h 0 (by rw [← hip]; exact (Fin.succ_ne_zero i).symm)
        simpa using this
      rw [h0] at htot
      have hs : ∑ i' : Fin k, blockSum g c i'.succ = 0 := by
        have := htot; rw [add_eq_left] at this; exact this
      rw [Finset.sum_eq_single i] at hs
      · exact hs
      · intro b _ hb
        have := h b.succ (by rw [← hip]; exact fun hh => hb (Fin.succ_injective _ hh))
        simpa using this
      · simp
    · have := h i.succ hip
      simpa using this

#print axioms event_iff_free

/-- **Paper Lemma 3.** If `4(k+1)(L+1) ≤ n` and `L ≥ 6(k+1) log(n+1)`, every
    zero-sum probability with `k+1` classes (so `r = k+1` times) is at most `2^r / n^(r-1)`. -/
theorem small_block_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n) (hpos : ∀ i, 0 < w i)
    (hn : 4 * ((k + 1) * (L + 1)) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ L) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ)
      ≤ (cnt n (k + 1) w : ℝ) * (2 ^ (k + 1) / (n : ℝ) ^ k) := by
  classical
  have ha1 : 1 ≤ (k + 1) * (L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn4 : 4 ≤ n := by omega
  obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image (univ : Finset (Fin (k + 1))) w ⟨0, Finset.mem_univ _⟩
  have hwp : n ≤ (k + 1) * w p := by
    rw [← hw]
    calc ∑ i, w i ≤ ∑ _i : Fin (k + 1), w p := Finset.sum_le_sum (fun i _ => hpmax i (Finset.mem_univ _))
      _ = (k + 1) * w p := by simp
  have hLp : L ≤ w p := by
    by_contra hcon
    push Not at hcon
    have : (k + 1) * w p < (k + 1) * L := Nat.mul_lt_mul_of_pos_left hcon (Nat.succ_pos k)
    nlinarith
  set S := univ.filter (fun i : Fin (k + 1) => w i < L) with hSdef
  have hp : p ∉ S := by simp [hSdef]; omega
  have hpc : p ∈ Sᶜ := Finset.mem_compl.mpr hp
  set j := Sᶜ.card - 1 with hjdef
  have hj : Sᶜ.card = j + 1 := by
    have := Finset.card_pos.mpr ⟨p, hpc⟩; omega
  obtain ⟨m', hm'⟩ : ∃ m', m' = ∑ i ∈ Sᶜ, w i := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ S, w i + m' = n := by rw [hm', Finset.sum_add_sum_compl, hw]
  have hScard : S.card ≤ k + 1 := by
    calc S.card ≤ (univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
      _ = k + 1 := by simp
  have hSsum : ∑ i ∈ S, w i ≤ (k + 1) * L := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, L := Finset.sum_le_sum (fun i hi => by
            simp [hSdef] at hi; omega)
      _ = S.card * L := by simp
      _ ≤ (k + 1) * L := Nat.mul_le_mul_right _ hScard
  have h4s : 4 * (n - m') ≤ n := by
    have : n - m' = ∑ i ∈ S, w i := by omega
    rw [this]; nlinarith
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  have hM : ∀ i, i ∉ S → L ≤ w i := by
    intro i hi; simp [hSdef] at hi; exact hi
  have CB := cond_bound e w hw S p hp (fun i _ => hpos i) hj L hM m' hm' hm0 hs
    (Fin.cons (∑ x, e x) (fun _ => 0))
  have hcard_eq : ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0))
      = univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧
          ∀ i, i ≠ p → blockSum e c i = (Fin.cons (∑ x, e x) (fun _ => 0) : Fin (k + 1) → G) i) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free e c p))
  rw [hcard_eq]
  refine le_trans CB ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- real arithmetic
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hxpos : (0 : ℝ) < n := by linarith
  have hmR : (3 : ℝ) * n ≤ 4 * m' := by
    have : 3 * n ≤ 4 * m' := by omega
    exact_mod_cast this
  have hmle : (m' : ℝ) ≤ n := by exact_mod_cast (show m' ≤ n by omega)
  have hmpos : (0 : ℝ) < m' := by exact_mod_cast hm0
  have hsub : ((n - m' : ℕ) : ℝ) = n - m' := by rw [Nat.cast_sub (by omega)]
  have hSj : S.card + j = k := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this; omega
  have hjk : j ≤ k := by omega
  -- the factor for the small classes
  have hf1 : (1 / (m' : ℝ)) ^ S.card ≤ (2 / (n : ℝ)) ^ S.card := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hmpos hxpos]; linarith
  -- the Lemma 2 error
  set B : ℝ := ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  have hexp : Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ (2 * (k + 1)) := by
    rw [hsub]
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have h1 : (L : ℝ) / 3 ≤ (L : ℝ) / m' * ((m' : ℝ) - (n - m')) / 2 := by
      have : (L : ℝ) / m' * ((m' : ℝ) - (n - m')) = L * ((2 * m' - n) / m') := by
        field_simp; ring
      rw [this]
      have h2 : (2 : ℝ) / 3 ≤ (2 * m' - n) / m' := by
        rw [le_div_iff₀ hmpos]; linarith
      nlinarith
    have hlog : 2 * (((k + 1 : ℕ) : ℝ)) * Real.log ((n : ℝ) + 1) ≤ (L : ℝ) / 3 := by
      push_cast; linarith
    rw [← exp_neg_nat_mul_log (2 * (k + 1)) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    push_cast at hlog ⊢
    linarith
  have hB1 : B ≤ 1 / (n : ℝ) ^ j := by
    have hA : ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) := by
      calc ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (j + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc B ≤ ((n : ℝ) + 1) ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (2 * (k + 1))) := by
          rw [hB]; exact mul_le_mul hA hexp (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) + 1) ^ (k + 1) := by
          have hne : ((n : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1) ^ (2 * (k + 1)) = ((n : ℝ) + 1) ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) by
            rw [← pow_add]; ring_nf]
          field_simp
      _ ≤ 1 / (n : ℝ) ^ j := by
          apply one_div_le_one_div_of_le (by positivity)
          calc (n : ℝ) ^ j ≤ (n : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hsum2 : 1 / (n : ℝ) ^ j + B ≤ 2 / (n : ℝ) ^ j := by
    have : (2 : ℝ) / (n : ℝ) ^ j = 1 / (n : ℝ) ^ j + 1 / (n : ℝ) ^ j := by ring
    rw [this]; linarith
  calc (1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + B)
      ≤ (2 / (n : ℝ)) ^ S.card * (2 / (n : ℝ) ^ j) :=
        mul_le_mul hf1 hsum2 (by positivity) (by positivity)
    _ = 2 ^ (S.card + 1) / (n : ℝ) ^ k := by
        have hk : (n : ℝ) ^ k = (n : ℝ) ^ S.card * (n : ℝ) ^ j := by rw [← pow_add, hSj]
        rw [hk, div_pow, pow_succ]; ring
    _ ≤ 2 ^ (k + 1) / (n : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms small_block_bound


/-- **Paper Lemma 3** as stated: `P(ℓ) ≤ 2^r n^-(r-1)` for `r = k+1`, in ratio form. -/
theorem lemma3_paper {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n) (hpos : ∀ i, 0 < w i)
    (hn : 4 * ((k + 1) * (L + 1)) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ L) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ) / cnt n (k + 1) w
      ≤ 2 ^ (k + 1) / (n : ℝ) ^ k := by
  have hc : (0 : ℝ) < cnt n (k + 1) w := by
    have : 0 < n := by
      have : 1 ≤ (k + 1) * (L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact_mod_cast cnt_pos n (k + 1) this w hw
  rw [div_le_iff₀ hc, mul_comm]
  exact small_block_bound e w hw hpos hn hL

#print axioms lemma3_paper

/-- Sets of `k+2` times that are not `L`-spread: at most `(k+2) L C(n, k+1)`. -/
theorem card_not_spread2 {n k L : ℕ} :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => ¬ Spread K L)).card
      ≤ ((k + 1) * L + L) * n.choose (k + 1) := by
  classical
  set Bset : Finset (Fin n) → Finset (Fin n) := fun K' =>
    (K'.biUnion (fun a => univ.filter (fun b : Fin n => a.val ≤ b.val ∧ b.val < a.val + L)))
      ∪ univ.filter (fun b : Fin n => b.val < L) with hBset
  have hsub : ((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => ¬ Spread K L)
      ⊆ ((univ : Finset (Fin n)).powersetCard (k + 1)).biUnion
          (fun K' => (Bset K').image (fun b => insert b K')) := by
    intro K hK
    obtain ⟨hKP, hns⟩ := Finset.mem_filter.mp hK
    have hKc := (Finset.mem_powersetCard.mp hKP).2
    simp only [Spread, not_and_or] at hns
    rw [Finset.mem_biUnion]
    rcases hns with h | h
    · push Not at h
      obtain ⟨a, ha, b, hb, hab, hlt⟩ := h
      refine ⟨K.erase b, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hb, hKc]; rfl⟩
      · rw [Finset.mem_image]
        refine ⟨b, ?_, Finset.insert_erase hb⟩
        rw [hBset, Finset.mem_union]
        left
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hab, hlt⟩
    · push Not at h
      obtain ⟨a, ha, hlt⟩ := h
      refine ⟨K.erase a, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem ha, hKc]; rfl⟩
      · rw [Finset.mem_image]
        refine ⟨a, ?_, Finset.insert_erase ha⟩
        rw [hBset, Finset.mem_union]
        right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  have hB : ∀ K' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), (Bset K').card ≤ (k + 1) * L + L := by
    intro K' hK'
    have hK'c := (Finset.mem_powersetCard.mp hK').2
    rw [hBset]
    refine le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_)
    · refine le_trans Finset.card_biUnion_le ?_
      calc ∑ a ∈ K', (univ.filter (fun b : Fin n => a.val ≤ b.val ∧ b.val < a.val + L)).card
          ≤ ∑ _a ∈ K', L := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            calc _ ≤ (Finset.Ico a.val (a.val + L)).card := by
                  apply Finset.card_le_card_of_injOn (fun b : Fin n => b.val)
                  · intro b hb
                    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hb
                    rw [Finset.mem_coe, Finset.mem_Ico]
                    exact ⟨h1, h2⟩
                  · intro b1 _ b2 _ h; exact Fin.ext h
              _ = L := by rw [Nat.card_Ico]; omega
        _ = (k + 1) * L := by rw [Finset.sum_const, smul_eq_mul, hK'c]
    · calc (univ.filter (fun b : Fin n => b.val < L)).card ≤ (range L).card := by
            apply Finset.card_le_card_of_injOn (fun a : Fin n => a.val)
            · intro a ha
              rw [Finset.mem_coe, Finset.mem_range]
              exact (Finset.mem_filter.mp ha).2
            · intro a1 _ a2 _ h; exact Fin.ext h
        _ = L := Finset.card_range L
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ K' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ((Bset K').image (fun b => insert b K')).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _K' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ((k + 1) * L + L) :=
        Finset.sum_le_sum (fun K' hK' => le_trans Finset.card_image_le (hB K' hK'))
    _ = ((k + 1) * L + L) * n.choose (k + 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, mul_comm]

#print axioms card_not_spread2

/-- The constant `e_r = 6 r² (1 + 2^(r+1)) / (r-1)!` of the paper (Section 7). -/
noncomputable def er (r : ℕ) : ℝ := 6 * (r : ℝ) ^ 2 * (1 + 2 ^ (r + 1)) / ((r - 1).factorial : ℝ)

/-- **Paper, Section 7 display.** For `r = k+2` and `L = ⌈6 r log(n+1)⌉`, if `4 r (L+1) ≤ n` then
    `|C_r - C(n,r) n^(1-r)| ≤ 1/r! + e_r log(n+1)`. -/
theorem Cr_paper (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ)
    (hn : 4 * ((k + 2) * (⌈6 * ((k : ℝ) + 2) * Real.log (Fintype.card G + 1)⌉₊ + 1))
      ≤ Fintype.card G) :
    |Cr G (Fintype.card G) (k + 2)
        - ((Fintype.card G).choose (k + 2) : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)|
      ≤ 1 / ((k + 2).factorial : ℝ) + er (k + 2) * Real.log (Fintype.card G + 1) := by
  classical
  set n := Fintype.card G with hndef
  set L := ⌈6 * ((k : ℝ) + 2) * Real.log ((n : ℝ) + 1)⌉₊ with hLdef
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (k + 2) * (L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hnpos : 0 < n := hn1
  have hcard : Fintype.card G = n := rfl
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hxpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLlo : 6 * ((k : ℝ) + 2) * Real.log ((n : ℝ) + 1) ≤ L := Nat.le_ceil _
  have hLhi : (L : ℝ) ≤ 6 * ((k : ℝ) + 2) * Real.log ((n : ℝ) + 1) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  set prob : Finset (Fin n) → ℝ := fun K =>
    ((univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K,
        psum (σ : Fin n → G) a = psum (σ : Fin n → G) b)).card : ℝ) / Fintype.card (Fin n ≃ G)
    with hprob
  have hCr : Cr G n (k + 2) = ∑ K ∈ P, prob K := Cr_eq_sum G n (k + 2)
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmain : (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1) = ∑ K ∈ P, 1 / (n : ℝ) ^ (k + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, hP]; ring
  rw [hCr, hmain, ← Finset.sum_sub_distrib]
  set ε : ℝ := ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) with hε
  set δ : ℝ := 2 ^ (k + 2) / (n : ℝ) ^ (k + 1) with hδ
  have hterm : ∀ K ∈ P, |prob K - 1 / (n : ℝ) ^ (k + 1)|
      ≤ (if Spread K L then ε else δ) := by
    intro K hK
    have hKc : K.card = k + 2 := (Finset.mem_powersetCard.mp hK).2
    have hpk : prob K = _ := collision_prob (k := k + 1) e K hKc
    rw [hpk]
    split_ifs with hs
    · exact collision_spread hnpos hcard e K hKc hs
    · have hsb := small_block_bound (k := k + 1) (L := L) e (typeOf (Llab (k := k + 1) K))
        (typeOf_sum _) (Llab_classes_nonempty K hKc) hn
        (by
          have h' : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
          rw [h']; exact hLlo)
      have hc : (0 : ℝ) < cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) := by
        exact_mod_cast cnt_pos n (k + 2) hnpos _ (typeOf_sum _)
      have hratio : (((univ.filter (fun c : Fin n → Fin (k + 2) =>
            typeOf c = typeOf (Llab (k := k + 1) K))).filter
            (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
            / cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) ≤ δ := by
        rw [div_le_iff₀ hc, mul_comm]; exact hsb
      have hr0 : (0 : ℝ) ≤ (((univ.filter (fun c : Fin n → Fin (k + 2) =>
            typeOf c = typeOf (Llab (k := k + 1) K))).filter
            (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
            / cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hb0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (k + 1) := by positivity
      have hbδ : 1 / (n : ℝ) ^ (k + 1) ≤ δ := by
        rw [hδ]; apply div_le_div_of_nonneg_right _ (by positivity)
        exact one_le_pow₀ (by norm_num)
      rw [abs_le]; constructor <;> linarith
  have hε0 : 0 ≤ ε := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hsum : |∑ K ∈ P, (prob K - 1 / (n : ℝ) ^ (k + 1))|
      ≤ (n.choose (k + 2) : ℝ) * ε + ((((k + 1) * L + L) * n.choose (k + 1) : ℕ) : ℝ) * δ := by
    calc |∑ K ∈ P, (prob K - 1 / (n : ℝ) ^ (k + 1))|
        ≤ ∑ K ∈ P, |prob K - 1 / (n : ℝ) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ K ∈ P, (if Spread K L then ε else δ) := Finset.sum_le_sum hterm
      _ = ∑ K ∈ P.filter (fun K => Spread K L), ε + ∑ K ∈ P.filter (fun K => ¬ Spread K L), δ := by
          rw [Finset.sum_ite]
      _ ≤ (P.card : ℝ) * ε + ((((k + 1) * L + L) * n.choose (k + 1) : ℕ) : ℝ) * δ := by
          apply add_le_add
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hε0
          · rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_not_spread2) hδ0
      _ = _ := by rw [hP]
  refine le_trans hsum (add_le_add ?_ ?_)
  · -- spread tuples
    have hch : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
      Nat.choose_le_pow_div (k + 2) n
    have hexp : Real.exp (-(L : ℝ) / 2) ≤ 1 / ((n : ℝ) + 1) ^ (3 * (k + 2)) := by
      rw [← exp_neg_nat_mul_log (3 * (k + 2)) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [hLlo]
    have hpow : (n : ℝ) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2) ≤ ((n : ℝ) + 1) ^ (3 * (k + 2)) := by
      have h1 : (n : ℝ) ^ (k + 2) ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 2) := one_le_pow₀ (by linarith)
      calc (n : ℝ) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2)
          ≤ ((n : ℝ) + 1) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ((n : ℝ) + 1) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2) :=
            le_mul_of_one_le_right (by positivity) h2
        _ = ((n : ℝ) + 1) ^ (3 * (k + 2)) := by ring
    have hf : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc (n.choose (k + 2) : ℝ) * ε
        ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
            (((n : ℝ) + 1) ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ (3 * (k + 2)))) := by
          rw [hε]
          exact mul_le_mul hch (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
            (by positivity)
      _ = ((n : ℝ) ^ (k + 2) * ((n : ℝ) + 1) ^ (k + 2)) / ((n : ℝ) + 1) ^ (3 * (k + 2))
            * (1 / ((k + 2).factorial : ℝ)) := by ring
      _ ≤ 1 * (1 / ((k + 2).factorial : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; exact hpow
      _ = 1 / ((k + 2).factorial : ℝ) := one_mul _
  · -- non-spread tuples
    have hch : (n.choose (k + 1) : ℝ) ≤ (n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Nat.choose_le_pow_div (k + 1) n
    have hf : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hnk : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
    have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    set lam := Real.log ((n : ℝ) + 1) with hlam
    have hlam : (1 : ℝ) / 2 ≤ lam := by linarith
    have her : er (k + 2) = 6 * ((k : ℝ) + 2) ^ 2 * (1 + 2 ^ (k + 3)) / ((k + 1).factorial : ℝ) := by
      rw [er]; push_cast; ring_nf
    rw [her]
    push_cast
    calc (((k : ℝ) + 1) * L + L) * (n.choose (k + 1) : ℝ) * δ
        ≤ (((k : ℝ) + 2) * L) * ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0
          apply mul_le_mul (by linarith) hch (by positivity) (by positivity)
      _ = ((k : ℝ) + 2) * L * 2 ^ (k + 2) / ((k + 1).factorial : ℝ) := by
          rw [hδ]; field_simp
      _ ≤ ((k : ℝ) + 2) * (6 * ((k : ℝ) + 2) * lam + 1) * 2 ^ (k + 2) / ((k + 1).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hf.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hLhi (by positivity)
      _ ≤ 6 * ((k : ℝ) + 2) ^ 2 * (1 + 2 ^ (k + 3)) / ((k + 1).factorial : ℝ) * lam := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hf.le
          have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
          have hk : (0 : ℝ) ≤ k := by positivity
          rw [show (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) by ring]
          have h6 : 1 ≤ 6 * ((k : ℝ) + 2) * lam := by nlinarith
          have key : 0 ≤ ((k : ℝ) + 2) * 2 ^ (k + 2) * (6 * ((k : ℝ) + 2) * lam - 1) :=
            mul_nonneg (by positivity) (by linarith)
          have k2 : 0 ≤ 6 * ((k : ℝ) + 2) ^ 2 * lam := by positivity
          nlinarith [key, k2]

#print axioms Cr_paper

/-! ## Assembling Theorem 1: `E(N) = n(1-(1-1/n)^n) + O(log n)` -/

theorem two_pow_le_factorial_succ (m : ℕ) : 2 ^ m ≤ (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [ih]

theorem sq_four_pow_le (m : ℕ) : (m + 1) ^ 2 * 4 ^ (m + 1) ≤ 1300 * m.factorial := by
  rcases Nat.lt_or_ge m 6 with hm | hm
  · interval_cases m <;> norm_num [Nat.factorial]
  · induction m, hm using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ m hm ih =>
      rw [Nat.factorial_succ]
      have h4 : 4 * (m + 2) ^ 2 ≤ (m + 1) * (m + 1) ^ 2 := by nlinarith
      calc (m + 1 + 1) ^ 2 * 4 ^ (m + 1 + 1) = 4 * (m + 2) ^ 2 * 4 ^ (m + 1) := by ring
        _ ≤ (m + 1) * (m + 1) ^ 2 * 4 ^ (m + 1) := Nat.mul_le_mul_right _ h4
        _ = (m + 1) * ((m + 1) ^ 2 * 4 ^ (m + 1)) := by ring
        _ ≤ (m + 1) * (1300 * m.factorial) := Nat.mul_le_mul_left _ ih
        _ = 1300 * ((m + 1) * m.factorial) := by ring

theorem er_le (m : ℕ) : er (m + 1) ≤ 23400 * (1 / 2) ^ (m + 1) := by
  rw [er, Nat.add_sub_cancel]
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have key : ((m : ℝ) + 1) ^ 2 * 4 ^ (m + 1) ≤ 1300 * (m.factorial : ℝ) := by
    exact_mod_cast sq_four_pow_le m
  rw [div_le_iff₀ hf]
  push_cast
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have h4 : (4 : ℝ) ^ (m + 1) = 2 ^ (m + 1) * 2 ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  have hhalf : ((1 : ℝ) / 2) ^ (m + 1) * 2 ^ (m + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hb : 1 + (2 : ℝ) ^ (m + 1 + 1) ≤ 3 * 2 ^ (m + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have hsq : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
  calc 6 * ((m : ℝ) + 1) ^ 2 * (1 + 2 ^ (m + 1 + 1))
      ≤ 6 * ((m : ℝ) + 1) ^ 2 * (3 * 2 ^ (m + 1)) := by gcongr
    _ = 18 * (((m : ℝ) + 1) ^ 2 * 4 ^ (m + 1)) * ((1 / 2) ^ (m + 1)) := by
        rw [h4]
        linear_combination (-18 * ((m : ℝ) + 1) ^ 2 * 2 ^ (m + 1)) * hhalf
    _ ≤ 18 * (1300 * (m.factorial : ℝ)) * ((1 / 2) ^ (m + 1)) := by gcongr
    _ = 23400 * (1 / 2) ^ (m + 1) * (m.factorial : ℝ) := by ring

theorem sum_er_le (R : ℕ) : ∑ i ∈ range R, er (i + 1) ≤ 23400 := by
  calc ∑ i ∈ range R, er (i + 1) ≤ ∑ i ∈ range R, 23400 * ((1 : ℝ) / 2) ^ (i + 1) :=
        Finset.sum_le_sum (fun i _ => er_le i)
    _ = 11700 * ∑ i ∈ range R, ((1 : ℝ) / 2) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
    _ ≤ 11700 * 2 := by gcongr; exact sum_geometric_two_le R
    _ ≤ 23400 := by norm_num

theorem inv_factorial_le_half_pow (i : ℕ) : 1 / ((i + 1).factorial : ℝ) ≤ ((1 : ℝ) / 2) ^ i := by
  have h := two_pow_le_factorial_succ i
  have h' : ((2 : ℝ) ^ i) ≤ ((i + 1).factorial : ℝ) := by exact_mod_cast h
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h'

theorem sum_inv_factorial_le (R : ℕ) : ∑ i ∈ range R, 1 / ((i + 1).factorial : ℝ) ≤ 2 :=
  le_trans (Finset.sum_le_sum (fun i _ => inv_factorial_le_half_pow i)) (sum_geometric_two_le R)

theorem choose_div_pow_le (n i : ℕ) (hn : 0 < n) :
    (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i ≤ n / ((i + 1).factorial : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) (i + 1) n
  have hn' : (0 : ℝ) < (n : ℝ) ^ i := by positivity
  rw [div_le_iff₀ hn']
  calc (n.choose (i + 1) : ℝ) ≤ (n : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ) := h
    _ = n / ((i + 1).factorial : ℝ) * (n : ℝ) ^ i := by ring

/-- The occupancy value as an alternating sum. -/
theorem occ_eq_sum (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ n)
      = ∑ i ∈ range n, (-1 : ℝ) ^ i * ((n.choose (i + 1) : ℝ) / (n : ℝ) ^ i) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : (1 - 1 / (n : ℝ)) ^ n = ∑ m ∈ range (n + 1), (-1 / (n : ℝ)) ^ m * (n.choose m : ℝ) := by
    rw [show (1 : ℝ) - 1 / n = -1 / n + 1 by ring, add_pow]
    simp
  rw [hb, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
  rw [show (1 : ℝ) - (∑ i ∈ range n, (-1 / (n : ℝ)) ^ (i + 1) * (n.choose (i + 1) : ℝ) + 1)
      = -∑ i ∈ range n, (-1 / (n : ℝ)) ^ (i + 1) * (n.choose (i + 1) : ℝ) by ring]
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [div_pow, pow_succ, pow_succ]
  field_simp

theorem factorial_mul_two_pow_le (R d : ℕ) : (R + 1).factorial * 2 ^ d ≤ (R + 1 + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, show R + 1 + (d + 1) = (R + 1 + d) + 1 by ring,
      Nat.factorial_succ (R + 1 + d)]
    calc (R + 1).factorial * 2 ^ d * 2 = 2 * ((R + 1).factorial * 2 ^ d) := by ring
      _ ≤ (R + 1 + d + 1) * (R + 1 + d).factorial := Nat.mul_le_mul (by omega) ih

/-- Tail of the occupancy sum. -/
theorem occ_tail (n R : ℕ) (hn : 0 < n) :
    ∑ i ∈ Ico R n, (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i ≤ 2 * n / ((R + 1).factorial : ℝ) := by
  have hfR : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc ∑ i ∈ Ico R n, (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i
      ≤ ∑ i ∈ Ico R n, (n : ℝ) / ((i + 1).factorial : ℝ) :=
        Finset.sum_le_sum (fun i _ => choose_div_pow_le n i hn)
    _ = ∑ d ∈ range (n - R), (n : ℝ) / ((R + d + 1).factorial : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ ∑ d ∈ range (n - R), (n : ℝ) / ((R + 1).factorial : ℝ) * ((1 : ℝ) / 2) ^ d := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        have h := factorial_mul_two_pow_le R d
        have h' : ((R + 1).factorial : ℝ) * 2 ^ d ≤ ((R + d + 1).factorial : ℝ) := by
          rw [show R + d + 1 = R + 1 + d by ring]; exact_mod_cast h
        rw [one_div_pow, div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h'
    _ = (n : ℝ) / ((R + 1).factorial : ℝ) * ∑ d ∈ range (n - R), ((1 : ℝ) / 2) ^ d := by
        rw [Finset.mul_sum]
    _ ≤ (n : ℝ) / ((R + 1).factorial : ℝ) * 2 := by
        gcongr; exact sum_geometric_two_le _
    _ = 2 * n / ((R + 1).factorial : ℝ) := by ring

theorem poly_le_two_pow (b : ℕ) (hb : 40 ≤ b) :
    4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h2 : b * 40 ≤ b * b := Nat.mul_le_mul_left b hb
    have h1 : b * b * 40 ≤ b * b * b := Nat.mul_le_mul_left (b * b) hb
    have hstep : 4 * (b + 1 + 2) * (6 * (b + 1 + 2) * (b + 1 + 1) + 2)
        ≤ 2 * (4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2)) := by
      ring_nf; ring_nf at h1 h2; nlinarith [h1, h2]
    calc 4 * (b + 1 + 2) * (6 * (b + 1 + 2) * (b + 1 + 1) + 2)
        ≤ 2 * (4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2)) := hstep
      _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1) := by ring

#print axioms occ_eq_sum
#print axioms occ_tail
#print axioms sum_er_le
#print axioms poly_le_two_pow

theorem sum_Icc_one_eq_range (f : ℕ → ℝ) (R : ℕ) :
    ∑ r ∈ Icc 1 R, f r = ∑ i ∈ range R, f (i + 1) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem EN_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) : 0 ≤ EN G n ∧ EN G n ≤ n := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  refine ⟨by unfold EN; positivity, ?_⟩
  unfold EN
  rw [div_le_iff₀ hpos]
  calc ∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ≤ ∑ _σ : Fin n ≃ G, (n : ℝ) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have : Ndist (σ : Fin n → G) ≤ n := by
          unfold Ndist
          calc _ ≤ (univ : Finset (Fin n)).card := Finset.card_image_le
            _ = n := by simp
        exact_mod_cast this
    _ = n * Fintype.card (Fin n ≃ G) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem er_nonneg (r : ℕ) : 0 ≤ er r := by unfold er; positivity

/-- **Theorem 1 of the paper.** `E(N) = n(1 - (1 - 1/n)^n) + O(log n)`, uniformly over finite
    abelian groups of order `n`. -/
theorem main_theorem :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      |EN G (Fintype.card G)
          - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ Fintype.card G)|
        ≤ C * Real.log (Fintype.card G + 1) + C := by
  refine ⟨(2 : ℝ) ^ 40, ?_⟩
  intro G _ _ _
  set n := Fintype.card G with hndef
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hnpos : 0 < n := hn1
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hxpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  set occ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ n) with hocc
  have hEN := EN_bounds G n hne
  by_cases hsmall : n < 2 ^ 40
  · -- small groups: both quantities lie in [0, n]
    have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hxpos]; exact_mod_cast hn1
    have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hp0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ n := pow_nonneg hq0 n
    have hp1 : (1 - 1 / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
    have ho0 : 0 ≤ occ := by rw [hocc]; apply mul_nonneg hxpos.le; linarith
    have ho1 : occ ≤ n := by rw [hocc]; nlinarith
    have hnC : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsmall.le
    have : |EN G n - occ| ≤ n := by rw [abs_le]; constructor <;> linarith [hEN.1, hEN.2]
    have hC : (0 : ℝ) ≤ 2 ^ 40 * lam := by positivity
    linarith
  · push Not at hsmall
    set b := Nat.log 2 n with hbdef
    have hb40 : 40 ≤ b := Nat.le_log_of_pow_le (by norm_num) hsmall
    have hbn : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hnb : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    set R := b + 2 with hRdef
    have hpoly := poly_le_two_pow b hb40
    have hRn : R ≤ n := by
      have : b + 2 ≤ 4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2) :=
        calc b + 2 ≤ 4 * (b + 2) := by omega
          _ ≤ 4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hnfact : n ≤ R.factorial := by
      have := two_pow_le_factorial_succ (b + 1)
      rw [show b + 1 + 1 = R by omega] at this; omega
    have hnfactR : (n : ℝ) ≤ (R.factorial : ℝ) := by exact_mod_cast hnfact
    have hfR : (0 : ℝ) < (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
    -- log bound
    have hlamb : lam ≤ (b : ℝ) + 1 := by
      have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hnb
      have h2 : lam ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_two_lt_d9
      have h4 : Real.log 2 ≤ 1 := by linarith
      push_cast at h2
      nlinarith
    -- hypotheses of Cr_paper
    have hhyp : ∀ k, k ≤ b →
        4 * ((k + 2) * (⌈6 * ((k : ℝ) + 2) * Real.log (Fintype.card G + 1)⌉₊ + 1)) ≤ Fintype.card G := by
      intro k hk
      have hceil : ⌈6 * ((k : ℝ) + 2) * Real.log (Fintype.card G + 1)⌉₊ ≤ 6 * (b + 2) * (b + 1) + 1 := by
        apply Nat.ceil_le.mpr
        have hk' : ((k : ℝ) + 2) ≤ (b : ℝ) + 2 := by exact_mod_cast (show k + 2 ≤ b + 2 by omega)
        have : 6 * ((k : ℝ) + 2) * lam ≤ 6 * ((b : ℝ) + 2) * ((b : ℝ) + 1) := by
          have := mul_le_mul hk' hlamb hlam0 (by positivity)
          nlinarith
        push_cast
        rw [← hndef]
        linarith
      calc 4 * ((k + 2) * (⌈6 * ((k : ℝ) + 2) * Real.log (Fintype.card G + 1)⌉₊ + 1))
          ≤ 4 * ((b + 2) * (6 * (b + 2) * (b + 1) + 1 + 1)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2) := by ring
        _ ≤ 2 ^ b := hpoly
        _ ≤ n := hbn
    -- per-term bounds
    set o : ℕ → ℝ := fun i => (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i with ho
    have hterm : ∀ i, i < R → |Cr G n (i + 1) - o i| ≤ 1 / ((i + 1).factorial : ℝ) + er (i + 1) * lam := by
      intro i hi
      rcases i with _ | k
      · rw [Cr_one G n hne]
        simp only [ho, zero_add, Nat.choose_one_right, pow_zero, div_one, sub_self, abs_zero]
        have := er_nonneg 1
        positivity
      · have := Cr_paper G k (hhyp k (by omega))
        simpa [ho] using this
    -- Bonferroni
    have hB := averaged_bonferroni G n hne R (by omega)
    rw [sum_Icc_one_eq_range] at hB
    have hBsum : ∑ i ∈ range R, (-1 : ℝ) ^ (i + 1 - 1) * Cr G n (i + 1)
        = ∑ i ∈ range R, (-1 : ℝ) ^ i * Cr G n (i + 1) := by
      refine Finset.sum_congr rfl (fun i _ => by rw [Nat.add_sub_cancel])
    rw [hBsum] at hB
    -- occupancy split
    have hoccsplit : occ = ∑ i ∈ range R, (-1 : ℝ) ^ i * o i + ∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i := by
      rw [hocc, occ_eq_sum n hnpos, Finset.sum_range_add_sum_Ico _ hRn]
    have htail : |∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i| ≤ 1 := by
      calc |∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i| ≤ ∑ i ∈ Ico R n, |(-1 : ℝ) ^ i * o i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Ico R n, o i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        _ ≤ 2 * n / ((R + 1).factorial : ℝ) := occ_tail n R hnpos
        _ ≤ 1 := by
            rw [Nat.factorial_succ, div_le_one (by positivity)]
            push_cast
            have : (2 : ℝ) ≤ (R : ℝ) + 1 := by
              have : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
              linarith
            nlinarith
    -- differences
    have hdiff : |∑ i ∈ range R, (-1 : ℝ) ^ i * Cr G n (i + 1) - ∑ i ∈ range R, (-1 : ℝ) ^ i * o i|
        ≤ 2 + 23400 * lam := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ range R, ((-1 : ℝ) ^ i * Cr G n (i + 1) - (-1 : ℝ) ^ i * o i)|
          ≤ ∑ i ∈ range R, |(-1 : ℝ) ^ i * Cr G n (i + 1) - (-1 : ℝ) ^ i * o i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range R, (1 / ((i + 1).factorial : ℝ) + er (i + 1) * lam) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hterm i (Finset.mem_range.mp hi)
        _ = ∑ i ∈ range R, 1 / ((i + 1).factorial : ℝ) + (∑ i ∈ range R, er (i + 1)) * lam := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ 2 + 23400 * lam := by
            have := sum_inv_factorial_le R
            have := sum_er_le R
            nlinarith
    -- the Bonferroni remainder C_R
    have hCR : Cr G n R ≤ 2 + 23400 * lam := by
      have h := hterm (R - 1) (by omega)
      rw [show R - 1 + 1 = R by omega] at h
      have hoR : o (R - 1) ≤ 1 := by
        have := choose_div_pow_le n (R - 1) hnpos
        rw [show R - 1 + 1 = R by omega] at this
        calc o (R - 1) ≤ n / (R.factorial : ℝ) := this
          _ ≤ 1 := by rw [div_le_one hfR]; exact hnfactR
      have hf1 : 1 / (R.factorial : ℝ) ≤ 1 := by
        rw [div_le_one hfR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero R)
      have heR : er R ≤ 23400 := by
        have := er_le (R - 1)
        rw [show R - 1 + 1 = R by omega] at this
        have : ((1 : ℝ) / 2) ^ R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have := (abs_le.mp h).2
      nlinarith
    -- combine
    have hfinal : |EN G n - occ| ≤ 5 + 46800 * lam := by
      rw [hoccsplit]
      have := abs_sub_le (EN G n) (∑ i ∈ range R, (-1 : ℝ) ^ i * Cr G n (i + 1))
        (∑ i ∈ range R, (-1 : ℝ) ^ i * o i + ∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i)
      have h2 := abs_sub_le (∑ i ∈ range R, (-1 : ℝ) ^ i * Cr G n (i + 1))
        (∑ i ∈ range R, (-1 : ℝ) ^ i * o i)
        (∑ i ∈ range R, (-1 : ℝ) ^ i * o i + ∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i)
      have h3 : |∑ i ∈ range R, (-1 : ℝ) ^ i * o i
          - (∑ i ∈ range R, (-1 : ℝ) ^ i * o i + ∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i)| ≤ 1 := by
        rw [show ∑ i ∈ range R, (-1 : ℝ) ^ i * o i
            - (∑ i ∈ range R, (-1 : ℝ) ^ i * o i + ∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i)
            = -∑ i ∈ Ico R n, (-1 : ℝ) ^ i * o i by ring, abs_neg]
        exact htail
      linarith
    have hC : 5 + 46800 * lam ≤ (2 : ℝ) ^ 40 * lam + 2 ^ 40 := by nlinarith
    exact le_trans hfinal hC

#print axioms main_theorem

/-! ## Remaining statements of Sections 2–7 -/

/-- Pointwise Bonferroni with the paper's remainder `C(H, R+1)`. -/
theorem pointwise_bonferroni' {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (R : ℕ) (hR : 1 ≤ R) :
    |(Ndist σ : ℝ) - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount σ r : ℝ)| ≤ Acount σ (R + 1) := by
  have hA : ∀ r ∈ Icc 1 R, (Acount σ r : ℝ) = ∑ g, ((Hcount σ g).choose r : ℝ) := by
    intro r hr
    rw [← sum_choose_H σ r (Finset.mem_Icc.mp hr).1]
    push_cast; rfl
  rw [Finset.sum_congr rfl (fun r hr => by rw [hA r hr]), Ndist_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper : ∀ g, ((if 1 ≤ Hcount σ g then 1 else 0 : ℝ)
      - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((Hcount σ g).choose r : ℝ))
      = (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0) := by
    intro g
    by_cases hH : 1 ≤ Hcount σ g
    · have hb := bonferroni_identity (Hcount σ g) R hH
      have hbR : (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((Hcount σ g).choose r : ℝ))
          = 1 - (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) := by
        exact_mod_cast hb
      rw [if_pos hH, hbR]; ring
    · have h0 : Hcount σ g = 0 := by omega
      rw [if_neg hH, h0]
      simp only [mul_zero, sub_zero]
      rw [Finset.sum_eq_zero]
      · simp
      · intro r hr
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hr).1; omega)]
        simp
  have hcard : ((univ.filter (fun g => 1 ≤ Hcount σ g)).card : ℝ)
      = ∑ g, (if 1 ≤ Hcount σ g then 1 else 0 : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun g _ => hper g)]
  calc |∑ g, (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0)|
      ≤ ∑ g, |(-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ Hcount σ g then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, ((Hcount σ g).choose (R + 1) : ℝ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        split_ifs with hH
        · have hmono : (Hcount σ g - 1).choose R ≤ (Hcount σ g).choose (R + 1) := by
            obtain ⟨H, hH'⟩ : ∃ H, Hcount σ g = H + 1 := ⟨Hcount σ g - 1, by omega⟩
            rw [hH', Nat.add_sub_cancel, Nat.choose_succ_succ]
            omega
          simp; exact_mod_cast hmono
        · simp
    _ = Acount σ (R + 1) := by rw [← sum_choose_H σ (R + 1) (by omega)]; push_cast; rfl

/-- **Equation (1) of the paper.** `|E(N) - Σ_{r≤R} (-1)^{r-1} C_r| ≤ C_{R+1}`. -/
theorem bonferroni_paper (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) (hR : 1 ≤ R) :
    |EN G n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r| ≤ Cr G n (R + 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : EN G n - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r
      = (∑ σ : Fin n ≃ G, ((Ndist (σ : Fin n → G) : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount (σ : Fin n → G) r : ℝ)))
        / Fintype.card (Fin n ≃ G) := by
    simp only [EN, Cr, Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsplit, abs_div, abs_of_pos hpos, Cr, div_le_div_iff_of_pos_right hpos]
  calc _ ≤ ∑ σ : Fin n ≃ G, |(Ndist (σ : Fin n → G) : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount (σ : Fin n → G) r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun σ _ => pointwise_bonferroni' (σ : Fin n → G) R hR)

#print axioms bonferroni_paper

/-- **Lemma 2 of the paper, exact form.** If `k ≤ r-1`, `s = n - m ≤ n/4` and every class has
    size at least `M ≥ 6 r log(n+1)`, then `P = n^{-k}(1 + ϑ)` with `|ϑ| ≤ 1/(n+1)`. -/
theorem lemma2_paper {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k r : ℕ} (hm : 0 < m) (g : Fin m → G) (hg : Function.Injective g)
    (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = m) (M : ℕ) (hM : ∀ i, M ≤ w i)
    (hkr : k + 1 ≤ r) (hs : 4 * (Fintype.card G - m) ≤ Fintype.card G)
    (hML : 6 * (r : ℝ) * Real.log (Fintype.card G + 1) ≤ M) (h : Fin k → G) :
    |(Fintype.card G : ℝ) ^ k * ((((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℝ) / (cnt m (k + 1) w : ℝ)) - 1|
      ≤ 1 / ((Fintype.card G : ℝ) + 1) := by
  set n := Fintype.card G with hndef
  have hmn : m ≤ n := by
    have := Finset.card_le_univ ((univ : Finset (Fin m)).map ⟨g, hg⟩)
    simpa using this
  have hcompl : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) = (n : ℝ) - m := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Nat.cast_sub hmn]
  have hnpos : 0 < n := by omega
  have hxpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h4 : (3 : ℝ) * n ≤ 4 * m := by
    have : 3 * n ≤ 4 * m := by omega
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hs' : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m := by rw [hcompl]; linarith
  have L2 := lemma2 hm g hg w hw M hM hs' h
  rw [hcompl] at L2
  set P := (((univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum g c i.succ = h i)).card : ℝ) / (cnt m (k + 1) w : ℝ) with hP
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  -- the exponential factor
  have hexp : Real.exp (-((M : ℝ) / m * ((m : ℝ) - ((n : ℝ) - m))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ (2 * r) := by
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have h1 : (M : ℝ) / 3 ≤ (M : ℝ) / m * ((m : ℝ) - ((n : ℝ) - m)) / 2 := by
      have : (M : ℝ) / m * ((m : ℝ) - ((n : ℝ) - m)) = M * ((2 * m - n) / m) := by
        field_simp; ring
      rw [this]
      have h2 : (2 : ℝ) / 3 ≤ (2 * m - n) / m := by rw [le_div_iff₀ hmR]; linarith
      nlinarith
    rw [← exp_neg_nat_mul_log (2 * r) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hB : ((m : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / m * ((m : ℝ) - ((n : ℝ) - m))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ r := by
    have hA : ((m : ℝ) + 1) ^ (k + 1) ≤ ((n : ℝ) + 1) ^ r :=
      le_trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (pow_le_pow_right₀ (by linarith) hkr)
    calc _ ≤ ((n : ℝ) + 1) ^ r * (1 / ((n : ℝ) + 1) ^ (2 * r)) :=
          mul_le_mul hA hexp (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) + 1) ^ r := by
          have hne : ((n : ℝ) + 1) ^ r ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1) ^ (2 * r) = ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1) ^ r by
            rw [← pow_add]; ring_nf]
          field_simp
  have hfrac : ((n : ℝ) ^ k - 1) / (n : ℝ) ^ k ≤ 1 := by rw [div_le_one hnk]; linarith
  have hfrac0 : 0 ≤ ((n : ℝ) ^ k - 1) / (n : ℝ) ^ k := by
    apply div_nonneg _ hnk.le
    have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hnpos)
    linarith
  have hdiff : |P - 1 / (n : ℝ) ^ k| ≤ 1 / ((n : ℝ) + 1) ^ r := by
    refine le_trans L2 ?_
    calc _ ≤ 1 * (((m : ℝ) + 1) ^ (k + 1) *
            Real.exp (-((M : ℝ) / m * ((m : ℝ) - ((n : ℝ) - m))) / 2)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hB
  have heq : (n : ℝ) ^ k * P - 1 = (n : ℝ) ^ k * (P - 1 / (n : ℝ) ^ k) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hnk]
  calc (n : ℝ) ^ k * |P - 1 / (n : ℝ) ^ k| ≤ (n : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ r) :=
        mul_le_mul_of_nonneg_left hdiff hnk.le
    _ ≤ ((n : ℝ) + 1) ^ (r - 1) * (1 / ((n : ℝ) + 1) ^ r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (pow_le_pow_right₀ (by linarith) (by omega))
    _ = 1 / ((n : ℝ) + 1) := by
        have hr : r = (r - 1) + 1 := by omega
        have hne : ((n : ℝ) + 1) ^ (r - 1) ≠ 0 := by positivity
        conv_rhs => rw [show (1 : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (r - 1) / ((n : ℝ) + 1) ^ r by
          rw [hr, pow_succ]; field_simp; simp]
        ring

#print axioms lemma2_paper

/-- **Remark of Section 3.** For `W = G`, translating every element by `t` multiplies `T_G(χ)` by
    `∏ χ_i(t)^{w_i}`; so `T_G(χ) = 0` unless `∏ χ_i^{w_i} = 1`. -/
theorem remark_translation {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (χ : Fin (k + 1) → AddChar G ℂ) (t : G)
    (ht : ∏ i, (χ i t) ^ (w i) ≠ 1) : charSum e w χ = 0 := by
  classical
  set F := ∏ i, (χ i t) ^ (w i) with hF
  set π : Equiv.Perm (Fin n) := (e.trans (Equiv.addRight (-t))).trans e.symm with hπ
  have hπs : ∀ r, e (π.symm r) = e r + t := by intro r; simp [hπ]
  set T := univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w) with hT
  set P : (Fin n → Fin (k + 1)) → ℂ := fun c => ∏ r, χ (c r) (e r) with hP
  have hpt : ∀ c ∈ T, P (c ∘ π) = P c * F := by
    intro c hc
    have hcw := (Finset.mem_filter.mp hc).2
    simp only [hP, Function.comp]
    rw [← Equiv.prod_comp π.symm (fun r => χ (c (π r)) (e r))]
    simp only [Equiv.apply_symm_apply]
    simp_rw [hπs, AddChar.map_add_eq_mul]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [hF, ← Finset.prod_fiberwise univ c (fun r => χ (c r) t)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const, ← hcw]
    rfl
  have hre : ∑ c ∈ T, P (c ∘ π) = ∑ c ∈ T, P c := by
    apply Finset.sum_nbij' (fun c => c ∘ π) (fun c => c ∘ π.symm)
    · intro c hc
      simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [typeOf_comp_perm, hc]
    · intro c hc
      simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [typeOf_comp_perm, hc]
    · intro c _; funext x; simp
    · intro c _; funext x; simp
    · intro c _; rfl
  have key : charSum e w χ = charSum e w χ * F := by
    have h1 : charSum e w χ = ∑ c ∈ T, P c := rfl
    rw [h1, Finset.sum_mul, ← hre]
    exact Finset.sum_congr rfl (fun c hc => hpt c hc)
  have : charSum e w χ * (1 - F) = 0 := by rw [mul_sub, mul_one, ← key, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h).symm ht

#print axioms remark_translation

/-- **End of Section 7.** `n(1-(1-1/n)^n) = (1-e^{-1}) n + 1/(2e) + O(1/n)`: the error is at most
    `3/n` for `n ≥ 4`. -/
theorem occ_expansion (n : ℕ) (hn : 4 ≤ n) :
    |(n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ n) - ((1 - Real.exp (-1)) * n + 1 / (2 * Real.exp 1))|
      ≤ 3 / n := by
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : (0 : ℝ) < n := by linarith
  set x : ℝ := 1 / n with hxdef
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := by rw [hxdef]; exact one_div_le_one_div_of_le (by norm_num) hx
  have hlog := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlog
  norm_num at hlog
  rw [abs_of_pos hx0] at hlog
  -- a := n log(1 - x) = -1 - x/2 + δ with |δ| ≤ n x^3/(1-x)
  set a := (n : ℝ) * Real.log (1 - x) with ha
  set δ := a + 1 + x / 2 with hδ
  have hnx : (n : ℝ) * x = 1 := by rw [hxdef]; field_simp
  have hδb : |δ| ≤ 2 * x ^ 2 := by
    have : δ = (n : ℝ) * (x + x ^ 2 / 2 + Real.log (1 - x)) := by
      rw [hδ, ha]; linear_combination (-1 - x / 2) * hnx
    rw [this, abs_mul, abs_of_pos hxpos]
    calc (n : ℝ) * |x + x ^ 2 / 2 + Real.log (1 - x)| ≤ (n : ℝ) * (x ^ 3 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hlog hxpos.le
      _ ≤ (n : ℝ) * (2 * x ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hxpos.le
          rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx0 3]
      _ = 2 * x ^ 2 := by rw [hxdef]; field_simp
  have hpow : (1 - x) ^ n = Real.exp a := by
    rw [ha, ← Real.log_pow, Real.exp_log (pow_pos (by linarith) n)]
  set y := a + 1 with hy
  have hyb : |y| ≤ x := by
    have : y = -x / 2 + δ := by rw [hy, hδ]; ring
    rw [this]
    calc |-x / 2 + δ| ≤ |-x / 2| + |δ| := abs_add_le _ _
      _ ≤ x / 2 + 2 * x ^ 2 := by
          rw [abs_div, abs_neg, abs_of_pos hx0]; norm_num; linarith
      _ ≤ x := by nlinarith
  have hy1 : |y| ≤ 1 := by linarith
  have hexpy := Real.abs_exp_sub_one_sub_id_le hy1
  have hea : Real.exp a = Real.exp (-1) * Real.exp y := by
    rw [← Real.exp_add]; congr 1; rw [hy]; ring
  -- n (1-x)^n = e^{-1} (n + n y + n ρ), with n y = -1/2 + n δ
  have hmain : (n : ℝ) * (1 - (1 - x) ^ n) - ((1 - Real.exp (-1)) * n + 1 / (2 * Real.exp 1))
      = -Real.exp (-1) * ((n : ℝ) * δ + (n : ℝ) * (Real.exp y - 1 - y)) := by
    rw [hpow, hea]
    have he : 1 / (2 * Real.exp 1) = Real.exp (-1) / 2 := by
      rw [Real.exp_neg]; field_simp
    rw [he]
    have hyδ : y = -x / 2 + δ := by rw [hy, hδ]; ring
    have : (n : ℝ) * y = -1 / 2 + (n : ℝ) * δ := by rw [hyδ]; nlinarith [hnx]
    linear_combination (-Real.exp (-1)) * this
  rw [hmain, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hb1 : |(n : ℝ) * δ| ≤ 2 * x := by
    rw [abs_mul, abs_of_pos hxpos]
    calc (n : ℝ) * |δ| ≤ (n : ℝ) * (2 * x ^ 2) := mul_le_mul_of_nonneg_left hδb hxpos.le
      _ = 2 * x * ((n : ℝ) * x) := by ring
      _ = 2 * x := by rw [hnx, mul_one]
  have hb2 : |(n : ℝ) * (Real.exp y - 1 - y)| ≤ x := by
    rw [abs_mul, abs_of_pos hxpos]
    calc (n : ℝ) * |Real.exp y - 1 - y| ≤ (n : ℝ) * y ^ 2 := mul_le_mul_of_nonneg_left hexpy hxpos.le
      _ ≤ (n : ℝ) * x ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hxpos.le
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyb 2
      _ = x * ((n : ℝ) * x) := by ring
      _ = x := by rw [hnx, mul_one]
  have hsum : |(n : ℝ) * δ + (n : ℝ) * (Real.exp y - 1 - y)| ≤ 3 * x :=
    le_trans (abs_add_le _ _) (by linarith)
  calc Real.exp (-1) * |(n : ℝ) * δ + (n : ℝ) * (Real.exp y - 1 - y)| ≤ 1 * (3 * x) :=
        mul_le_mul he1 hsum (abs_nonneg _) (by norm_num)
    _ = 3 / n := by rw [hxdef]; ring

#print axioms occ_expansion

/-! ## Lemma 1 before the last step (Step 4 form), used in Section 8 -/

theorem torus_fine {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (W : Finset G) {k : ℕ} (p : Fin (k + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (χ : Fin (k + 1) → AddChar G ℂ)
    (u : Fin (k + 1) → ℂ) (hu : ∀ i, ‖u i‖ = 1) (hs : (Wᶜ.card : ℝ) ≤ W.card) :
    ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(((W.card : ℝ) - Wᶜ.card) / 2 *
          ∑ i, ∑ j, if χ i ≠ χ j then p i * p j else 0)) := by
  set m : ℝ := (W.card : ℝ) with hm
  set s : ℝ := (Wᶜ.card : ℝ) with hsdef
  -- D i j = ∑_x ‖z_i - z_j‖²
  set D : Fin (k + 1) → Fin (k + 1) → ℝ :=
    fun i j => ∑ x ∈ W, ‖u i * χ i x - u j * χ j x‖ ^ 2 with hD
  have hz : ∀ x i, ‖u i * χ i x‖ = 1 := fun x i => by rw [norm_mul, hu i, AddChar.norm_apply, one_mul]
  -- pointwise: ρ(x) ≤ exp(-Q(x)/4)
  have hpt : ∀ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) := by
    intro x _
    have hpi := pairwise_identity p (fun i => u i * χ i x) (fun i => hz x i)
    rw [hp1] at hpi
    calc _ ≤ Real.exp ((‖∑ i, (p i : ℂ) * (u i * χ i x)‖ ^ 2 - 1) / 2) := le_exp_half _ (norm_nonneg _)
      _ = _ := by rw [hpi]; ring_nf
  have hprod : ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (u i * χ i x)‖
      ≤ Real.exp (-(∑ i, ∑ j, p i * p j * D i j) / 4) := by
    calc _ ≤ ∏ x ∈ W, Real.exp (-(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) := by
          gcongr with x hx
          exact hpt x hx
      _ = Real.exp (∑ x ∈ W, -(∑ i, ∑ j, p i * p j * ‖u i * χ i x - u j * χ j x‖ ^ 2) / 4) :=
          (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hD]; simp only; rw [Finset.mul_sum]
  -- each D i j ≥ 0, and ≥ 2(m - s) when the characters differ
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j => Finset.sum_nonneg (fun x _ => by positivity)
  have hDne : ∀ i j, χ i ≠ χ j → 2 * (m - s) ≤ D i j := by
    intro i j hij
    have hψ : χ i * (χ j)⁻¹ ≠ 1 := by
      intro h; exact hij (mul_inv_eq_one.mp h)
    have hv : ‖u i * (starRingEnd ℂ) (u j)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hu i, hu j, one_mul]
    have := phase_cancellation' (χ i * (χ j)⁻¹) hψ W _ hv
    calc 2 * (m - s) ≤ _ := this
      _ = D i j := by
          rw [hD]; simp only
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [norm_sq_diff _ _ _ _ (hu i) (hu j)]
  have hms : 0 ≤ m - s := by linarith
  have hcross : (m - s) * 2 * (∑ i, ∑ j, if χ i ≠ χ j then p i * p j else 0)
      ≤ ∑ i, ∑ j, p i * p j * D i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hpp := mul_nonneg (hp i) (hp j)
    split_ifs with hij
    · have := hDne i j hij
      nlinarith
    · have := hD0 i j
      nlinarith
  calc _ ≤ Real.exp (-(∑ i, ∑ j, p i * p j * D i j) / 4) := hprod
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [hm, hsdef] at *
        nlinarith

#print axioms torus_fine

theorem lemma1_fine {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m k : ℕ} (hm : 0 < m) (g : Fin m → G) (hg : Function.Injective g)
    (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = m)
    (χ : Fin (k + 1) → AddChar G ℂ)
    (hs : (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m) :
    ‖∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), ∏ r, χ (c r) (g r)‖
        / (cnt m (k + 1) w : ℝ)
      ≤ ((m : ℝ) + 1) ^ (k + 1) * Real.exp (-(((m : ℝ) -
          (((univ : Finset (Fin m)).map ⟨g, hg⟩)ᶜ.card : ℝ)) / 2 *
          ∑ i, ∑ j, if χ i ≠ χ j then ((w i : ℝ) / m) * ((w j : ℝ) / m) else 0)) := by
  set W : Finset G := (univ : Finset (Fin m)).map ⟨g, hg⟩ with hW
  have hWcard : W.card = m := by simp [hW]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨ζ, hζ⟩ := exists_primRoot (m + 1) (by omega)
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  set p : Fin (k + 1) → ℝ := fun i => (w i : ℝ) / m with hpdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp only [hpdef]; positivity
  have hp1 : ∑ i, p i = 1 := by
    have hwR : ∑ i, (w i : ℝ) = m := by exact_mod_cast hw
    simp only [hpdef]; rw [← Finset.sum_div, hwR, div_self hmR.ne']
  have hsW : (Wᶜ.card : ℝ) ≤ W.card := by rw [hWcard]; exact hs
  set a : (Fin m → Fin (k + 1)) → ℂ := fun c => ∏ r, ((p (c r) : ℂ) * χ (c r) (g r)) with hadef
  set B : ℝ := Real.exp (-(((W.card : ℝ) - Wᶜ.card) / 2 *
      ∑ i, ∑ j, if χ i ≠ χ j then p i * p j else 0)) with hBdef
  have hpr : ∀ c : Fin m → Fin (k + 1), ∏ r, p (c r) = ∏ i, p i ^ typeOf c i := by
    intro c
    rw [← Finset.prod_fiberwise univ c (fun r => p (c r))]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const]
    rfl
  have hB : ∀ j ∈ Fintype.piFinset (fun _ : Fin (k + 1) => range (m + 1)),
      ‖∑ c, a c * ∏ i, ζ ^ (j i * typeOf c i)‖ ≤ B := by
    intro j _
    have hfib : ∀ c : Fin m → Fin (k + 1), ∏ i, ζ ^ (j i * typeOf c i) = ∏ r, ζ ^ (j (c r)) := by
      intro c
      rw [← Finset.prod_fiberwise univ c (fun r => ζ ^ (j (c r)))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Finset.prod_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.prod_const,
        ← pow_mul]
      congr 1
    have hexp : ∑ c, a c * ∏ i, ζ ^ (j i * typeOf c i)
        = ∏ r, ∑ i, (p i : ℂ) * (ζ ^ j i * χ i (g r)) := by
      rw [Fintype.prod_sum (fun r i => (p i : ℂ) * (ζ ^ j i * χ i (g r)))]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hfib, hadef]
      simp only
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => ?_)
      ring
    rw [hexp, norm_prod]
    have hmap : ∏ r, ‖∑ i, (p i : ℂ) * (ζ ^ j i * χ i (g r))‖
        = ∏ x ∈ W, ‖∑ i, (p i : ℂ) * (ζ ^ j i * χ i x)‖ := by
      rw [hW, Finset.prod_map]; rfl
    rw [hmap]
    exact torus_fine W p hp0 hp1 χ (fun i => ζ ^ j i)
      (fun i => by rw [norm_pow, hζ1, one_pow]) hsW
  have he : ∀ (c : Fin m → Fin (k + 1)) (i : Fin (k + 1)), typeOf c i ≤ m := fun c i => by
    calc typeOf c i ≤ (univ : Finset (Fin m)).card := Finset.card_filter_le univ (fun r => c r = i)
      _ = m := by simp
  have hw' : ∀ i, w i ≤ m := fun i => by
    rw [← hw]; exact Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
  have hcb := coeff_bound hζ (Nat.lt_succ_self m) a typeOf w he hw' B hB
  set S := ∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), ∏ r, χ (c r) (g r)
    with hSdef
  set P : ℝ := ∏ i, p i ^ w i with hPdef
  have hfac : ∑ c ∈ univ.filter (fun c : Fin m → Fin (k + 1) => typeOf c = w), a c = (P : ℂ) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    have htype := (Finset.mem_filter.mp hc).2
    rw [hadef]; simp only
    rw [Finset.prod_mul_distrib]
    congr 1
    have : ∏ r, p (c r) = P := by rw [hpr, htype]
    rw [← this]; push_cast; rfl
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hcb
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun i _ => pow_nonneg (hp0 i) _)
  rw [abs_of_nonneg hP0] at hcb
  have hQ := Q_lower m (k + 1) hm w hw
  have hQdef : Q m (k + 1) w w = (cnt m (k + 1) w : ℝ) * P := rfl
  rw [hQdef] at hQ
  have hK : (0 : ℝ) < ((m : ℝ) + 1) ^ (k + 1) := by positivity
  have hcP : 1 ≤ ((m : ℝ) + 1) ^ (k + 1) * ((cnt m (k + 1) w : ℝ) * P) := by
    rw [div_le_iff₀ hK] at hQ; linarith
  have hcnt : (0 : ℝ) < cnt m (k + 1) w := by
    rcases (Nat.cast_nonneg (cnt m (k + 1) w) : (0:ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← h] at hcP; simp at hcP; linarith
  rw [div_le_iff₀ hcnt]
  have hS0 : 0 ≤ ‖S‖ := norm_nonneg _
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖S‖ ≤ ‖S‖ * (((m : ℝ) + 1) ^ (k + 1) * ((cnt m (k + 1) w : ℝ) * P)) := by nlinarith
    _ = ((m : ℝ) + 1) ^ (k + 1) * (cnt m (k + 1) w : ℝ) * (P * ‖S‖) := by ring
    _ ≤ ((m : ℝ) + 1) ^ (k + 1) * (cnt m (k + 1) w : ℝ) * B := by
        apply mul_le_mul_of_nonneg_left hcb (by positivity)
    _ = _ := by rw [hBdef, hWcard, hpdef]; ring

#print axioms lemma1_fine


/-! ## Section 8: the case r = 3 and the 2/3 upper bound -/

/-- **Section 8 display.** For three classes of sizes `c, a, b` covering `G`, and a character pair
    `(χ, ψ)`, the normalized joint character sum is at most
    `(n+1)^3 exp(-(ac[χ≠1] + bc[ψ≠1] + ab[χ≠ψ])/n)`. -/
theorem r3_display {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hn : 0 < n) (e : Fin n ≃ G) (a b c : ℕ) (habc : c + a + b = n) (χ ψ : AddChar G ℂ) :
    ‖charSum e ![c, a, b] ![1, χ, ψ]‖ / (cnt n 3 ![c, a, b] : ℝ)
      ≤ ((n : ℝ) + 1) ^ 3 * Real.exp (-(((a : ℝ) * c * (if χ ≠ 1 then 1 else 0)
          + (b : ℝ) * c * (if ψ ≠ 1 then 1 else 0) + (a : ℝ) * b * (if χ ≠ ψ then 1 else 0)) / n)) := by
  have hw : ∑ i, (![c, a, b] : Fin 3 → ℕ) i = n := by simp [Fin.sum_univ_three]; omega
  have hcomp : ((((univ : Finset (Fin n)).map ⟨e, e.injective⟩)ᶜ).card : ℝ) = 0 := by
    have : ((univ : Finset (Fin n)).map ⟨e, e.injective⟩) = univ := by
      apply Finset.eq_univ_of_forall
      intro x
      rw [Finset.mem_map]
      exact ⟨e.symm x, Finset.mem_univ _, by simp⟩
    rw [this, Finset.compl_univ, Finset.card_empty, Nat.cast_zero]
  have h := lemma1_fine (k := 2) hn e e.injective ![c, a, b] hw ![1, χ, ψ] (by rw [hcomp]; positivity)
  rw [hcomp] at h
  refine le_trans h (le_of_eq ?_)
  congr 2
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ne_eq, not_true_eq_false, if_false]
  by_cases h1 : χ = 1 <;> by_cases h2 : ψ = 1 <;> by_cases h3 : χ = ψ <;>
    simp only [h1, h2, h3, eq_comm, not_true_eq_false, not_false_eq_true, if_true, if_false,
      Ne.symm, ne_eq] <;> field_simp <;> ring

/-- In the display, at least two of the three brackets equal `1` whenever `(χ, ψ) ≠ (1, 1)`. -/
theorem r3_two_brackets {G : Type*} [AddCommGroup G] (χ ψ : AddChar G ℂ) (h : ¬(χ = 1 ∧ ψ = 1)) :
    2 ≤ (if χ ≠ 1 then 1 else 0) + (if ψ ≠ 1 then 1 else 0) + (if χ ≠ ψ then 1 else 0) := by
  by_cases h1 : χ = 1 <;> by_cases h2 : ψ = 1
  · exact absurd ⟨h1, h2⟩ h
  · have : χ ≠ ψ := by rw [h1]; exact fun h' => h2 h'.symm
    have h2' : (1 : AddChar G ℂ) ≠ ψ := Ne.symm h2
    simp [h1, h2, h2']
  · have : χ ≠ ψ := by rw [h2]; exact h1
    simp [h1, h2, this]
  · have h2' : (1 : AddChar G ℂ) ≠ ψ := Ne.symm h2
    have h1' : (1 : AddChar G ℂ) ≠ χ := Ne.symm h1
    by_cases h3 : χ = ψ <;> simp [h1, h2, h3, h1', h2']

/-- One-sided Bonferroni: the truncated sum overshoots `N` for odd `R` and undershoots for even `R`. -/
theorem pointwise_bonferroni_sign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (R : ℕ) :
    (-1 : ℝ) ^ R * (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount σ r : ℝ) - Ndist σ) ≤ 0 := by
  have hA : ∀ r ∈ Icc 1 R, (Acount σ r : ℝ) = ∑ g, ((Hcount σ g).choose r : ℝ) := by
    intro r hr
    rw [← sum_choose_H σ r (Finset.mem_Icc.mp hr).1]
    push_cast; rfl
  rw [Finset.sum_congr rfl (fun r hr => by rw [hA r hr]), Ndist_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcard : ((univ.filter (fun g => 1 ≤ Hcount σ g)).card : ℝ)
      = ∑ g, (if 1 ≤ Hcount σ g then 1 else 0 : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_nonpos
  intro g _
  by_cases hH : 1 ≤ Hcount σ g
  · have hb := bonferroni_identity (Hcount σ g) R hH
    have hbR : (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((Hcount σ g).choose r : ℝ))
        = 1 - (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) := by
      exact_mod_cast hb
    rw [hbR, if_pos hH]
    have : (-1 : ℝ) ^ R * (1 - (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) - 1)
        = -(((Hcount σ g - 1).choose R : ℕ) : ℝ) := by
      rw [show (1 : ℝ) - (-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ) - 1
          = -((-1 : ℝ) ^ R * (((Hcount σ g - 1).choose R : ℕ) : ℝ)) by ring, mul_neg,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [this]
    have := Nat.cast_nonneg (α := ℝ) ((Hcount σ g - 1).choose R)
    linarith
  · have h0 : Hcount σ g = 0 := by omega
    rw [if_neg hH, h0, Finset.sum_eq_zero]
    · simp
    · intro r hr
      rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hr).1; omega)]
      simp

theorem averaged_bonferroni_sign (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) :
    (-1 : ℝ) ^ R * (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r - EN G n) ≤ 0 := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * Cr G n r - EN G n
      = (∑ σ : Fin n ≃ G, (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (Acount (σ : Fin n → G) r : ℝ)
          - (Ndist (σ : Fin n → G) : ℝ))) / Fintype.card (Fin n ≃ G) := by
    simp only [EN, Cr, Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsplit, ← mul_div_assoc, div_nonpos_iff]
  right
  refine ⟨?_, hpos.le⟩
  rw [Finset.mul_sum]
  exact Finset.sum_nonpos (fun σ _ => pointwise_bonferroni_sign (σ : Fin n → G) R)

/-- **Section 8.** `n - C_2 ≤ E(N) ≤ n - C_2 + C_3`. -/
theorem bonferroni_three (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Fintype.card G : ℝ) - Cr G (Fintype.card G) 2 ≤ EN G (Fintype.card G) ∧
      EN G (Fintype.card G)
        ≤ (Fintype.card G : ℝ) - Cr G (Fintype.card G) 2 + Cr G (Fintype.card G) 3 := by
  have hne : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have h1 := Cr_one G (Fintype.card G) hne
  have h2 := averaged_bonferroni_sign G (Fintype.card G) hne 2
  have h3 := averaged_bonferroni_sign G (Fintype.card G) hne 3
  simp only [Finset.sum_Icc_succ_top, Nat.reduceLeDiff, Finset.Icc_self, Finset.sum_singleton] at h2 h3
  norm_num at h2 h3
  rw [h1] at h2 h3
  constructor <;> linarith

/-- The hypotheses of `Cr_paper` hold for every `r = k+2 ≤ log₂ n + 2` once `n ≥ 2^40`. -/
theorem Cr_hyp_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (k : ℕ) (hk : k ≤ Nat.log 2 (Fintype.card G)) :
    4 * ((k + 2) * (⌈6 * ((k : ℝ) + 2) * Real.log (Fintype.card G + 1)⌉₊ + 1)) ≤ Fintype.card G := by
  set n := Fintype.card G with hndef
  set b := Nat.log 2 n with hbdef
  have hb40 : 40 ≤ b := Nat.le_log_of_pow_le (by norm_num) hlarge
  have hbn : 2 ^ b ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hnb : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpoly := poly_le_two_pow b hb40
  have hxpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlamb : Real.log ((n : ℝ) + 1) ≤ (b : ℝ) + 1 := by
    have h1 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hnb
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (b + 1)) := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    nlinarith
  have hceil : ⌈6 * ((k : ℝ) + 2) * Real.log (n + 1)⌉₊ ≤ 6 * (b + 2) * (b + 1) + 1 := by
    apply Nat.ceil_le.mpr
    have hk' : ((k : ℝ) + 2) ≤ (b : ℝ) + 2 := by exact_mod_cast (show k + 2 ≤ b + 2 by omega)
    have : 6 * ((k : ℝ) + 2) * Real.log ((n : ℝ) + 1) ≤ 6 * ((b : ℝ) + 2) * ((b : ℝ) + 1) := by
      have := mul_le_mul hk' hlamb hlam0 (by positivity)
      nlinarith
    push_cast
    linarith
  calc 4 * ((k + 2) * (⌈6 * ((k : ℝ) + 2) * Real.log (n + 1)⌉₊ + 1))
      ≤ 4 * ((b + 2) * (6 * (b + 2) * (b + 1) + 1 + 1)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (b + 2) * (6 * (b + 2) * (b + 1) + 2) := by ring
    _ ≤ 2 ^ b := hpoly
    _ ≤ n := hbn

theorem Cr_le_choose (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n r : ℕ)
    (hne : Nonempty (Fin n ≃ G)) : Cr G n r ≤ n.choose r := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  unfold Cr
  rw [div_le_iff₀ hpos]
  calc ∑ σ : Fin n ≃ G, (Acount (σ : Fin n → G) r : ℝ) ≤ ∑ _σ : Fin n ≃ G, (n.choose r : ℝ) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have : Acount (σ : Fin n → G) r ≤ n.choose r := by
          unfold Acount
          calc _ ≤ ((univ : Finset (Fin n)).powersetCard r).card := Finset.card_filter_le _ _
            _ = n.choose r := by simp
        exact_mod_cast this
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem choose_two_close (n : ℕ) (hn : 2 ≤ n) : |(n.choose 2 : ℝ) / n - n / 2| ≤ 1 := by
  have hxpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hup2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have := Nat.choose_le_pow_div (α := ℝ) 2 n; simpa using this
  have hlo2 : ((n : ℝ) - 1) ^ 2 / 2 ≤ (n.choose 2 : ℝ) := by
    have := Nat.pow_le_choose (α := ℝ) 2 n
    rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega)] at this
    simpa using this
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hxpos]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hxpos]; nlinarith

theorem choose_three_close (n : ℕ) (hn : 3 ≤ n) : |(n.choose 3 : ℝ) / (n : ℝ) ^ 2 - n / 6| ≤ 1 := by
  have hxpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hup3 : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
    have := Nat.choose_le_pow_div (α := ℝ) 3 n
    simpa [Nat.factorial] using this
  have hlo3 : ((n : ℝ) - 2) ^ 3 / 6 ≤ (n.choose 3 : ℝ) := by
    have := Nat.pow_le_choose (α := ℝ) 3 n
    rw [show n + 1 - 3 = n - 2 by omega, Nat.cast_sub (by omega)] at this
    simpa [Nat.factorial] using this
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn2]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hn2]; nlinarith

/-- **Section 8.** `C_2 = n/2 + O(log n)`, `C_3 = n/6 + O(log n)`, and
    `n/2 + O(log n) ≤ E(N) ≤ (2/3) n + O(log n)`. -/
theorem section8 :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      |Cr G (Fintype.card G) 2 - Fintype.card G / 2| ≤ C * Real.log (Fintype.card G + 1) + C ∧
      |Cr G (Fintype.card G) 3 - Fintype.card G / 6| ≤ C * Real.log (Fintype.card G + 1) + C ∧
      (Fintype.card G : ℝ) / 2 - (C * Real.log (Fintype.card G + 1) + C) ≤ EN G (Fintype.card G) ∧
      EN G (Fintype.card G) ≤ 2 / 3 * Fintype.card G + (C * Real.log (Fintype.card G + 1) + C) := by
  refine ⟨2 ^ 130, ?_⟩
  intro G _ _ _
  set n := Fintype.card G with hndef
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hxpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hB := bonferroni_three G
  have hC0 : ∀ r, 0 ≤ Cr G n r := fun r => by unfold Cr; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 ^ 129 := ⟨_, rfl⟩
  have hK1 : (2 : ℝ) ^ 120 + 2 ^ 80 + 2 ^ 40 + 2 ≤ K := by rw [hKdef]; norm_num
  have hK2 : (2 : ℝ) ^ 130 = 2 * K := by rw [hKdef]; norm_num
  have hKpos : (0 : ℝ) ≤ K := by linarith [show (0:ℝ) ≤ 2 ^ 120 + 2 ^ 80 + 2 ^ 40 + 2 by positivity]
  set D : ℝ := K * lam + K with hD
  have hest : |Cr G n 2 - n / 2| ≤ D ∧ |Cr G n 3 - n / 6| ≤ D := by
    by_cases hsmall : n < 2 ^ 40
    · have hn' : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hsmall.le
      have hc2 := Cr_le_choose G n 2 hne
      have hc3 := Cr_le_choose G n 3 hne
      have hch2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have := Nat.choose_le_pow_div (α := ℝ) 2 n; simpa using this
      have hch3 : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
        have := Nat.choose_le_pow_div (α := ℝ) 3 n
        simpa [Nat.factorial] using this
      have hn2 : (n : ℝ) ^ 2 ≤ 2 ^ 80 := by
        calc (n : ℝ) ^ 2 ≤ (2 ^ 40) ^ 2 := pow_le_pow_left₀ hxpos.le hn' 2
          _ = 2 ^ 80 := by norm_num
      have hn3 : (n : ℝ) ^ 3 ≤ 2 ^ 120 := by
        calc (n : ℝ) ^ 3 ≤ (2 ^ 40) ^ 3 := pow_le_pow_left₀ hxpos.le hn' 3
          _ = 2 ^ 120 := by norm_num
      have hD0 : K ≤ D := by rw [hD]; have := mul_nonneg hKpos hlam0; linarith
      have hc20 := hC0 2
      have hc30 := hC0 3
      have hp80 : (0 : ℝ) ≤ 2 ^ 80 := by positivity
      have hp120 : (0 : ℝ) ≤ 2 ^ 120 := by positivity
      constructor
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · push Not at hsmall
      have hlog : 40 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hsmall
      have h2 := Cr_paper G 0 (Cr_hyp_large G hsmall 0 (Nat.zero_le _))
      have h3 := Cr_paper G 1 (Cr_hyp_large G hsmall 1 (le_trans (by norm_num) hlog))
      rw [← hndef] at h2 h3
      have hn3 : 3 ≤ n := le_trans (by norm_num) hsmall
      have er2 : er (0 + 2) = 216 := by norm_num [er]
      have er3 : er (1 + 2) = 459 := by norm_num [er, Nat.factorial]
      rw [er2, ← hlam] at h2
      rw [er3, ← hlam] at h3
      have hq2 := choose_two_close n (by omega)
      have hq3 := choose_three_close n hn3
      have h459 : (459 : ℝ) ≤ K := by
        have : (459 : ℝ) ≤ 2 ^ 120 := by norm_num
        have : (0 : ℝ) ≤ 2 ^ 80 + 2 ^ 40 := by positivity
        linarith
      have hD1 : 2 + 459 * lam ≤ D := by
        rw [hD]
        have := mul_le_mul_of_nonneg_right h459 hlam0
        have : (0 : ℝ) ≤ 2 ^ 120 + 2 ^ 80 + 2 ^ 40 := by positivity
        linarith
      have h2' : |Cr G n 2 - (n.choose 2 : ℝ) / n| ≤ 1 / 2 + 216 * lam := by
        have := h2; simp only [pow_one, Nat.factorial, Nat.succ_eq_add_one] at this
        norm_num at this; exact this
      have h3' : |Cr G n 3 - (n.choose 3 : ℝ) / (n : ℝ) ^ 2| ≤ 1 / 6 + 459 * lam := by
        have := h3; norm_num [Nat.factorial] at this; exact this
      constructor
      · have := abs_sub_le (Cr G n 2) ((n.choose 2 : ℝ) / n) (n / 2)
        linarith
      · have := abs_sub_le (Cr G n 3) ((n.choose 3 : ℝ) / (n : ℝ) ^ 2) (n / 6)
        linarith
  obtain ⟨e2, e3⟩ := hest
  have hD' : 2 * D = 2 ^ 130 * lam + 2 ^ 130 := by rw [hD, hK2]; ring
  have hDle : D ≤ 2 * D := by have : 0 ≤ D := by rw [hD]; have := mul_nonneg hKpos hlam0; linarith
                              linarith
  rw [← hD']
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [abs_le] at e2
    linarith [hB.1]
  · rw [abs_le] at e2 e3
    linarith [hB.2]

#print axioms r3_display
#print axioms bonferroni_three
#print axioms section8

/-! ## Section 10 (Theorem 2): exact conditioning on small classes -/

/-- Inverse of `restrictL`: extend a labeling of the merged class back to all of `Fin n`. -/
def extendL {n K m j : ℕ} (S : Finset (Fin K)) (p : Fin K) (d : Fin n → Fin K)
    (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S}) (c' : Fin m → Fin (j + 1)) :
    Fin n → Fin K :=
  fun x => if h : d x = p then (eL (c' (eD.symm ⟨x, h⟩))).1 else d x

theorem mergeL_extendL {n K m j : ℕ} {S : Finset (Fin K)} {p : Fin K} (hp : p ∉ S)
    {d : Fin n → Fin K} (hd : ∀ x, d x ∉ S → d x = p)
    (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S}) (c' : Fin m → Fin (j + 1)) :
    mergeL S p (extendL S p d eD eL c') = d := by
  funext x
  unfold mergeL extendL
  by_cases hx : d x = p
  · rw [dif_pos hx, if_neg (eL _).2, hx]
  · rw [dif_neg hx]
    have : d x ∈ S := by by_contra h; exact hx (hd x h)
    rw [if_pos this]

theorem restrictL_extendL {n K m j : ℕ} {S : Finset (Fin K)} {p : Fin K}
    {d : Fin n → Fin K} (eD : Fin m ≃ {x // d x = p}) (eL : Fin (j + 1) ≃ {i // i ∉ S})
    (c' : Fin m → Fin (j + 1)) :
    restrictL S p d eD eL (extendL S p d eD eL c') = c' := by
  funext a
  have h1 : extendL S p d eD eL c' (eD a).1 = (eL (c' a)).1 := by
    unfold extendL
    rw [dif_pos (eD a).2]
    simp
  unfold restrictL
  rw [dif_neg (by rw [h1]; exact (eL (c' a)).2)]
  apply eL.injective
  simp only [Equiv.apply_symm_apply]
  exact Subtype.ext h1

theorem fiber_exact {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (heL0 : (eL 0).1 = p)
    (m' : ℕ) (h : Fin (k + 1) → G) (d : Fin n → Fin (k + 1)) (hd : typeOf d = mergedType S p w m')
    (hdS : ∀ i ∈ S, blockSum e d i = h i) (eD : Fin m' ≃ {x // d x = p}) :
    ((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i)).filter
          (fun c => mergeL S p c = d)).card
      = ((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
          (fun c => ∀ a : Fin j, blockSum (fun a => e (eD a).1) c a.succ = h (eL a.succ).1)).card := by
  classical
  have hdout : ∀ x, d x ∉ S → d x = p := by
    intro x hx
    by_contra hxp
    have h0 : typeOf d (d x) = 0 := by
      rw [hd]; simp [mergedType, hx, hxp]
    have : 0 < typeOf d (d x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (restrictL S p d eD eL)
    · intro c hc
      rw [Finset.mem_coe] at hc ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨⟨hcw, hcE⟩, hcd⟩ := hc
      refine ⟨?_, ?_⟩
      · funext b
        rw [typeOf_restrictL hp eD eL c hcd b, hcw]
      · intro a
        rw [blockSum_restrictL e hp eD eL c hcd a.succ]
        apply hcE
        intro hpa
        rw [← heL0] at hpa
        exact Fin.succ_ne_zero a (eL.injective (Subtype.ext hpa))
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe] at hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact restrictL_injOn hp eD eL c₁ c₂ hc₁.2 hc₂.2 heq
  · apply Finset.card_le_card_of_injOn (extendL S p d eD eL)
    · intro c' hc'
      rw [Finset.mem_coe] at hc' ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      obtain ⟨hcw, hcE⟩ := hc'
      have hm := mergeL_extendL hp hdout eD eL c'
      have hr := restrictL_extendL eD eL c'
      refine ⟨⟨?_, ?_⟩, hm⟩
      · funext i
        by_cases hi : i ∈ S
        · rw [← typeOf_mergeL_mem hp _ i hi, hm, hd]
          simp [mergedType, hi]
        · set b := eL.symm ⟨i, hi⟩
          have hb : (eL b).1 = i := by simp [b]
          rw [← hb, ← typeOf_restrictL hp eD eL _ hm b, hr, hcw]
      · intro i hip
        by_cases hi : i ∈ S
        · rw [← blockSum_mergeL e hp _ i hi, hm]; exact hdS i hi
        · set b := eL.symm ⟨i, hi⟩
          have hb : (eL b).1 = i := by simp [b]
          have hb0 : b ≠ 0 := by
            intro h0; rw [h0, heL0] at hb; exact hip hb.symm
          obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hb0
          rw [← hb, ← ha, ← blockSum_restrictL e hp eD eL _ hm, hr]
          exact hcE a
    · intro c₁ _ c₂ _ heq
      have := congrArg (restrictL S p d eD eL) heq
      rwa [restrictL_extendL, restrictL_extendL] at this

#print axioms fiber_exact

theorem fiber_two_sided {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (heL0 : (eL 0).1 = p)
    (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (h : Fin (k + 1) → G) (d : Fin n → Fin (k + 1)) (hd : typeOf d = mergedType S p w m')
    (hdS : ∀ i ∈ S, blockSum e d i = h i) :
    |((((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i)).filter
          (fun c => mergeL S p c = d)).card : ℝ))
        - (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ) / (n : ℝ) ^ j|
      ≤ (cnt m' (j + 1) (fun b => w (eL b).1) : ℝ) * (((m' : ℝ) + 1) ^ (j + 1) *
            Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2)) := by
  classical
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  have hDcard : Fintype.card {x // d x = p} = m' := by
    rw [Fintype.card_subtype]
    have := congrFun hd p
    simp only [typeOf, mergedType, if_neg hp] at this
    simpa using this
  let eD : Fin m' ≃ {x // d x = p} := (Fintype.equivFinOfCardEq hDcard).symm
  rw [fiber_exact e w S p hp eL heL0 m' h d hd hdS eD]
  let g : Fin m' → G := fun a => e (eD a).1
  have hg : Function.Injective g := by
    intro a b hab
    exact eD.injective (Subtype.ext (e.injective hab))
  have hsum : ∑ b, w (eL b).1 = m' := by
    rw [eL.sum_comp (fun i : {i // i ∉ S} => w i.1), hm']
    rw [← Finset.sum_subtype Sᶜ (fun i => by simp) w]
  have hMb : ∀ b, M ≤ w (eL b).1 := fun b => hM _ (eL b).2
  have hcompl : (((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card : ℝ) = ((n - m' : ℕ) : ℝ) := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, hcardG]
  have hs' : (((univ : Finset (Fin m')).map ⟨g, hg⟩)ᶜ.card : ℝ) ≤ m' := by
    rw [hcompl]; exact_mod_cast hs
  have L2 := lemma2 hm0 g hg (fun b => w (eL b).1) hsum M hMb hs' (fun a => h (eL a.succ).1)
  rw [hcompl, hcardG] at L2
  have hmn : m' ≤ n := by
    rw [← hDcard]; exact (Fintype.card_subtype_le _).trans (by simp)
  have hnpos : (0 : ℝ) < (n : ℝ) ^ j := by
    have : 0 < n := by omega
    positivity
  set X := cnt m' (j + 1) (fun b => w (eL b).1) with hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast cnt_pos m' (j + 1) hm0 _ hsum
  set B : ℝ := ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hfac : ((n : ℝ) ^ j - 1) / (n : ℝ) ^ j * B ≤ B := by
    have : ((n : ℝ) ^ j - 1) / (n : ℝ) ^ j ≤ 1 := by rw [div_le_one hnpos]; linarith
    nlinarith
  set Y : ℝ := (((univ.filter (fun c : Fin m' → Fin (j + 1) => typeOf c = fun b => w (eL b).1)).filter
      (fun c => ∀ a : Fin j, blockSum g c a.succ = h (eL a.succ).1)).card : ℝ) with hY
  have h1 : |Y / X - 1 / (n : ℝ) ^ j| ≤ B := le_trans L2 hfac
  have h2 : Y - X / (n : ℝ) ^ j = X * (Y / X - 1 / (n : ℝ) ^ j) := by field_simp
  show |Y - X / (n : ℝ) ^ j| ≤ X * B
  rw [h2, abs_mul, abs_of_pos hXpos]
  exact mul_le_mul_of_nonneg_left h1 hXpos.le

/-- **Two-sided conditioning.** With `T` the merged labelings whose small classes hit their
    targets, `#E = #T · X · (n^{-j} + θ)` with `|θ| ≤ B`. -/
theorem cond_exact {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k j : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ)
    (S : Finset (Fin (k + 1))) (p : Fin (k + 1)) (hp : p ∉ S)
    (eL : Fin (j + 1) ≃ {i // i ∉ S}) (heL0 : (eL 0).1 = p)
    (M : ℕ) (hM : ∀ i, i ∉ S → M ≤ w i)
    (m' : ℕ) (hm' : m' = ∑ i ∈ Sᶜ, w i) (hm0 : 0 < m') (hs : n - m' ≤ m')
    (h : Fin (k + 1) → G) :
    |((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i)).card : ℝ)
        - (((univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m')).filter
            (fun d => ∀ i ∈ S, blockSum e d i = h i)).card : ℝ)
          * ((cnt m' (j + 1) (fun b => w (eL b).1) : ℝ) / (n : ℝ) ^ j)|
      ≤ (((univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m')).filter
            (fun d => ∀ i ∈ S, blockSum e d i = h i)).card : ℝ)
          * ((cnt m' (j + 1) (fun b => w (eL b).1) : ℝ) * (((m' : ℝ) + 1) ^ (j + 1) *
            Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2))) := by
  classical
  set E := univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ ∀ i, i ≠ p → blockSum e c i = h i) with hE
  set T := (univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType S p w m')).filter
      (fun d => ∀ i ∈ S, blockSum e d i = h i) with hT
  have hmaps : ∀ c ∈ E, mergeL S p c ∈ T := by
    intro c hc
    simp only [hE, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨?_, ?_⟩
    · rw [typeOf_mergeL hp c, hc.1, hm']
    · intro i hi
      rw [blockSum_mergeL e hp c i hi]
      exact hc.2 i (fun hip => hp (hip ▸ hi))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d hd => ?_))
  have hdT := Finset.mem_filter.mp hd
  exact fiber_two_sided e w S p hp eL heL0 M hM m' hm' hm0 hs h d
    (Finset.mem_filter.mp hdT.1).2 hdT.2

#print axioms cond_exact

/-! ## Section 10: single random subsets (the quantities `p_j`, `δ_j`) -/

/-- Number of `m`-subsets of `Fin n` whose image under `e` sums to `s`. -/
def Zc {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (m : ℕ) (s : G) : ℕ :=
  (((univ : Finset (Fin n)).powersetCard m).filter (fun A => ∑ x ∈ A, e x = s)).card

/-- Number of `m`-subsets `B` with `s - Σ B ∈ B`. -/
def Yc {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (m : ℕ) (s : G) : ℕ :=
  (((univ : Finset (Fin n)).powersetCard m).filter
    (fun B => e.symm (s - ∑ y ∈ B, e y) ∈ B)).card

/-- Double counting: `m Z(m,s) + Y(m-1,s) = C(n, m-1)`. -/
theorem Zc_identity {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (m : ℕ) (s : G) :
    (m + 1) * Zc e (m + 1) s + Yc e m s = n.choose m := by
  classical
  set Z := ((univ : Finset (Fin n)).powersetCard (m + 1)).filter (fun A => ∑ x ∈ A, e x = s) with hZ
  set PB := (univ : Finset (Fin n)).powersetCard m with hPB
  set P := (Z ×ˢ (univ : Finset (Fin n))).filter (fun ax => ax.2 ∈ ax.1) with hP
  have hPcard : P.card = (m + 1) * Z.card := by
    rw [hP, Finset.card_filter, Finset.sum_product]
    rw [Finset.card_eq_sum_ones Z, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_one]
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  have hbij : P.card = (PB.filter (fun B => e.symm (s - ∑ y ∈ B, e y) ∉ B)).card := by
    apply Finset.card_nbij' (fun ax => ax.1.erase ax.2)
      (fun B => (insert (e.symm (s - ∑ y ∈ B, e y)) B, e.symm (s - ∑ y ∈ B, e y)))
    · intro ax hax
      rw [Finset.mem_coe] at hax ⊢
      obtain ⟨hax1, hx⟩ := Finset.mem_filter.mp hax
      obtain ⟨hA, _⟩ := Finset.mem_product.mp hax1
      obtain ⟨hAc, hAs⟩ := Finset.mem_filter.mp hA
      have hAcard := (Finset.mem_powersetCard.mp hAc).2
      have hsum : s - ∑ y ∈ ax.1.erase ax.2, e y = e ax.2 := by
        rw [← hAs, ← Finset.add_sum_erase _ _ hx]; abel
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hx, hAcard]; rfl
      · rw [hsum, Equiv.symm_apply_apply]; exact Finset.notMem_erase _ _
    · intro B hB
      rw [Finset.mem_coe] at hB ⊢
      obtain ⟨hBc, hBn⟩ := Finset.mem_filter.mp hB
      have hBcard := (Finset.mem_powersetCard.mp hBc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, Finset.mem_insert_self _ _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hBn, hBcard]
      · rw [Finset.sum_insert hBn, Equiv.apply_symm_apply]; abel
    · intro ax hax
      rw [Finset.mem_coe] at hax
      obtain ⟨hax1, hx⟩ := Finset.mem_filter.mp hax
      obtain ⟨hA, _⟩ := Finset.mem_product.mp hax1
      obtain ⟨_, hAs⟩ := Finset.mem_filter.mp hA
      have hsum : s - ∑ y ∈ ax.1.erase ax.2, e y = e ax.2 := by
        rw [← hAs, ← Finset.add_sum_erase _ _ hx]; abel
      simp only [hsum, Equiv.symm_apply_apply, Finset.insert_erase hx]
    · intro B hB
      rw [Finset.mem_coe] at hB
      obtain ⟨_, hBn⟩ := Finset.mem_filter.mp hB
      simp only
      exact Finset.erase_insert hBn
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := PB) (p := fun B => e.symm (s - ∑ y ∈ B, e y) ∈ B)
  have hPBc : PB.card = n.choose m := by rw [hPB, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  unfold Zc Yc
  rw [← hZ, ← hPB, ← hPcard, hbij]
  omega

#print axioms Zc_identity

theorem Zc_one {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    Zc e 1 0 = 1 := by
  have h := Zc_identity e 0 0
  have hY : Yc e 0 0 = 0 := by
    unfold Yc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B hB
    rw [Finset.mem_powersetCard, Finset.card_eq_zero] at hB
    rw [hB.2]; exact Finset.notMem_empty _
  rw [hY] at h; simpa using h

/-- `t = |G[2]|`, the number of `x` with `2x = 0`. -/
def tcount (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ :=
  (univ.filter (fun x : G => x + x = 0)).card

theorem Zc_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) :
    2 * Zc e 2 0 + tcount G = n := by
  have h := Zc_identity e 1 0
  have hY : Yc e 1 0 = tcount G := by
    unfold Yc tcount
    rw [Finset.powersetCard_one, Finset.filter_map, Finset.card_map]
    apply Finset.card_nbij' (fun y => e y) (fun x => e.symm x)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Function.comp,
        Function.Embedding.coeFn_mk, Finset.sum_singleton, Finset.mem_singleton] at hy ⊢
      have := congrArg e hy
      rw [Equiv.apply_symm_apply, zero_sub, neg_eq_iff_add_eq_zero] at this
      exact this
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Function.comp,
        Function.Embedding.coeFn_mk, Finset.sum_singleton, Finset.mem_singleton] at hx ⊢
      apply e.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, zero_sub, neg_eq_iff_add_eq_zero]; exact hx
    · intro y _; simp
    · intro x _; simp
  rw [hY] at h
  simpa [Nat.choose_one_right] using h

#print axioms Zc_two

/-- Bound on the number of subsets with a prescribed sum: `m Z(m, s) ≤ C(n, m-1)`. -/
theorem Zc_le {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (m : ℕ) (s : G) :
    (m + 1) * Zc e (m + 1) s ≤ n.choose m := by
  have := Zc_identity e m s; omega

/-- `Y(m+1, s) ≤ n · max Z(m, ·)`, hence `(m) Y(m+1,s) ≤ n C(n, m-1)`. -/
theorem Yc_le {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (m : ℕ) (s : G) :
    (m + 1) * Yc e (m + 2) s ≤ n * n.choose m := by
  classical
  -- injection B ↦ (x, B.erase x), x = e.symm (s - Σ B)
  set YB := ((univ : Finset (Fin n)).powersetCard (m + 2)).filter
    (fun B => e.symm (s - ∑ y ∈ B, e y) ∈ B) with hYB
  set Q := (univ : Finset (Fin n)).sigma (fun x =>
    ((univ : Finset (Fin n)).powersetCard (m + 1)).filter (fun A => ∑ y ∈ A, e y = s - e x - e x)) with hQ
  have hinj : YB.card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn
      (fun B => (⟨e.symm (s - ∑ y ∈ B, e y), B.erase (e.symm (s - ∑ y ∈ B, e y))⟩ :
        Σ _ : Fin n, Finset (Fin n)))
    · intro B hB
      rw [Finset.mem_coe] at hB ⊢
      obtain ⟨hBc, hx⟩ := Finset.mem_filter.mp hB
      have hBcard := (Finset.mem_powersetCard.mp hBc).2
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hx, hBcard]; rfl⟩, ?_⟩⟩
      have := Finset.add_sum_erase B (fun y => e y) hx
      simp only [Equiv.apply_symm_apply] at this ⊢
      rw [eq_sub_of_add_eq' this]
      abel
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [Finset.mem_coe] at hB₁ hB₂
      have hx₁ := (Finset.mem_filter.mp hB₁).2
      have hx₂ := (Finset.mem_filter.mp hB₂).2
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨h1, h2⟩ := heq
      have h2' : B₁.erase (e.symm (s - ∑ y ∈ B₁, e y)) = B₂.erase (e.symm (s - ∑ y ∈ B₂, e y)) :=
        eq_of_heq h2
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, h2', h1]
  have hQcard : (m + 1) * Q.card ≤ n * n.choose m := by
    rw [hQ, Finset.card_sigma, Finset.mul_sum]
    calc ∑ x : Fin n, (m + 1) * (((univ : Finset (Fin n)).powersetCard (m + 1)).filter
            (fun A => ∑ y ∈ A, e y = s - e x - e x)).card
        ≤ ∑ _x : Fin n, n.choose m := Finset.sum_le_sum (fun x _ => Zc_le e m (s - e x - e x))
      _ = n * n.choose m := by simp
  unfold Yc
  rw [← hYB]
  calc (m + 1) * YB.card ≤ (m + 1) * Q.card := Nat.mul_le_mul_left _ hinj
    _ ≤ _ := hQcard

#print axioms Yc_le

/-- `p_j`: the probability that a uniformly random `j`-subset sums to `0`. -/
noncomputable def pj {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) : ℝ :=
  (Zc e j 0 : ℝ) / (n.choose j : ℝ)

/-- `δ_j = n p_j - 1`. -/
noncomputable def deltaj {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) : ℝ :=
  (n : ℝ) * pj e j - 1

theorem delta_one {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (hn : 0 < n) :
    deltaj e 1 = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [deltaj, pj, Zc_one, Nat.choose_one_right]; field_simp; ring

/-- **Section 10.** `δ_2 = -(t-1)/(n-1)` with `t = |G[2]|`. -/
theorem delta_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (hn : 2 ≤ n) : deltaj e 2 = -((tcount G : ℝ) - 1) / ((n : ℝ) - 1) := by
  have h := Zc_two e
  have hR : 2 * (Zc e 2 0 : ℝ) + tcount G = n := by exact_mod_cast h
  have hc : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [deltaj, pj, hc]
  field_simp
  linarith

/-- The real-arithmetic core of the `δ_j` bound. -/
theorem delta_real (N m Z Y C3 C2 C1 C0 : ℝ) (hm : 0 ≤ m)
    (hid : (m + 3) * Z + Y = C2) (hY : (m + 1) * Y ≤ N * C0)
    (h32 : C3 * (m + 3) = C2 * (N - (m + 2))) (h21 : C2 * (m + 2) = C1 * (N - (m + 1)))
    (h10 : C1 * (m + 1) = C0 * (N - m)) (hC2 : 0 < C2) (hC3 : 0 < C3) (hY0 : 0 ≤ Y)
    (hN4 : 4 * (m + 3) ≤ N) :
    |N * Z / C3 - 1| ≤ 4 * (m + 2) / N := by
  set a := m + 2 with ha
  have hNpos : 0 < N := by linarith
  have hNa : 0 < N - a := by linarith
  set δ := N * Z / C3 - 1 with hδ
  have hδ1 : (δ + 1) * C3 = N * Z := by rw [hδ]; field_simp; ring
  have e1 : (δ + 1) * C2 * (N - a) = N * (C2 - Y) := by
    have : (δ + 1) * C2 * (N - a) = (δ + 1) * C3 * (m + 3) := by rw [mul_assoc, ← h32]; ring
    rw [this, hδ1]
    linear_combination N * hid
  have key : δ * (N - a) * C2 = a * C2 - N * Y := by linear_combination e1
  have hNY : 0 ≤ N * Y := mul_nonneg hNpos.le hY0
  -- upper bound
  have hup : δ ≤ 4 * a / N := by
    have h1 : δ * (N - a) * C2 ≤ a * C2 := by linarith
    have h2 : δ * (N - a) ≤ a := le_of_mul_le_mul_right h1 hC2
    rw [le_div_iff₀ hNpos]
    by_cases hδ0 : δ ≤ 0
    · have : 0 ≤ a := by linarith
      nlinarith
    · push Not at hδ0
      have h3 : δ * N ≤ δ * (4 * (N - a)) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
  -- lower bound
  have hC0e : C0 * (N - m) * (N - (m + 1)) = C2 * a * (m + 1) := by
    rw [← h10, ha]
    linear_combination (m + 1) * h21.symm
  have hsq : (N - a) ^ 2 ≤ (N - m) * (N - (m + 1)) := by
    have h1 : 0 ≤ N - a := hNa.le
    have h2 : N - a ≤ N - m := by linarith
    have h3 : N - a ≤ N - (m + 1) := by linarith
    calc (N - a) ^ 2 = (N - a) * (N - a) := by ring
      _ ≤ (N - m) * (N - (m + 1)) := mul_le_mul h2 h3 h1 (by linarith)
  have hYb : Y * (N - a) ^ 2 ≤ N * C2 * a := by
    have hm1 : 0 < m + 1 := by linarith
    have hpos : 0 ≤ (N - m) * (N - (m + 1)) := by
      have : 0 ≤ N - (m + 1) := by linarith
      have : 0 ≤ N - m := by linarith
      positivity
    have h1 : (m + 1) * Y * ((N - m) * (N - (m + 1))) ≤ N * C0 * ((N - m) * (N - (m + 1))) :=
      mul_le_mul_of_nonneg_right hY hpos
    have h2 : N * C0 * ((N - m) * (N - (m + 1))) = (m + 1) * (N * C2 * a) := by
      rw [show N * C0 * ((N - m) * (N - (m + 1))) = N * (C0 * (N - m) * (N - (m + 1))) by ring, hC0e]
      ring
    have h3 : (m + 1) * (Y * ((N - m) * (N - (m + 1)))) ≤ (m + 1) * (N * C2 * a) := by
      rw [← h2]; linarith
    have h4 : Y * ((N - m) * (N - (m + 1))) ≤ N * C2 * a := le_of_mul_le_mul_left h3 hm1
    calc Y * (N - a) ^ 2 ≤ Y * ((N - m) * (N - (m + 1))) := mul_le_mul_of_nonneg_left hsq hY0
      _ ≤ _ := h4
  have hlow : -(4 * a / N) ≤ δ := by
    have hsq0 : 0 ≤ (N - a) ^ 2 := sq_nonneg _
    have haC : 0 ≤ a * C2 := mul_nonneg (by linarith) hC2.le
    have h1 : -(N * Y) ≤ δ * (N - a) * C2 := by linarith
    have h2 : -(N * Y) * (N - a) ^ 2 ≤ δ * (N - a) * C2 * (N - a) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 hsq0
    have h3 : -(N * (N * C2 * a)) ≤ -(N * Y) * (N - a) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hYb hNpos.le
      linarith
    have h4 : -(N * N * a) * C2 ≤ δ * (N - a) ^ 3 * C2 := by
      have : δ * (N - a) * C2 * (N - a) ^ 2 = δ * (N - a) ^ 3 * C2 := by ring
      linarith
    have h5 : -(N * N * a) ≤ δ * (N - a) ^ 3 := le_of_mul_le_mul_right h4 hC2
    have hc : N ^ 3 / 4 ≤ (N - a) ^ 3 := by
      have h6 : 3 * N / 4 ≤ N - a := by linarith
      have : (3 * N / 4) ^ 3 ≤ (N - a) ^ 3 := pow_le_pow_left₀ (by positivity) h6 3
      have : N ^ 3 / 4 ≤ (3 * N / 4) ^ 3 := by nlinarith [pow_pos hNpos 3]
      linarith
    have hfinal : -(4 * a) ≤ δ * N := by
      by_cases hδ0 : 0 ≤ δ
      · have : 0 ≤ a := by linarith
        have : 0 ≤ δ * N := mul_nonneg hδ0 hNpos.le
        linarith
      · push Not at hδ0
        have h7 : δ * (N - a) ^ 3 ≤ δ * (N ^ 3 / 4) := mul_le_mul_of_nonpos_left hc hδ0.le
        have h8 : -(N * N * a) ≤ δ * (N ^ 3 / 4) := le_trans h5 h7
        have h9 : -(4 * a) * (N * N) ≤ (δ * N) * (N * N) := by
          have : δ * (N ^ 3 / 4) * 4 = (δ * N) * (N * N) := by ring
          nlinarith
        have hNN : 0 < N * N := by positivity
        exact le_of_mul_le_mul_right h9 hNN
    have : -(4 * a / N) = -(4 * a) / N := by ring
    rw [this, div_le_iff₀ hNpos]
    exact hfinal
  rw [abs_le]
  exact ⟨hlow, hup⟩

/-- **Section 10, bound for `j ≥ 3`.** If `4j ≤ n` then `|δ_j| ≤ 4(j-1)/n`. -/
theorem delta_bound {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (m : ℕ)
    (h4 : 4 * (m + 3) ≤ n) : |deltaj e (m + 3)| ≤ 4 * ((m : ℝ) + 2) / n := by
  have hid := Zc_identity e (m + 2) 0
  have hY := Yc_le e m 0
  have h32 := Nat.choose_succ_right_eq n (m + 2)
  have h21 := Nat.choose_succ_right_eq n (m + 1)
  have h10 := Nat.choose_succ_right_eq n m
  have hC2pos : 0 < n.choose (m + 2) := Nat.choose_pos (by omega)
  have hC3pos : 0 < n.choose (m + 3) := Nat.choose_pos (by omega)
  have hidR : ((m : ℝ) + 3) * (Zc e (m + 3) 0 : ℝ) + (Yc e (m + 2) 0 : ℝ) = (n.choose (m + 2) : ℝ) := by
    exact_mod_cast hid
  have hYR : ((m : ℝ) + 1) * (Yc e (m + 2) 0 : ℝ) ≤ (n : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast hY
  have h32R : (n.choose (m + 3) : ℝ) * ((m : ℝ) + 3) = (n.choose (m + 2) : ℝ) * ((n : ℝ) - ((m : ℝ) + 2)) := by
    have : ((n - (m + 2) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 2) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h32
  have h21R : (n.choose (m + 2) : ℝ) * ((m : ℝ) + 2) = (n.choose (m + 1) : ℝ) * ((n : ℝ) - ((m : ℝ) + 1)) := by
    have : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h21
  have h10R : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
    have : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub (by omega)]
    rw [← this]; exact_mod_cast h10
  have hN4 : 4 * ((m : ℝ) + 3) ≤ n := by exact_mod_cast h4
  have := delta_real (n : ℝ) (m : ℝ) _ _ _ _ _ _ (by positivity) hidR hYR h32R h21R h10R
    (by exact_mod_cast hC2pos) (by exact_mod_cast hC3pos) (by positivity) hN4
  rw [deltaj, pj]
  convert this using 2
  ring

#print axioms delta_bound
#print axioms delta_two

/-- Labelings with only two occupied classes `i` and `p` correspond to subsets (the class `i`). -/
theorem two_class_count {n K : ℕ} (v : Fin K → ℕ) (i p : Fin K) (hip : i ≠ p) (j : ℕ) (hj : j ≤ n)
    (hvi : v i = j) (hvp : v p = n - j) (hv0 : ∀ l, l ≠ i → l ≠ p → v l = 0)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((univ.filter (fun d : Fin n → Fin K => typeOf d = v)).filter
        (fun d => P (univ.filter (fun x => d x = i)))).card
      = (((univ : Finset (Fin n)).powersetCard j).filter P).card := by
  classical
  apply Finset.card_nbij' (fun d => univ.filter (fun x => d x = i))
    (fun D => fun x => if x ∈ D then i else p)
  · intro d hd
    rw [Finset.mem_coe] at hd ⊢
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    have hdt := (Finset.mem_filter.mp hd1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hd2⟩
    have := congrFun hdt i
    rw [hvi] at this; exact this
  · intro D hD
    rw [Finset.mem_coe] at hD ⊢
    obtain ⟨hD1, hD2⟩ := Finset.mem_filter.mp hD
    have hDc := (Finset.mem_powersetCard.mp hD1).2
    have hfilt : univ.filter (fun x => (if x ∈ D then i else p) = i) = D := by
      ext x; by_cases hx : x ∈ D <;> simp [hx, Ne.symm hip]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hfilt]; exact hD2⟩
    funext l
    unfold typeOf
    by_cases hli : l = i
    · subst hli; rw [hfilt, hDc, hvi]
    · by_cases hlp : l = p
      · subst hlp
        have : univ.filter (fun x => (if x ∈ D then i else l) = l) = Dᶜ := by
          ext x; by_cases hx : x ∈ D <;> simp [hx, hip]
        rw [this, Finset.card_compl, Fintype.card_fin, hDc, hvp]
      · rw [hv0 l hli hlp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        by_cases hx : x ∈ D <;> simp [hx] <;> [exact Ne.symm hli; exact Ne.symm hlp]
  · intro d hd
    rw [Finset.mem_coe] at hd
    have hdt := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    funext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hx
    · exact hx.symm
    · by_contra hne
      have hdx : typeOf d (d x) = 0 := by
        rw [hdt]; exact hv0 _ (fun h => hx h) (fun h => hne h.symm)
      have : 0 < typeOf d (d x) :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
  · intro D _
    ext x; by_cases hx : x ∈ D <;> simp [hx, Ne.symm hip]

/-- **Paper, Theorem 2 Step 3 (one small block).** If exactly class `i ≠ 0` is small, with all
    other classes (including the free class `0`) of size at least `M`, then
    `P = p_j n^{2-r} (1 + ϑ')` in the form `|P - p_j n^{-(k-1)}| ≤ p_j B`. -/
theorem single_small {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 2) → ℕ) (hw : ∑ i, w i = n) (i : Fin (k + 2)) (hi : i ≠ 0)
    (M : ℕ) (hM : ∀ l, l ≠ i → M ≤ w l) (hs : w i ≤ n - w i) (hm0 : 0 < n - w i) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w)).filter
        (fun c => ∀ a : Fin (k + 1), blockSum e c a.succ = 0)).card : ℝ) / cnt n (k + 2) w
        - pj e (w i) / (n : ℝ) ^ k|
      ≤ pj e (w i) * (((n - w i : ℕ) : ℝ) + 1) ^ (k + 1) *
          Real.exp (-((M : ℝ) / (n - w i : ℕ) * (((n - w i : ℕ) : ℝ) - ((n - (n - w i) : ℕ) : ℝ))) / 2) := by
  classical
  set S : Finset (Fin (k + 2)) := {i} with hSdef
  have hp : (0 : Fin (k + 2)) ∉ S := by simp [hSdef, Ne.symm hi]
  have hj : Sᶜ.card = k + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hSdef, Finset.card_singleton]; omega
  obtain ⟨eL, heL0⟩ := exists_eL S 0 hp hj
  have hwi : w i ≤ n := by
    rw [← hw]; exact Finset.single_le_sum (fun l _ => Nat.zero_le (w l)) (Finset.mem_univ i)
  set m' := n - w i with hm'def
  have hm' : m' = ∑ l ∈ Sᶜ, w l := by
    have := Finset.sum_add_sum_compl S w
    rw [hw, hSdef, Finset.sum_singleton] at this
    rw [hm'def, hSdef]; omega
  have hMS : ∀ l, l ∉ S → M ≤ w l := fun l hl => hM l (by simpa [hSdef] using hl)
  have hs' : n - m' ≤ m' := by omega
  set h : Fin (k + 2) → G := Fin.cons (∑ x, e x) (fun _ => 0) with hh
  have CE := cond_exact e w S 0 hp eL heL0 M hMS m' hm' hm0 hs' h
  have hevent : ((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w)).filter
        (fun c => ∀ a : Fin (k + 1), blockSum e c a.succ = 0))
      = univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w ∧
          ∀ l, l ≠ 0 → blockSum e c l = h l) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free e c 0))
  rw [hevent]
  -- the merged count is the subset count
  set w' := mergedType S 0 w m' with hw'
  have hTcount : ((univ.filter (fun d : Fin n → Fin (k + 2) => typeOf d = w')).filter
      (fun d => ∀ l ∈ S, blockSum e d l = h l)).card = Zc e (w i) 0 := by
    have hhi : h i = 0 := by
      obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hi
      rw [← ha, hh, Fin.cons_succ]
    have := two_class_count w' i 0 hi (w i) hwi (by simp [hw', mergedType, hSdef])
      (by simp [hw', mergedType, hSdef, Ne.symm hi, hm'def])
      (by intro l h1 h2; simp [hw', mergedType, hSdef, h1, h2])
      (fun D => ∑ x ∈ D, e x = 0)
    rw [Zc, ← this]
    congr 1
    refine Finset.filter_congr (fun d _ => ?_)
    simp only [hSdef, Finset.mem_singleton, forall_eq, hhi, blockSum]
  have hcntw' : cnt n (k + 2) w' = n.choose (w i) := by
    have := two_class_count w' i 0 hi (w i) hwi (by simp [hw', mergedType, hSdef])
      (by simp [hw', mergedType, hSdef, Ne.symm hi, hm'def])
      (by intro l h1 h2; simp [hw', mergedType, hSdef, h1, h2])
      (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [cnt, this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsplit := cnt_split w hw S 0 hp eL m' hm'
  rw [hTcount] at CE
  set X := cnt m' (k + 1) (fun b => w (eL b).1) with hX
  have hsum : ∑ b, w (eL b).1 = m' := by
    rw [eL.sum_comp (fun l : {l // l ∉ S} => w l.1), hm']
    rw [← Finset.sum_subtype Sᶜ (fun l => by simp) w]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast cnt_pos m' (k + 1) hm0 _ hsum
  have hCpos : (0 : ℝ) < (n.choose (w i) : ℝ) := by exact_mod_cast Nat.choose_pos hwi
  have hcnt : (cnt n (k + 2) w : ℝ) = (n.choose (w i) : ℝ) * X := by
    rw [hsplit, ← hw', hcntw']; push_cast; ring
  rw [hcnt]
  set Bv : ℝ := ((m' : ℝ) + 1) ^ (k + 1) *
      Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hBv
  have hdiv : ∀ A : ℝ, A / ((n.choose (w i) : ℝ) * X) - pj e (w i) / (n : ℝ) ^ k
      = (A - (Zc e (w i) 0 : ℝ) * (X / (n : ℝ) ^ k)) / ((n.choose (w i) : ℝ) * X) := by
    intro A; rw [pj]; field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hCpos hXpos), div_le_iff₀ (mul_pos hCpos hXpos)]
  calc _ ≤ (Zc e (w i) 0 : ℝ) * (X * Bv) := CE
    _ = pj e (w i) * Bv * ((n.choose (w i) : ℝ) * X) := by rw [pj]; field_simp
    _ = _ := by rw [hBv]; ring

#print axioms single_small

/-- **Paper Lemma 4.** If `3 r² (L+1) ≤ n` (r = k+1 classes) and `L ≥ 6 r log(n+1)`, then
    `P(ℓ) ≤ 2 n^{-(r-1)}`. -/
theorem lemma4_sharp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n) (hpos : ∀ i, 0 < w i)
    (hn : 3 * ((k + 1) * ((k + 1) * (L + 1))) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ L) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0)).card : ℝ)
      ≤ (cnt n (k + 1) w : ℝ) * (2 / (n : ℝ) ^ k) := by
  classical
  have hn1 : 1 ≤ n := by
    rw [← hw]
    exact le_trans (hpos 0) (Finset.single_le_sum (fun i _ => Nat.zero_le (w i)) (Finset.mem_univ 0))
  have hL1 : 1 ≤ L := by
    have hlog : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                       linarith)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (0 : ℝ) < L := by nlinarith
    exact_mod_cast this
  have hkk : 1 ≤ (k + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn4 : 4 ≤ n := by nlinarith
  have hn' : 4 * (k * L) ≤ n := by nlinarith
  obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image (univ : Finset (Fin (k + 1))) w ⟨0, Finset.mem_univ _⟩
  have hwp : n ≤ (k + 1) * w p := by
    rw [← hw]
    calc ∑ i, w i ≤ ∑ _i : Fin (k + 1), w p := Finset.sum_le_sum (fun i _ => hpmax i (Finset.mem_univ _))
      _ = (k + 1) * w p := by simp
  have hLp : L ≤ w p := by
    by_contra hcon
    push Not at hcon
    have : (k + 1) * w p < (k + 1) * L := Nat.mul_lt_mul_of_pos_left hcon (Nat.succ_pos k)
    nlinarith
  set S := univ.filter (fun i : Fin (k + 1) => w i < L) with hSdef
  have hp : p ∉ S := by simp [hSdef]; omega
  have hpc : p ∈ Sᶜ := Finset.mem_compl.mpr hp
  set j := Sᶜ.card - 1 with hjdef
  have hj : Sᶜ.card = j + 1 := by
    have := Finset.card_pos.mpr ⟨p, hpc⟩; omega
  obtain ⟨m', hm'⟩ : ∃ m', m' = ∑ i ∈ Sᶜ, w i := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ S, w i + m' = n := by rw [hm', Finset.sum_add_sum_compl, hw]
  have hScard : S.card ≤ k + 1 := by
    calc S.card ≤ (univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
      _ = k + 1 := by simp
  have hScard' : S.card ≤ k := by
    have : S ⊆ univ.erase p := fun i hi => Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hi), Finset.mem_univ _⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  have hSsum : ∑ i ∈ S, w i ≤ (k + 1) * L := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, L := Finset.sum_le_sum (fun i hi => by
            simp [hSdef] at hi; omega)
      _ = S.card * L := by simp
      _ ≤ k * L := Nat.mul_le_mul_right _ hScard'
      _ ≤ (k + 1) * L := Nat.mul_le_mul_right _ (Nat.le_succ k)
  have hSsum' : ∑ i ∈ S, w i ≤ k * L := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, L := Finset.sum_le_sum (fun i hi => by
            simp [hSdef] at hi; omega)
      _ = S.card * L := by simp
      _ ≤ k * L := Nat.mul_le_mul_right _ hScard'
  have h4s : 4 * (n - m') ≤ n := by
    have : n - m' = ∑ i ∈ S, w i := by omega
    rw [this]; omega
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  have hM : ∀ i, i ∉ S → L ≤ w i := by
    intro i hi; simp [hSdef] at hi; exact hi
  have CB := cond_bound e w hw S p hp (fun i _ => hpos i) hj L hM m' hm' hm0 hs
    (Fin.cons (∑ x, e x) (fun _ => 0))
  have hcard_eq : ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = 0))
      = univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧
          ∀ i, i ≠ p → blockSum e c i = (Fin.cons (∑ x, e x) (fun _ => 0) : Fin (k + 1) → G) i) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free e c p))
  rw [hcard_eq]
  refine le_trans CB ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- real arithmetic
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hxpos : (0 : ℝ) < n := by linarith
  have hmR : (3 : ℝ) * n ≤ 4 * m' := by
    have : 3 * n ≤ 4 * m' := by omega
    exact_mod_cast this
  have hmle : (m' : ℝ) ≤ n := by exact_mod_cast (show m' ≤ n by omega)
  have hmpos : (0 : ℝ) < m' := by exact_mod_cast hm0
  have hsub : ((n - m' : ℕ) : ℝ) = n - m' := by rw [Nat.cast_sub (by omega)]
  have hSj : S.card + j = k := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this; omega
  have hjk : j ≤ k := by omega
  -- the Lemma 2 error
  set B : ℝ := ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  have hexp : Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ (2 * (k + 1)) := by
    rw [hsub]
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have h1 : (L : ℝ) / 3 ≤ (L : ℝ) / m' * ((m' : ℝ) - (n - m')) / 2 := by
      have : (L : ℝ) / m' * ((m' : ℝ) - (n - m')) = L * ((2 * m' - n) / m') := by
        field_simp; ring
      rw [this]
      have h2 : (2 : ℝ) / 3 ≤ (2 * m' - n) / m' := by
        rw [le_div_iff₀ hmpos]; linarith
      have := mul_le_mul_of_nonneg_left h2 hL0
      linarith
    have hlog : 2 * (((k + 1 : ℕ) : ℝ)) * Real.log ((n : ℝ) + 1) ≤ (L : ℝ) / 3 := by
      push_cast; linarith
    rw [← exp_neg_nat_mul_log (2 * (k + 1)) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    push_cast at hlog ⊢
    linarith
  have hB1 : B ≤ 1 / (n : ℝ) ^ j * (1 / ((n : ℝ) + 1)) := by
    have hA : ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) := by
      calc ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (j + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hjk)
    calc B ≤ ((n : ℝ) + 1) ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (2 * (k + 1))) := by
          rw [hB]; exact mul_le_mul hA hexp (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) + 1) ^ (k + 1) := by
          have hne : ((n : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1) ^ (2 * (k + 1)) = ((n : ℝ) + 1) ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) by
            rw [← pow_add]; ring_nf]
          field_simp
      _ ≤ 1 / (n : ℝ) ^ j * (1 / ((n : ℝ) + 1)) := by
          rw [div_mul_div_comm, one_mul]
          apply one_div_le_one_div_of_le (by positivity)
          calc (n : ℝ) ^ j * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ j * ((n : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
            _ = ((n : ℝ) + 1) ^ (j + 1) := by ring
            _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- m' ≥ n - (k+1) L and 3 (k+1)^2 (L+1) ≤ n
  have hmL : n - (k + 1) * L ≤ m' := by
    have : (k + 1) * L = k * L + L := by ring
    omega
  have hmLR : (n : ℝ) - ((k : ℝ) + 1) * L ≤ m' := by
    have : ((n - (k + 1) * L : ℕ) : ℝ) ≤ m' := by exact_mod_cast hmL
    have hle : (k + 1) * L ≤ n := by nlinarith
    rw [Nat.cast_sub hle] at this; push_cast at this; linarith
  have hnR : 3 * (((k : ℝ) + 1) * (((k : ℝ) + 1) * ((L : ℝ) + 1))) ≤ n := by exact_mod_cast hn
  set q : ℝ := ((k : ℝ) + 1) * L / n with hq
  have hq0 : 0 ≤ q := by positivity
  have hqk : ((k : ℝ) + 1) * q ≤ 1 / 3 := by
    rw [hq, mul_div_assoc', div_le_iff₀ hxpos]
    have : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
    nlinarith
  have hq1 : q ≤ 1 / 3 := by
    have : q ≤ ((k : ℝ) + 1) * q := le_mul_of_one_le_left hq0 (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    linarith
  have hm1q : (n : ℝ) * (1 - q) ≤ m' := by
    have : (n : ℝ) * (1 - q) = n - ((k : ℝ) + 1) * L := by rw [hq]; field_simp
    rw [this]; exact hmLR
  -- (1/m')^|S| ≤ (3/2)/n^|S|
  have hScardk : (S.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hScard
  have hbern : 1 - (S.card : ℝ) * q ≤ (1 - q) ^ S.card := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) S.card
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpow23 : (2 : ℝ) / 3 ≤ (1 - q) ^ S.card := by
    have : (S.card : ℝ) * q ≤ ((k : ℝ) + 1) * q := mul_le_mul_of_nonneg_right hScardk hq0
    linarith
  have hf1 : (1 / (m' : ℝ)) ^ S.card ≤ (3 / 2) / (n : ℝ) ^ S.card := by
    have h1 : ((n : ℝ) * (1 - q)) ^ S.card ≤ (m' : ℝ) ^ S.card :=
      pow_le_pow_left₀ (mul_nonneg hxpos.le (by linarith)) hm1q _
    have h2 : (2 / 3) * (n : ℝ) ^ S.card ≤ (m' : ℝ) ^ S.card := by
      rw [mul_pow] at h1
      have := mul_le_mul_of_nonneg_left hpow23 (pow_nonneg hxpos.le S.card)
      linarith
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsum2 : 1 / (n : ℝ) ^ j + B ≤ (1 / (n : ℝ) ^ j) * (5 / 4) := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hp : 0 ≤ 1 / (n : ℝ) ^ j := by positivity
    nlinarith
  calc (1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + B)
      ≤ ((3 / 2) / (n : ℝ) ^ S.card) * ((1 / (n : ℝ) ^ j) * (5 / 4)) :=
        mul_le_mul hf1 hsum2 (by positivity) (by positivity)
    _ = (15 / 8) / (n : ℝ) ^ k := by
        have hk : (n : ℝ) ^ k = (n : ℝ) ^ S.card * (n : ℝ) ^ j := by rw [← pow_add, hSj]
        rw [hk]; field_simp; ring
    _ ≤ 2 / (n : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms lemma4_sharp

/-! ## Section 10: classes of `Llab K` are the gaps between consecutive times -/

theorem Llab_eq_iff_cnt {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (q : Fin n)
    (i : Fin (k + 1)) (hi : 0 < i.val) : Llab (k := k) K q = i ↔ cntBelow K q = i.val := by
  have hle := cntBelow_le K q
  rw [hK] at hle
  simp only [Llab, Fin.ext_iff]
  constructor
  · intro h
    rcases Nat.lt_or_ge (cntBelow K q) (k + 1) with hlt | hge
    · rwa [Nat.mod_eq_of_lt hlt] at h
    · have : cntBelow K q = k + 1 := by omega
      rw [this, Nat.mod_self] at h; omega
  · intro h; rw [h, Nat.mod_eq_of_lt i.isLt]

/-- Class `i ≥ 1` of `Llab K` is the interval `(a, b]` between the times of ranks `i-1` and `i`. -/
theorem class_succ_eq {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (i : Fin (k + 1))
    (hi : 0 < i.val) (a b : Fin n) (ha : a ∈ K) (hb : b ∈ K)
    (haj : cntBelow K a = i.val - 1) (hbj : cntBelow K b = i.val) :
    univ.filter (fun q => Llab (k := k) K q = i) = Finset.Ioc a b := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc]
  rw [Llab_eq_iff_cnt K hK q i hi]
  constructor
  · intro hq
    constructor
    · by_contra h
      push Not at h
      have := (le_iff_cntBelow K ha q).mp h
      omega
    · by_contra h
      push Not at h
      have := lt_of_cntBelow_lt K hb h
      omega
  · rintro ⟨h1, h2⟩
    have := (le_iff_cntBelow K hb q).mp h2
    have := lt_of_cntBelow_lt K ha h1
    omega

theorem class_succ_card {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (i : Fin (k + 1))
    (hi : 0 < i.val) (a b : Fin n) (ha : a ∈ K) (hb : b ∈ K)
    (haj : cntBelow K a = i.val - 1) (hbj : cntBelow K b = i.val) :
    typeOf (Llab (k := k) K) i = b.val - a.val := by
  unfold typeOf
  rw [class_succ_eq K hK i hi a b ha hb haj hbj, Fin.card_Ioc]

/-- Class `0` is everything up to the first time and after the last time. -/
theorem class_zero_eq {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (a b : Fin n)
    (ha : a ∈ K) (hb : b ∈ K) (ha0 : cntBelow K a = 0) (hbk : cntBelow K b = k) :
    univ.filter (fun q => Llab (k := k) K q = 0) = Finset.Iic a ∪ Finset.Ioi b := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Iic,
    Finset.mem_Ioi]
  have hle := cntBelow_le K q
  rw [hK] at hle
  simp only [Llab, Fin.ext_iff, Fin.val_zero]
  constructor
  · intro h
    rcases Nat.lt_or_ge (cntBelow K q) (k + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      left
      by_contra hq
      push Not at hq
      have := lt_of_cntBelow_lt K ha hq
      omega
    · right
      by_contra hq
      push Not at hq
      have := (le_iff_cntBelow K hb q).mp hq
      omega
  · rintro (h | h)
    · have := (le_iff_cntBelow K ha q).mp h
      rw [show cntBelow K q = 0 by omega]; simp
    · have := lt_of_cntBelow_lt K hb h
      rw [show cntBelow K q = k + 1 by omega, Nat.mod_self]

theorem class_zero_card {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (a b : Fin n)
    (ha : a ∈ K) (hb : b ∈ K) (ha0 : cntBelow K a = 0) (hbk : cntBelow K b = k) :
    typeOf (Llab (k := k) K) 0 = (a.val + 1) + (n - 1 - b.val) := by
  unfold typeOf
  rw [class_zero_eq K hK a b ha hb ha0 hbk]
  have hab : a ≤ b := by
    have := (le_iff_cntBelow K hb a).mpr (by omega)
    exact this
  have hdisj : Disjoint (Finset.Iic a) (Finset.Ioi b) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_Iic] at h1; rw [Finset.mem_Ioi] at h2
    exact absurd (lt_of_lt_of_le (lt_of_lt_of_le h2 h1) hab) (lt_irrefl b)
  rw [Finset.card_union_of_disjoint hdisj, Fin.card_Iic, Fin.card_Ioi]

#print axioms class_succ_card
#print axioms class_zero_card

/-- Times `a ∈ K` followed in `K` by `a+2`, with `a+1 ∉ K`. -/
def s2set {n : ℕ} (K : Finset (Fin n)) : Finset (Fin n) :=
  K.filter (fun a => (∃ b ∈ K, b.val = a.val + 2) ∧ ∀ c ∈ K, c.val ≠ a.val + 1)

theorem cnt_next {n : ℕ} (K : Finset (Fin n)) (a b : Fin n) (ha : a ∈ K) (hb : b ∈ K)
    (hab : b.val = a.val + 2) (hc : ∀ c ∈ K, c.val ≠ a.val + 1) : cntBelow K b = cntBelow K a + 1 := by
  have h1 := lt_of_cntBelow_lt K ha (show a < b by rw [Fin.lt_iff_val_lt_val]; omega)
  have h2 : cntBelow K b ≤ cntBelow K a + 1 := by
    unfold cntBelow
    have hsub : K.filter (· < b) ⊆ insert a (K.filter (· < a)) := by
      intro x hx
      obtain ⟨hxK, hxb⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_insert, Finset.mem_filter]
      rw [Fin.lt_iff_val_lt_val] at hxb
      by_cases hxa : x = a
      · left; exact hxa
      · right
        refine ⟨hxK, ?_⟩
        rw [Fin.lt_iff_val_lt_val]
        have hne : x.val ≠ a.val := fun h => hxa (Fin.ext h)
        have := hc x hxK
        omega
    calc (K.filter (· < b)).card ≤ (insert a (K.filter (· < a))).card := Finset.card_le_card hsub
      _ ≤ (K.filter (· < a)).card + 1 := Finset.card_insert_le _ _
  omega

/-- For each set of times, the size-2 gaps correspond to `s2set`. -/
theorem card_gap_two {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) :
    (univ.filter (fun i : Fin (k + 1) => i ≠ 0 ∧ typeOf (Llab (k := k) K) i = 2)).card
      = (s2set K).card := by
  symm
  apply Finset.card_bij (fun a ha => (⟨cntBelow K a + 1, by
      obtain ⟨haK, ⟨b, hb, hab⟩, hc⟩ := Finset.mem_filter.mp ha
      have := cnt_next K a b haK hb hab hc
      have := cntBelow_lt K hb
      omega⟩ : Fin (k + 1)))
  · intro a ha
    obtain ⟨haK, ⟨b, hb, hab⟩, hc⟩ := Finset.mem_filter.mp ha
    have hnext := cnt_next K a b haK hb hab hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h; rw [Fin.ext_iff] at h; simp at h
    · rw [class_succ_card K hK _ (by simp) a b haK hb (by simp) (by simp [hnext])]
      omega
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at h
    have h1 := (Finset.mem_filter.mp ha₁).1
    have h2 := (Finset.mem_filter.mp ha₂).1
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact absurd h (ne_of_lt (cntBelow_strictMono K h1 h2 hlt))
    · exact heq
    · exact absurd h (ne_of_gt (cntBelow_strictMono K h2 h1 hgt))
  · intro i hi
    obtain ⟨hi0, hi2⟩ := (Finset.mem_filter.mp hi).2
    have hipos : 0 < i.val := by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · exact absurd (Fin.ext h) hi0
      · exact h
    obtain ⟨a, ha, haj⟩ := cntBelow_surj K (i.val - 1) (by rw [hK]; omega)
    obtain ⟨b, hb, hbj⟩ := cntBelow_surj K i.val (by rw [hK]; exact i.isLt)
    have hsize := class_succ_card K hK i hipos a b ha hb haj hbj
    rw [hi2] at hsize
    have hab : b.val = a.val + 2 := by
      have : a < b := by
        by_contra h; push Not at h
        have := (le_iff_cntBelow K ha b).mp h; omega
      rw [Fin.lt_iff_val_lt_val] at this; omega
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ⟨b, hb, hab⟩, ?_⟩, ?_⟩
    · intro c hc hca
      have h1 := lt_of_cntBelow_lt K ha (show a < c by rw [Fin.lt_iff_val_lt_val]; omega)
      have h2 := lt_of_cntBelow_lt K hc (show c < b by rw [Fin.lt_iff_val_lt_val]; omega)
      omega
    · ext; simp [haj]; omega

/-- Sets of size `k+2` containing `a` and `a+2` but not `a+1`: `C(n-3, k)` of them. -/
theorem card_with_gap_two_at {n k : ℕ} (a : Fin n) (ha : a.val + 2 < n) :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun K => a ∈ s2set K)).card
      = (n - 3).choose k := by
  classical
  set a1 : Fin n := ⟨a.val + 1, by omega⟩
  set a2 : Fin n := ⟨a.val + 2, ha⟩
  have h01 : a ≠ a1 := by intro h; rw [Fin.ext_iff] at h; simp [a1] at h
  have h02 : a ≠ a2 := by intro h; rw [Fin.ext_iff] at h; simp [a2] at h
  have h12 : a1 ≠ a2 := by intro h; rw [Fin.ext_iff] at h; simp [a1, a2] at h
  set U : Finset (Fin n) := univ \ {a, a1, a2} with hU
  have hUcard : U.card = n - 3 := by
    rw [hU, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [h12]),
      Finset.card_singleton]
  have hmem : ∀ K : Finset (Fin n), a ∈ s2set K ↔ a ∈ K ∧ a2 ∈ K ∧ a1 ∉ K := by
    intro K
    unfold s2set
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨haK, ⟨b, hb, hab⟩, hc⟩
      have : b = a2 := Fin.ext (by simp [a2, hab])
      refine ⟨haK, this ▸ hb, fun h => hc a1 h (by simp [a1])⟩
    · rintro ⟨haK, ha2K, ha1K⟩
      refine ⟨haK, ⟨a2, ha2K, by simp [a2]⟩, fun c hc hca => ?_⟩
      have : c = a1 := Fin.ext (by simp [a1, hca])
      exact ha1K (this ▸ hc)
  rw [← hUcard, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun K => (K.erase a).erase a2) (fun K' => insert a (insert a2 K'))
  · intro K hK
    rw [Finset.mem_coe, Finset.mem_filter] at hK
    obtain ⟨hKP, hs⟩ := hK
    obtain ⟨haK, ha2K, ha1K⟩ := (hmem K).mp hs
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      rw [hU, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hx.2.1, fun h => ha1K (h ▸ hx.2.2), hx.1⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h02, ha2K⟩), Finset.card_erase_of_mem haK,
        (Finset.mem_powersetCard.mp hKP).2]
      omega
  · intro K' hK'
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hK'
    have hnot : ∀ x ∈ K', x ≠ a ∧ x ≠ a1 ∧ x ≠ a2 := by
      intro x hx
      have := hK'.1 hx
      rw [hU, Finset.mem_sdiff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact this.2
    have ha2n : a2 ∉ K' := fun h => (hnot a2 h).2.2 rfl
    have han : a ∉ insert a2 K' := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact h02 h
      · exact (hnot a h).1 rfl
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, (hmem _).mpr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
    · rw [Finset.card_insert_of_notMem han, Finset.card_insert_of_notMem ha2n, hK'.2]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm h01, h12, fun h => (hnot a1 h).2.1 rfl⟩
  · intro K hK
    rw [Finset.mem_coe, Finset.mem_filter] at hK
    obtain ⟨haK, ha2K, _⟩ := (hmem K).mp hK.2
    simp only
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm h02, ha2K⟩), Finset.insert_erase haK]
  · intro K' hK'
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hK'
    have hnot : ∀ x ∈ K', x ≠ a ∧ x ≠ a2 := by
      intro x hx
      have := hK'.1 hx
      rw [hU, Finset.mem_sdiff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact ⟨this.2.1, this.2.2.2⟩
    simp only
    rw [Finset.erase_insert (by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact h02 h
      · exact (hnot a h).1 rfl)]
    rw [Finset.erase_insert (fun h => (hnot a2 h).2 rfl)]

/-- **Total number of size-2 gaps.** Summed over all `(k+3)`-sets of times, the number of gaps of
    size `2` is `(n-2) C(n-3, k+1)`. -/
theorem sum_gap_two {n k : ℕ} (hn : 2 ≤ n) :
    ∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2),
      (univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i = 2)).card
      = (n - 2) * (n - 3).choose k := by
  classical
  rw [Finset.sum_congr rfl (fun K hK => card_gap_two K (Finset.mem_powersetCard.mp hK).2)]
  have h1 : ∀ K : Finset (Fin n), (s2set K).card = ∑ a : Fin n, if a ∈ s2set K then 1 else 0 := by
    intro K
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : Fin n, (∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2), if a ∈ s2set K then 1 else 0)
      = if a.val + 2 < n then (n - 3).choose k else 0 := by
    intro a
    rw [← Finset.card_filter]
    split_ifs with ha
    · exact card_with_gap_two_at a ha
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro K _ hK
      obtain ⟨_, ⟨b, _, hab⟩, _⟩ := Finset.mem_filter.mp hK
      have := b.isLt
      omega
  simp_rw [h2]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (univ.filter (fun a : Fin n => a.val + 2 < n)) = Finset.Iio (⟨n - 2, by omega⟩ : Fin n) := by
    ext a; simp [Fin.lt_iff_val_lt_val]; omega
  rw [this, Fin.card_Iio]

#print axioms sum_gap_two

/-! ## Section 10: counting tuples with small gaps -/

/-- Points within `L` after some point of `T`. -/
def Xset {n : ℕ} (L : ℕ) (T : Finset (Fin n)) : Finset (Fin n) :=
  T.biUnion (fun a => univ.filter (fun b : Fin n => a.val < b.val ∧ b.val < a.val + L))

theorem card_Xset {n : ℕ} (L : ℕ) (T : Finset (Fin n)) : (Xset L T).card ≤ T.card * L := by
  unfold Xset
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ a ∈ T, (univ.filter (fun b : Fin n => a.val < b.val ∧ b.val < a.val + L)).card
      ≤ ∑ _a ∈ T, L := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        calc _ ≤ (Finset.Ioo a.val (a.val + L)).card := by
              apply Finset.card_le_card_of_injOn (fun b : Fin n => b.val)
              · intro b hb
                obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hb
                rw [Finset.mem_coe, Finset.mem_Ioo]; exact ⟨h1, h2⟩
              · intro b1 _ b2 _ h; exact Fin.ext h
          _ ≤ L := by rw [Nat.card_Ioo]; omega
    _ = T.card * L := by rw [Finset.sum_const, smul_eq_mul]

/-- The ranks-`(i-1)` and `i` times of `K`, for `1 ≤ i ≤ k`. -/
theorem exists_gap_ends {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (i : Fin (k + 1))
    (hi : 0 < i.val) : ∃ a ∈ K, ∃ b ∈ K, cntBelow K a = i.val - 1 ∧ cntBelow K b = i.val ∧ a < b := by
  obtain ⟨a, ha, haj⟩ := cntBelow_surj K (i.val - 1) (by rw [hK]; omega)
  obtain ⟨b, hb, hbj⟩ := cntBelow_surj K i.val (by rw [hK]; exact i.isLt)
  refine ⟨a, ha, b, hb, haj, hbj, ?_⟩
  by_contra h; push Not at h
  have := (le_iff_cntBelow K ha b).mp h; omega

/-- Sets of `k+2` times with some gap (class `i ≥ 1`) smaller than `L`: at most `(k+1) L C(n,k+1)`. -/
theorem card_some_small_gap {n k L : ℕ} :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter
      (fun K => ∃ i : Fin (k + 2), i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i < L)).card
      ≤ (k + 1) * L * n.choose (k + 1) := by
  classical
  have hsub : ((univ : Finset (Fin n)).powersetCard (k + 2)).filter
      (fun K => ∃ i : Fin (k + 2), i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i < L)
      ⊆ ((univ : Finset (Fin n)).powersetCard (k + 1)).biUnion
          (fun K' => (Xset L K').image (fun b => insert b K')) := by
    intro K hK
    obtain ⟨hKP, i, hi0, hiL⟩ := Finset.mem_filter.mp hK
    have hKc := (Finset.mem_powersetCard.mp hKP).2
    have hipos : 0 < i.val := by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · exact absurd (Fin.ext h) hi0
      · exact h
    obtain ⟨a, ha, b, hb, haj, hbj, hab⟩ := exists_gap_ends K hKc i hipos
    rw [class_succ_card K hKc i hipos a b ha hb haj hbj] at hiL
    rw [Finset.mem_biUnion]
    refine ⟨K.erase b, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hb, hKc]; rfl⟩
    · rw [Finset.mem_image]
      refine ⟨b, ?_, Finset.insert_erase hb⟩
      unfold Xset
      rw [Finset.mem_biUnion]
      refine ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · exact hab
      · rw [Fin.lt_iff_val_lt_val] at hab; omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ K' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ((Xset L K').image (fun b => insert b K')).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _K' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), (k + 1) * L := by
        refine Finset.sum_le_sum (fun K' hK' => le_trans Finset.card_image_le ?_)
        have := card_Xset L K'
        rwa [(Finset.mem_powersetCard.mp hK').2] at this
    _ = (k + 1) * L * n.choose (k + 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring

#print axioms card_some_small_gap

/-- Sets of `k+2` times whose class `0` is small or which have two small gaps:
    at most `(k(k+1)+1) L² C(n,k)`. -/
theorem card_type_iii {n k L : ℕ} :
    (((univ : Finset (Fin n)).powersetCard (k + 2)).filter
      (fun K => typeOf (Llab (k := k + 1) K) 0 < L ∨
        ∃ i i' : Fin (k + 2), i ≠ i' ∧ i ≠ 0 ∧ i' ≠ 0 ∧
          typeOf (Llab (k := k + 1) K) i < L ∧ typeOf (Llab (k := k + 1) K) i' < L)).card
      ≤ (k * (k + 1) + 1) * L * L * n.choose k := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard k with hP
  set S2 := P.biUnion (fun K'' => (Xset L K'').biUnion
    (fun x => (Xset L (insert x K'')).image (fun x' => insert x' (insert x K'')))) with hS2
  set A0 := (univ : Finset (Fin n)).filter (fun x => x.val < L) with hA0
  set B0 := (univ : Finset (Fin n)).filter (fun y => n - 1 - y.val < L) with hB0
  set S0 := P.biUnion (fun K'' => (A0 ×ˢ B0).image (fun xy => insert xy.1 (insert xy.2 K''))) with hS0
  have hsub : ((univ : Finset (Fin n)).powersetCard (k + 2)).filter
      (fun K => typeOf (Llab (k := k + 1) K) 0 < L ∨
        ∃ i i' : Fin (k + 2), i ≠ i' ∧ i ≠ 0 ∧ i' ≠ 0 ∧
          typeOf (Llab (k := k + 1) K) i < L ∧ typeOf (Llab (k := k + 1) K) i' < L) ⊆ S0 ∪ S2 := by
    intro K hK
    obtain ⟨hKP, hcase⟩ := Finset.mem_filter.mp hK
    have hKc := (Finset.mem_powersetCard.mp hKP).2
    rw [Finset.mem_union]
    rcases hcase with h0 | ⟨i, i', hii', hi0, hi'0, hiL, hi'L⟩
    · left
      obtain ⟨a, ha, ha0⟩ := cntBelow_surj K 0 (by rw [hKc]; omega)
      obtain ⟨b, hb, hbk⟩ := cntBelow_surj K (k + 1) (by rw [hKc]; omega)
      rw [class_zero_card K hKc a b ha hb ha0 hbk] at h0
      have hab : a ≠ b := by intro h; rw [h] at ha0; omega
      rw [hS0, Finset.mem_biUnion]
      refine ⟨(K.erase a).erase b, ?_, ?_⟩
      · rw [hP, Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩), Finset.card_erase_of_mem ha, hKc]
        rfl
      · rw [Finset.mem_image]
        refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by show a.val < L; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show n - 1 - b.val < L; omega⟩⟩, ?_⟩
        simp only
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩), Finset.insert_erase ha]
    · right
      -- order the two gaps
      have key : ∀ i i' : Fin (k + 2), i.val < i'.val → i ≠ 0 → i' ≠ 0 →
          typeOf (Llab (k := k + 1) K) i < L → typeOf (Llab (k := k + 1) K) i' < L → K ∈ S2 := by
        intro i i' hlt hi0 hi'0 hiL hi'L
        have hipos : 0 < i.val := by
          rcases Nat.eq_zero_or_pos i.val with h | h
          · exact absurd (Fin.ext h) hi0
          · exact h
        have hi'pos : 0 < i'.val := by omega
        obtain ⟨a, ha, b, hb, haj, hbj, hab⟩ := exists_gap_ends K hKc i hipos
        obtain ⟨a', ha', b', hb', ha'j, hb'j, ha'b'⟩ := exists_gap_ends K hKc i' hi'pos
        rw [class_succ_card K hKc i hipos a b ha hb haj hbj] at hiL
        rw [class_succ_card K hKc i' hi'pos a' b' ha' hb' ha'j hb'j] at hi'L
        have hbb' : b < b' := by
          by_contra h; push Not at h
          have := (le_iff_cntBelow K hb b').mp h; omega
        have hbne : b ≠ b' := ne_of_lt hbb'
        rw [hS2, Finset.mem_biUnion]
        refine ⟨(K.erase b').erase b, ?_, ?_⟩
        · rw [hP, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbne, hb⟩), Finset.card_erase_of_mem hb', hKc]
          rfl
        · rw [Finset.mem_biUnion]
          refine ⟨b, ?_, ?_⟩
          · unfold Xset
            rw [Finset.mem_biUnion]
            refine ⟨a, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ?_⟩⟩
            · refine Finset.mem_erase.mpr ⟨ne_of_lt hab, Finset.mem_erase.mpr ⟨?_, ha⟩⟩
              exact ne_of_lt (lt_trans hab hbb')
            · rw [Fin.lt_iff_val_lt_val] at hab; omega
          · rw [Finset.mem_image]
            refine ⟨b', ?_, ?_⟩
            · unfold Xset
              rw [Finset.mem_biUnion]
              refine ⟨a', ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'b', ?_⟩⟩
              · rw [Finset.mem_insert]
                by_cases ha'b : a' = b
                · left; exact ha'b
                · right
                  exact Finset.mem_erase.mpr ⟨ha'b, Finset.mem_erase.mpr ⟨ne_of_lt ha'b', ha'⟩⟩
              · rw [Fin.lt_iff_val_lt_val] at ha'b'; omega
            · rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hbne, hb⟩), Finset.insert_erase hb']
      rcases lt_or_gt_of_ne (fun h : i.val = i'.val => hii' (Fin.ext h)) with h | h
      · exact key i i' h hi0 hi'0 hiL hi'L
      · exact key i' i h hi'0 hi0 hi'L hiL
  have hA0c : A0.card ≤ L := by
    calc A0.card ≤ (range L).card := by
          apply Finset.card_le_card_of_injOn (fun a : Fin n => a.val)
          · intro a ha
            rw [Finset.mem_coe, Finset.mem_range]
            exact (Finset.mem_filter.mp ha).2
          · intro a1 _ a2 _ h; exact Fin.ext h
      _ = L := Finset.card_range L
  have hB0c : B0.card ≤ L := by
    calc B0.card ≤ (range L).card := by
          apply Finset.card_le_card_of_injOn (fun a : Fin n => n - 1 - a.val)
          · intro a ha
            rw [Finset.mem_coe, Finset.mem_range]
            exact (Finset.mem_filter.mp ha).2
          · intro a1 _ a2 _ h
            have := a1.isLt; have := a2.isLt
            exact Fin.ext (by simp only at h; omega)
      _ = L := Finset.card_range L
  have hS0c : S0.card ≤ L * L * n.choose k := by
    calc S0.card ≤ ∑ K'' ∈ P, ((A0 ×ˢ B0).image (fun xy => insert xy.1 (insert xy.2 K''))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _K'' ∈ P, L * L := by
          refine Finset.sum_le_sum (fun K'' _ => le_trans Finset.card_image_le ?_)
          rw [Finset.card_product]; exact Nat.mul_le_mul hA0c hB0c
      _ = L * L * n.choose k := by
          rw [Finset.sum_const, smul_eq_mul, hP, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]; ring
  have hS2c : S2.card ≤ k * (k + 1) * L * L * n.choose k := by
    calc S2.card ≤ ∑ K'' ∈ P, ((Xset L K'').biUnion
          (fun x => (Xset L (insert x K'')).image (fun x' => insert x' (insert x K'')))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _K'' ∈ P, (k * L) * ((k + 1) * L) := by
          refine Finset.sum_le_sum (fun K'' hK'' => ?_)
          have hK''c := (Finset.mem_powersetCard.mp hK'').2
          refine le_trans Finset.card_biUnion_le ?_
          calc ∑ x ∈ Xset L K'', ((Xset L (insert x K'')).image (fun x' => insert x' (insert x K''))).card
              ≤ ∑ _x ∈ Xset L K'', (k + 1) * L := by
                refine Finset.sum_le_sum (fun x _ => le_trans Finset.card_image_le ?_)
                refine le_trans (card_Xset L _) (Nat.mul_le_mul_right _ ?_)
                calc (insert x K'').card ≤ K''.card + 1 := Finset.card_insert_le _ _
                  _ = k + 1 := by rw [hK''c]
            _ = (Xset L K'').card * ((k + 1) * L) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (k * L) * ((k + 1) * L) := by
                apply Nat.mul_le_mul_right
                have := card_Xset L K''; rwa [hK''c] at this
      _ = k * (k + 1) * L * L * n.choose k := by
          rw [Finset.sum_const, smul_eq_mul, hP, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]; ring
  calc _ ≤ (S0 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S0.card + S2.card := Finset.card_union_le _ _
    _ ≤ L * L * n.choose k + k * (k + 1) * L * L * n.choose k := add_le_add hS0c hS2c
    _ = (k * (k + 1) + 1) * L * L * n.choose k := by ring

#print axioms card_type_iii

/-! ## Section 10: Theorem 2 per-`r` estimate -/

theorem collision_large {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (hn : 0 < n) (hcard : Fintype.card G = n) (e : Fin n ≃ G) (K : Finset (Fin n))
    (hK : K.card = k + 2) (hL : ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = typeOf (Llab (k := k + 1) K))).filter
        (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) - 1 / (n : ℝ) ^ (k + 1)|
      ≤ ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) := by
  have hcomp : ((((univ : Finset (Fin n)).map ⟨e, e.injective⟩)ᶜ).card : ℝ) = 0 := by
    have : ((univ : Finset (Fin n)).map ⟨e, e.injective⟩) = univ := by
      apply Finset.eq_univ_of_forall
      intro x
      rw [Finset.mem_map]
      exact ⟨e.symm x, Finset.mem_univ _, by simp⟩
    rw [this, Finset.compl_univ, Finset.card_empty, Nat.cast_zero]
  have hl2 := lemma2 (k := k + 1) hn e e.injective (typeOf (Llab (k := k + 1) K)) (typeOf_sum _) L
    hL (by rw [hcomp]; positivity) (fun _ => 0)
  rw [hcard, hcomp] at hl2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp : -((L : ℝ) / n * ((n : ℝ) - 0)) / 2 = -(L : ℝ) / 2 := by
    rw [sub_zero, div_mul_cancel₀ _ hnR.ne']
  rw [hexp] at hl2
  refine le_trans hl2 ?_
  have hfrac : ((n : ℝ) ^ (k + 1) - 1) / (n : ℝ) ^ (k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  calc _ ≤ 1 * (((n : ℝ) + 1) ^ (k + 1 + 1) * Real.exp (-(L : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by ring

/-- `(n-2) C(n-3,k) / n^{k+1}` is `1/k!` up to `(k+1)(k+2)/(k! n)`. -/
theorem gap_two_ratio (n k : ℕ) (hn : k + 3 ≤ n) :
    |((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ)|
      ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hup : ((n - 3).choose k : ℝ) ≤ ((n - 3 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k _
  have hlo : (((n - 3) + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ ((n - 3).choose k : ℝ) :=
    Nat.pow_le_choose k _
  have e1 : (((n - 3) + 1 - k : ℕ) : ℝ) = (n : ℝ) - (k + 2) := by
    rw [show n - 3 + 1 - k = n - (k + 2) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e3 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1] at hlo; rw [e2] at hup; rw [e3]
  have hn3 : (k : ℝ) + 3 ≤ n := by exact_mod_cast hn
  have hpos1 : 0 ≤ (n : ℝ) - (k + 2) := by linarith
  -- upper: (n-2)(n-3)^k ≤ n^{k+1}
  have hU : ((n : ℝ) - 2) * ((n - 3).choose k : ℝ) ≤ (n : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by
    calc ((n : ℝ) - 2) * ((n - 3).choose k : ℝ) ≤ (n : ℝ) * (((n : ℝ) - 3) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul (by linarith) hup (by positivity) hN.le
      _ ≤ (n : ℝ) * ((n : ℝ) ^ k / (k.factorial : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hN.le
          apply div_le_div_of_nonneg_right _ hf.le
          exact pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = (n : ℝ) ^ (k + 1) / (k.factorial : ℝ) := by ring
  -- lower: (n-2)(n-k-2)^k ≥ (n - k - 2)^{k+1} ≥ n^{k+1} (1 - (k+1)(k+2)/n)
  have hbern : 1 - ((k : ℝ) + 1) * (((k : ℝ) + 2) / n) ≤ (1 - ((k : ℝ) + 2) / n) ^ (k + 1) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(((k : ℝ) + 2) / n) by
      have : ((k : ℝ) + 2) / n ≤ 1 := by rw [div_le_one hN]; linarith
      linarith) (k + 1)
    push_cast at h
    simpa [sub_eq_add_neg, mul_neg] using h
  have hL : (n : ℝ) ^ (k + 1) * (1 - ((k : ℝ) + 1) * (((k : ℝ) + 2) / n)) / (k.factorial : ℝ)
      ≤ ((n : ℝ) - 2) * ((n - 3).choose k : ℝ) := by
    have h1 : ((n : ℝ) - (k + 2)) ^ (k + 1) = (n : ℝ) ^ (k + 1) * (1 - ((k : ℝ) + 2) / n) ^ (k + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    calc (n : ℝ) ^ (k + 1) * (1 - ((k : ℝ) + 1) * (((k : ℝ) + 2) / n)) / (k.factorial : ℝ)
        ≤ (n : ℝ) ^ (k + 1) * (1 - ((k : ℝ) + 2) / n) ^ (k + 1) / (k.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ hf.le
          exact mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = ((n : ℝ) - (k + 2)) ^ (k + 1) / (k.factorial : ℝ) := by rw [h1]
      _ = ((n : ℝ) - (k + 2)) * (((n : ℝ) - (k + 2)) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ ((n : ℝ) - 2) * ((n - 3).choose k : ℝ) :=
          mul_le_mul (by linarith) hlo (by positivity) (by linarith)
  have hNk : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hNk]
    have : (n : ℝ) ^ (k + 1) * (1 - ((k : ℝ) + 1) * (((k : ℝ) + 2) / n)) / (k.factorial : ℝ)
        = (-(((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n)) + 1 / (k.factorial : ℝ)) * (n : ℝ) ^ (k + 1) := by
      field_simp
      ring
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hNk]
    have : (n : ℝ) ^ (k + 1) / (k.factorial : ℝ) = (1 / (k.factorial : ℝ)) * (n : ℝ) ^ (k + 1) := by ring
    have h0 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n) * (n : ℝ) ^ (k + 1) := by positivity
    nlinarith

#print axioms gap_two_ratio

theorem pj_le_one {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) :
    pj e j ≤ 1 := by
  unfold pj
  by_cases h : (n.choose j : ℝ) = 0
  · rw [h, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem tcount_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    1 ≤ tcount G ∧ tcount G ≤ Fintype.card G := by
  unfold tcount
  refine ⟨Finset.card_pos.mpr ⟨0, by simp⟩, ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem abs_delta_two_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (hn : 2 ≤ n) : |deltaj e 2| ≤ 1 := by
  rw [delta_two e hn]
  have hcard : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  obtain ⟨h1, h2⟩ := tcount_bounds G
  rw [hcard] at h2
  have h1R : (1 : ℝ) ≤ tcount G := by exact_mod_cast h1
  have h2R : (tcount G : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [abs_le]; constructor
  · rw [le_div_iff₀ hn1]; linarith
  · rw [div_le_iff₀ hn1]; linarith

/-- The per-tuple estimate behind Theorem 2. -/
theorem per_K_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (k L : ℕ)
    (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (n + 1) ≤ L)
    (H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ n) (K : Finset (Fin n)) (hK : K.card = k + 2) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = typeOf (Llab (k := k + 1) K))).filter
        (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
        / cnt n (k + 2) (typeOf (Llab (k := k + 1) K)) - 1 / (n : ℝ) ^ (k + 1)
        - deltaj e 2 * ((univ.filter (fun i : Fin (k + 2) =>
            i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i = 2)).card : ℝ) / (n : ℝ) ^ (k + 1)|
      ≤ (if ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i then 1 / ((n : ℝ) + 1) ^ (2 * k + 5)
         else if (typeOf (Llab (k := k + 1) K) 0 < L ∨
            ∃ i i' : Fin (k + 2), i ≠ i' ∧ i ≠ 0 ∧ i' ≠ 0 ∧
              typeOf (Llab (k := k + 1) K) i < L ∧ typeOf (Llab (k := k + 1) K) i' < L)
           then ((k : ℝ) + 3) / (n : ℝ) ^ (k + 1)
           else 4 * (L : ℝ) / (n : ℝ) ^ (k + 2) + 1 / ((n : ℝ) + 1) ^ (k + 4)) := by
  classical
  have hcard : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  set w := typeOf (Llab (k := k + 1) K) with hwdef
  have hwsum : ∑ i, w i = n := typeOf_sum _
  have hwpos : ∀ i, 0 < w i := Llab_classes_nonempty K hK
  -- basic size facts
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (k + 2) * ((k + 2) * (L + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogpos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                      linarith)
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hnL : 12 * (L + 1) ≤ n := by
    have h4 : 4 ≤ (k + 2) * (k + 2) := by nlinarith
    have : 4 * (L + 1) ≤ (k + 2) * ((k + 2) * (L + 1)) := by
      calc 4 * (L + 1) ≤ ((k + 2) * (k + 2)) * (L + 1) := Nat.mul_le_mul_right _ h4
        _ = (k + 2) * ((k + 2) * (L + 1)) := by ring
    omega
  have hn2 : 2 ≤ n := by omega
  have hNk : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  set g := ((univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ w i = 2)).card : ℝ) with hg
  have hg0 : 0 ≤ g := by positivity
  have hgk : g ≤ (k : ℝ) + 1 := by
    have : (univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ w i = 2)).card ≤ k + 1 := by
      have hsub : univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ w i = 2) ⊆ univ.erase 0 := by
        intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have h' : ((univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ w i = 2)).card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast this
    rw [hg]; exact h'
  have hδ2 := abs_delta_two_le e hn2
  set R := (((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w)).filter
        (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ) / cnt n (k + 2) w with hR
  have hR0 : 0 ≤ R := by rw [hR]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  split_ifs with hA hC
  · -- all classes large
    have hg_zero : g = 0 := by
      rw [hg]; norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi; have := hA i; omega
    rw [hg_zero, mul_zero, zero_div, sub_zero]
    refine le_trans (collision_large hn1 hcard e K hK hA) ?_
    have hexp : Real.exp (-(L : ℝ) / 2) ≤ 1 / ((n : ℝ) + 1) ^ (3 * k + 7) := by
      rw [← exp_neg_nat_mul_log (3 * k + 7) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    calc ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2)
        ≤ ((n : ℝ) + 1) ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ (3 * k + 7)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by
          rw [show 3 * k + 7 = (k + 2) + (2 * k + 5) by ring, pow_add]
          field_simp
          ring
  · -- small class 0 or two small gaps: Lemma 4
    have hL4 := lemma4_sharp (k := k + 1) (L := L) e w hwsum hwpos H2 (by push_cast; nlinarith)
    have hc : (0 : ℝ) < cnt n (k + 2) w := by exact_mod_cast cnt_pos n (k + 2) hn1 w hwsum
    have hRle : R ≤ 2 / (n : ℝ) ^ (k + 1) := by
      rw [hR, div_le_iff₀ hc]; linarith [hL4]
    have h1 : 0 ≤ 1 / (n : ℝ) ^ (k + 1) := by positivity
    have h2 : |deltaj e 2 * g / (n : ℝ) ^ (k + 1)| ≤ ((k : ℝ) + 1) / (n : ℝ) ^ (k + 1) := by
      rw [abs_div, abs_of_pos hNk, abs_mul, abs_of_nonneg hg0]
      apply div_le_div_of_nonneg_right _ hNk.le
      calc |deltaj e 2| * g ≤ 1 * ((k : ℝ) + 1) := mul_le_mul hδ2 hgk hg0 (by norm_num)
        _ = (k : ℝ) + 1 := one_mul _
    have h3 : |R - 1 / (n : ℝ) ^ (k + 1)| ≤ 2 / (n : ℝ) ^ (k + 1) := by
      rw [abs_le]; constructor
      · have : 1 / (n : ℝ) ^ (k + 1) ≤ 2 / (n : ℝ) ^ (k + 1) :=
          div_le_div_of_nonneg_right (by norm_num) hNk.le
        linarith
      · linarith
    calc |R - 1 / (n : ℝ) ^ (k + 1) - deltaj e 2 * g / (n : ℝ) ^ (k + 1)|
        ≤ |R - 1 / (n : ℝ) ^ (k + 1)| + |deltaj e 2 * g / (n : ℝ) ^ (k + 1)| := abs_sub _ _
      _ ≤ 2 / (n : ℝ) ^ (k + 1) + ((k : ℝ) + 1) / (n : ℝ) ^ (k + 1) := add_le_add h3 h2
      _ = ((k : ℝ) + 3) / (n : ℝ) ^ (k + 1) := by ring
  · -- exactly one small gap
    push Not at hA
    obtain ⟨i, hiL⟩ := hA
    have hw0 : L ≤ w 0 := by
      by_contra h; push Not at h; exact hC (Or.inl h)
    have hi0 : i ≠ 0 := by intro h; rw [h] at hiL; omega
    have huniq : ∀ l, l ≠ i → L ≤ w l := by
      intro l hl
      by_contra h; push Not at h
      by_cases hl0 : l = 0
      · rw [hl0] at h; omega
      · exact hC (Or.inr ⟨i, l, Ne.symm hl, hi0, hl0, hiL, h⟩)
    set j := w i with hj
    have hj1 : 1 ≤ j := hwpos i
    have hjn : 4 * j ≤ n := by omega
    have hs : j ≤ n - j := by omega
    have hm0 : 0 < n - j := by omega
    have hSS := single_small e w hwsum i hi0 L huniq hs hm0
    rw [← hR] at hSS
    -- g = [j = 2]
    have hgj : g = if j = 2 then 1 else 0 := by
      rw [hg]
      have : univ.filter (fun l : Fin (k + 2) => l ≠ 0 ∧ w l = 2)
          = if j = 2 then {i} else ∅ := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj2
        · rw [Finset.mem_singleton]
          constructor
          · rintro ⟨hl0, hl2⟩
            by_contra hli
            have := huniq l hli; omega
          · intro hli; rw [hli]; exact ⟨hi0, by rw [← hj]; exact hj2⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro hl0 hl2
          by_cases hli : l = i
          · rw [hli, ← hj] at hl2; exact hj2 hl2
          · have := huniq l hli; omega
      rw [this]; split_ifs <;> simp
    -- the δ part
    have hdelta : |pj e j / (n : ℝ) ^ k - 1 / (n : ℝ) ^ (k + 1) - deltaj e 2 * g / (n : ℝ) ^ (k + 1)|
        ≤ 4 * (L : ℝ) / (n : ℝ) ^ (k + 2) := by
      have hpj : pj e j / (n : ℝ) ^ k - 1 / (n : ℝ) ^ (k + 1) = deltaj e j / (n : ℝ) ^ (k + 1) := by
        rw [deltaj, pow_succ]; field_simp
      rw [hpj, ← sub_div, abs_div, abs_of_pos hNk]
      have hNk2 : (n : ℝ) ^ (k + 2) = (n : ℝ) ^ (k + 1) * n := by ring
      rw [hNk2, div_le_div_iff₀ hNk (by positivity)]
      have hL0 : (0 : ℝ) ≤ L := by positivity
      rcases Nat.lt_or_ge j 3 with hj3 | hj3
      · interval_cases j
        · rw [hgj, if_neg (by norm_num), mul_zero, sub_zero, delta_one e hn1, abs_zero, zero_mul]
          positivity
        · rw [hgj, if_pos rfl, mul_one, sub_self, abs_zero, zero_mul]
          positivity
      · rw [hgj, if_neg (by omega), mul_zero, sub_zero]
        obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
        have hdb := delta_bound e m (by omega)
        rw [← hm] at hdb
        have hmL : (m : ℝ) + 2 ≤ L := by
          have : m + 2 ≤ L := by omega
          exact_mod_cast this
        rw [le_div_iff₀ hN] at hdb
        calc |deltaj e j| * ((n : ℝ) ^ (k + 1) * n) = (|deltaj e j| * n) * (n : ℝ) ^ (k + 1) := by ring
          _ ≤ (4 * ((m : ℝ) + 2)) * (n : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right hdb hNk.le
          _ ≤ 4 * (L : ℝ) * (n : ℝ) ^ (k + 1) := by
              apply mul_le_mul_of_nonneg_right _ hNk.le; linarith
    -- the conditioning error
    have hBexp : pj e j * (((n - j : ℕ) : ℝ) + 1) ^ (k + 1) *
        Real.exp (-((L : ℝ) / (n - j : ℕ) * (((n - j : ℕ) : ℝ) - ((n - (n - j) : ℕ) : ℝ))) / 2)
        ≤ 1 / ((n : ℝ) + 1) ^ (k + 4) := by
      have hpj1 := pj_le_one e j
      have hpj0 : 0 ≤ pj e j := by unfold pj; positivity
      have e1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub (by omega)]
      have e2 : ((n - (n - j) : ℕ) : ℝ) = j := by rw [show n - (n - j) = j by omega]
      rw [e1, e2]
      have hjR : (4 : ℝ) * j ≤ n := by exact_mod_cast hjn
      have hm' : (0 : ℝ) < (n : ℝ) - j := by linarith
      have hexp : Real.exp (-((L : ℝ) / ((n : ℝ) - j) * (((n : ℝ) - j) - j)) / 2)
          ≤ 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by
        have h1 : (L : ℝ) / 3 ≤ (L : ℝ) / ((n : ℝ) - j) * (((n : ℝ) - j) - j) / 2 := by
          have : (L : ℝ) / ((n : ℝ) - j) * (((n : ℝ) - j) - j) = L * ((((n : ℝ) - j) - j) / ((n : ℝ) - j)) := by
            ring
          rw [this]
          have h2 : (2 : ℝ) / 3 ≤ (((n : ℝ) - j) - j) / ((n : ℝ) - j) := by
            rw [le_div_iff₀ hm']; linarith
          have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ L by positivity)
          linarith
        rw [← exp_neg_nat_mul_log (2 * k + 5) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hA : ((n : ℝ) - j + 1) ^ (k + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) :=
        pow_le_pow_left₀ (show (0 : ℝ) ≤ (n : ℝ) - j + 1 by linarith)
          (show (n : ℝ) - j + 1 ≤ (n : ℝ) + 1 by linarith) (k + 1)
      calc pj e j * ((n : ℝ) - j + 1) ^ (k + 1) *
            Real.exp (-((L : ℝ) / ((n : ℝ) - j) * (((n : ℝ) - j) - j)) / 2)
          ≤ 1 * ((n : ℝ) + 1) ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (2 * k + 5)) := by
            apply mul_le_mul (mul_le_mul hpj1 hA (by positivity) (by norm_num)) hexp (by positivity)
              (by positivity)
        _ = 1 / ((n : ℝ) + 1) ^ (k + 4) := by
            rw [one_mul, show 2 * k + 5 = (k + 1) + (k + 4) by ring, pow_add]
            field_simp
            ring
    calc |R - 1 / (n : ℝ) ^ (k + 1) - deltaj e 2 * g / (n : ℝ) ^ (k + 1)|
        = |(pj e j / (n : ℝ) ^ k - 1 / (n : ℝ) ^ (k + 1) - deltaj e 2 * g / (n : ℝ) ^ (k + 1))
            + (R - pj e j / (n : ℝ) ^ k)| := by ring_nf
      _ ≤ |pj e j / (n : ℝ) ^ k - 1 / (n : ℝ) ^ (k + 1) - deltaj e 2 * g / (n : ℝ) ^ (k + 1)|
            + |R - pj e j / (n : ℝ) ^ k| := abs_add_le _ _
      _ ≤ 4 * (L : ℝ) / (n : ℝ) ^ (k + 2) + 1 / ((n : ℝ) + 1) ^ (k + 4) :=
          add_le_add hdelta (le_trans hSS hBexp)

#print axioms per_K_bound

theorem choose_div_pow_le_inv_fact (n m : ℕ) (hn : 0 < n) :
    (n.choose m : ℝ) / (n : ℝ) ^ m ≤ 1 / (m.factorial : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) m n
  have hN : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hN]
  calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := h
    _ = 1 / (m.factorial : ℝ) * (n : ℝ) ^ m := by ring

/-- The collision probability of a set of `k+2` times, as a labeling ratio. -/
noncomputable def ratioK {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (k : ℕ)
    (K : Finset (Fin n)) : ℝ :=
  (((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = typeOf (Llab (k := k + 1) K))).filter
      (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = 0)).card : ℝ)
    / cnt n (k + 2) (typeOf (Llab (k := k + 1) K))

/-- Number of gaps of size 2. -/
noncomputable def gK {n : ℕ} (k : ℕ) (K : Finset (Fin n)) : ℝ :=
  ((univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i = 2)).card : ℝ)

/-- Predicate: class 0 small or two small gaps. -/
def typeC {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : Prop :=
  typeOf (Llab (k := k + 1) K) 0 < L ∨
    ∃ i i' : Fin (k + 2), i ≠ i' ∧ i ≠ 0 ∧ i' ≠ 0 ∧
      typeOf (Llab (k := k + 1) K) i < L ∧ typeOf (Llab (k := k + 1) K) i' < L

instance {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : Decidable (typeC k L K) := by
  unfold typeC; infer_instance

/-- The per-tuple bound. -/
noncomputable def bndK {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : ℝ :=
  if ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i then 1 / ((n : ℝ) + 1) ^ (2 * k + 5)
  else if typeC k L K then ((k : ℝ) + 3) / (n : ℝ) ^ (k + 1)
  else 4 * (L : ℝ) / (n : ℝ) ^ (k + 2) + 1 / ((n : ℝ) + 1) ^ (k + 4)

theorem Cr_eq_sum_ratio (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (k : ℕ) :
    Cr G n (k + 2) = ∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2), ratioK e k K := by
  rw [Cr_eq_sum G n (k + 2)]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  exact collision_prob (k := k + 1) e K (Finset.mem_powersetCard.mp hK).2

theorem sum_gK {n : ℕ} (k : ℕ) (hn : 2 ≤ n) :
    ∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2), gK k K
      = ((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) := by
  have := sum_gap_two (n := n) (k := k) hn
  unfold gK
  exact_mod_cast this

theorem sum_bndK_le {n : ℕ} (k L : ℕ) (hn1 : 1 ≤ n) (hL1 : (1 : ℝ) ≤ L) :
    ∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2), bndK k L K
      ≤ 1 / n + (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n) := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  set PA := P.filter (fun K => ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i) with hPA
  set PC := (P.filter (fun K => ¬ ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i)).filter
    (fun K => typeC k L K) with hPC
  set PB := (P.filter (fun K => ¬ ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i)).filter
    (fun K => ¬ typeC k L K) with hPB
  have hsum : ∑ K ∈ P, bndK k L K = PA.card * (1 / ((n : ℝ) + 1) ^ (2 * k + 5))
      + (PC.card * (((k : ℝ) + 3) / (n : ℝ) ^ (k + 1))
      + PB.card * (4 * (L : ℝ) / (n : ℝ) ^ (k + 2) + 1 / ((n : ℝ) + 1) ^ (k + 4))) := by
    unfold bndK
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hPAc : (PA.card : ℝ) ≤ n.choose (k + 2) := by
    rw [← hP]; exact_mod_cast Finset.card_filter_le _ _
  have hPCc : (PC.card : ℝ) ≤ ((k * (k + 1) + 1) * L * L * n.choose k : ℕ) := by
    have hsub : PC ⊆ P.filter (fun K => typeOf (Llab (k := k + 1) K) 0 < L ∨
        ∃ i i' : Fin (k + 2), i ≠ i' ∧ i ≠ 0 ∧ i' ≠ 0 ∧
          typeOf (Llab (k := k + 1) K) i < L ∧ typeOf (Llab (k := k + 1) K) i' < L) := by
      intro K hK
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans card_type_iii
  have hPBc : (PB.card : ℝ) ≤ ((k + 1) * L * n.choose (k + 1) : ℕ) := by
    have hsub : PB ⊆ P.filter (fun K => ∃ i : Fin (k + 2), i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i < L) := by
      intro K hK
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hK
      obtain ⟨hKP, hA⟩ := Finset.mem_filter.mp h1
      refine Finset.mem_filter.mpr ⟨hKP, ?_⟩
      push Not at hA
      obtain ⟨i, hi⟩ := hA
      refine ⟨i, ?_, hi⟩
      intro h0; rw [h0] at hi; exact h2 (Or.inl hi)
    exact_mod_cast (Finset.card_le_card hsub).trans card_some_small_gap
  have hPBc' : (PB.card : ℝ) ≤ n.choose (k + 2) := by
    rw [← hP]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_filter_le _ _)
  -- the numeric pieces
  have hch : (n.choose (k + 2) : ℝ) ≤ (n : ℝ) ^ (k + 2) := by
    have := Nat.choose_le_pow_div (α := ℝ) (k + 2) n
    refine le_trans this (div_le_self (by positivity) ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hT1 : (n.choose (k + 2) : ℝ) * (1 / ((n : ℝ) + 1) ^ (2 * k + 5))
      + (n.choose (k + 2) : ℝ) * (1 / ((n : ℝ) + 1) ^ (k + 4)) ≤ 1 / n := by
    have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1 : 1 / ((n : ℝ) + 1) ^ (2 * k + 5) ≤ 1 / ((n : ℝ) + 1) ^ (k + 4) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have h2 : (n : ℝ) ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ (k + 4)) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      have hp : ((n : ℝ) + 1) ^ (k + 4) = ((n : ℝ) + 1) ^ (k + 2) * ((n : ℝ) + 1) ^ 2 := by
        rw [← pow_add]
      rw [hp, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN.le (by linarith) _) (by positivity)
    have h3 : 2 * (1 / ((n : ℝ) + 1) ^ 2) ≤ 1 / n := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hN]; nlinarith
    have h4 : (n.choose (k + 2) : ℝ) * (1 / ((n : ℝ) + 1) ^ (k + 4)) ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hch (by positivity)) h2
    have h5 : (n.choose (k + 2) : ℝ) * (1 / ((n : ℝ) + 1) ^ (2 * k + 5)) ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h4
    linarith
  have hT2 : (((k * (k + 1) + 1) * L * L * n.choose k : ℕ) : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ (k + 1))
      ≤ ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n) := by
    have hc := choose_div_pow_le_inv_fact n k hn1
    have hNk' : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hrw : (((k * (k + 1) + 1) * L * L * n.choose k : ℕ) : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ (k + 1))
        = ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / n * ((n.choose k : ℝ) / (n : ℝ) ^ k) := by
      push_cast; rw [pow_succ]; field_simp
    rw [hrw]
    calc ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / n * ((n.choose k : ℝ) / (n : ℝ) ^ k)
        ≤ ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / n * (1 / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by field_simp
  have hT3 : (((k + 1) * L * n.choose (k + 1) : ℕ) : ℝ) * (4 * (L : ℝ) / (n : ℝ) ^ (k + 2))
      ≤ 4 * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n) := by
    have hc := choose_div_pow_le_inv_fact n (k + 1) hn1
    rw [Nat.factorial_succ] at hc
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hrw : (((k + 1) * L * n.choose (k + 1) : ℕ) : ℝ) * (4 * (L : ℝ) / (n : ℝ) ^ (k + 2))
        = 4 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 / n * ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1)) := by
      push_cast; rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; field_simp
    rw [hrw]
    push_cast at hc
    calc 4 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 / n * ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1))
        ≤ 4 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 / n * (1 / (((k : ℝ) + 1) * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by field_simp
  rw [hsum]
  have hc1 : 0 ≤ 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by positivity
  have hc2 : 0 ≤ ((k : ℝ) + 3) / (n : ℝ) ^ (k + 1) := by positivity
  have hc3a : 0 ≤ 4 * (L : ℝ) / (n : ℝ) ^ (k + 2) := by positivity
  have hc3b : 0 ≤ 1 / ((n : ℝ) + 1) ^ (k + 4) := by positivity
  have e1 := mul_le_mul_of_nonneg_right hPAc hc1
  have e2 := le_trans (mul_le_mul_of_nonneg_right hPCc hc2) hT2
  have e3 := le_trans (mul_le_mul_of_nonneg_right hPBc hc3a) hT3
  have e4 := mul_le_mul_of_nonneg_right hPBc' hc3b
  have hsplit : (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n)
      = ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n)
        + 4 * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n) := by ring
  rw [hsplit, mul_add (PB.card : ℝ)]
  linarith

theorem final_poly (k L : ℝ) (hk : 0 ≤ k) (hL : 1 ≤ L) (n : ℝ) (hn : 0 < n) (f : ℝ) (hf : 0 < f) :
    1 / n + ((k ^ 2 + k + 1) * (k + 3) + 4) * L ^ 2 / (f * n) + (k + 1) * (k + 2) / (f * n)
      ≤ (1 + (k + 3) ^ 3 * L ^ 2 / f) / n := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hA : (k + 1) * (k + 2) ≤ (k + 1) * (k + 2) * L ^ 2 :=
    le_mul_of_one_le_right (by positivity) hL2
  have hpoly : ((k ^ 2 + k + 1) * (k + 3) + 4) * L ^ 2 + (k + 1) * (k + 2) ≤ (k + 3) ^ 3 * L ^ 2 := by
    have hB : ((k ^ 2 + k + 1) * (k + 3) + 4) * L ^ 2 + (k + 1) * (k + 2) * L ^ 2
        ≤ (k + 3) ^ 3 * L ^ 2 := by
      have : (k ^ 2 + k + 1) * (k + 3) + 4 + (k + 1) * (k + 2) ≤ (k + 3) ^ 3 := by nlinarith
      nlinarith
    linarith
  have hrw : 1 / n + ((k ^ 2 + k + 1) * (k + 3) + 4) * L ^ 2 / (f * n) + (k + 1) * (k + 2) / (f * n)
      = (1 + (((k ^ 2 + k + 1) * (k + 3) + 4) * L ^ 2 + (k + 1) * (k + 2)) / f) / n := by
    field_simp; ring
  rw [hrw]
  apply div_le_div_of_nonneg_right _ hn.le
  have := div_le_div_of_nonneg_right hpoly hf.le
  linarith

/-- **Theorem 2, Step 4 of the paper.** For `r = k+2`, with `L ≥ (6r+3) log(n+1)` and
    `3 r² (L+1) ≤ n`:
    `C_r = C(n,r) n^{1-r} - (t-1)/((n-1)(r-2)!) + E_r` with `|E_r| ≤ (1 + (r+1)^3 L²/(r-2)!)/n`. -/
theorem Cr_second (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k L : ℕ)
    (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (Fintype.card G + 1) ≤ L)
    (H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ Fintype.card G) :
    |Cr G (Fintype.card G) (k + 2)
        - ((Fintype.card G).choose (k + 2) : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) / (((Fintype.card G : ℝ) - 1) * (k.factorial : ℝ))|
      ≤ (1 + ((k : ℝ) + 3) ^ 3 * (L : ℝ) ^ 2 / (k.factorial : ℝ)) / Fintype.card G := by
  classical
  set n := Fintype.card G with hndef
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (k + 2) * ((k + 2) * (L + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogpos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL1 : (1 : ℝ) ≤ L := by
    have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                        linarith)
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    nlinarith
  have hnk3 : k + 3 ≤ n := by
    have h4 : 4 ≤ (k + 2) * (k + 2) := by nlinarith
    have : (k + 2) * 1 ≤ (k + 2) * ((k + 2) * (L + 1)) :=
      Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    omega
  have hn2 : 2 ≤ n := by omega
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  set δ2 := deltaj e 2 with hδ2
  have hδ2abs : |δ2| ≤ 1 := abs_delta_two_le e hn2
  have hterm : ∀ K ∈ P, |ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1)|
      ≤ bndK k L K := by
    intro K hK
    have := per_K_bound e k L H1 H2 K (Finset.mem_powersetCard.mp hK).2
    unfold ratioK gK bndK typeC
    exact this
  have hD : |∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))|
      ≤ ∑ K ∈ P, bndK k L K :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
  have hsumeq : ∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))
      = Cr G n (k + 2) - (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
        - δ2 * (((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Cr_eq_sum_ratio G e k, Finset.sum_const,
      nsmul_eq_mul, hP, ← Finset.sum_div, ← Finset.mul_sum, sum_gK k hn2]
    ring
  have hident : Cr G n (k + 2) - (n.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
      + ((tcount G : ℝ) - 1) / (((n : ℝ) - 1) * (k.factorial : ℝ))
      = ∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))
        + δ2 * (((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ)) := by
    rw [hsumeq, hδ2, delta_two e hn2]
    have hn1R : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    field_simp
    ring
  rw [hident]
  have hGR := gap_two_ratio n k hnk3
  have hE2 : |δ2 * (((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))|
      ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n) := by
    rw [abs_mul]
    calc |δ2| * |_| ≤ 1 * (((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n)) :=
          mul_le_mul hδ2abs hGR (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hsb := sum_bndK_le k L hn1 hL1
  have hfp := final_poly (k : ℝ) (L : ℝ) hk0 hL1 (n : ℝ) hN (k.factorial : ℝ) hf
  calc _ ≤ |∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))|
        + |δ2 * (((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ) / (n : ℝ) ^ (k + 1) - 1 / (k.factorial : ℝ))| :=
        abs_add_le _ _
    _ ≤ (1 / n + (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2 / ((k.factorial : ℝ) * n))
        + ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((k.factorial : ℝ) * n) := add_le_add (le_trans hD hsb) hE2
    _ ≤ _ := hfp

#print axioms Cr_second

/-! ## Theorem 2: assembly -/

theorem pow5_le_factorial (k : ℕ) : (k + 3) ^ 5 * 2 ^ k ≤ 20000 * k.factorial := by
  rcases Nat.lt_or_ge k 7 with hk | hk
  · interval_cases k <;> norm_num [Nat.factorial]
  · induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      rw [Nat.factorial_succ]
      have h1 : 10 * (k + 4) ≤ 11 * (k + 3) := by omega
      have h2 : (10 * (k + 4)) ^ 5 ≤ (11 * (k + 3)) ^ 5 := Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow] at h2
      have h8 : 8 * (k + 3) ^ 5 ≤ (k + 1) * (k + 3) ^ 5 := Nat.mul_le_mul_right _ (by omega)
      have h5 : 100000 * (2 * (k + 4) ^ 5) ≤ 100000 * ((k + 1) * (k + 3) ^ 5) := by
        calc 100000 * (2 * (k + 4) ^ 5) = 2 * (10 ^ 5 * (k + 4) ^ 5) := by ring
          _ ≤ 2 * (11 ^ 5 * (k + 3) ^ 5) := Nat.mul_le_mul_left _ h2
          _ = (2 * 11 ^ 5) * (k + 3) ^ 5 := by ring
          _ ≤ (100000 * 8) * (k + 3) ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 100000 * (8 * (k + 3) ^ 5) := by ring
          _ ≤ 100000 * ((k + 1) * (k + 3) ^ 5) := Nat.mul_le_mul_left _ h8
      have h4 : 2 * (k + 4) ^ 5 ≤ (k + 1) * (k + 3) ^ 5 := Nat.le_of_mul_le_mul_left h5 (by norm_num)
      calc (k + 1 + 3) ^ 5 * 2 ^ (k + 1) = (2 * (k + 4) ^ 5) * 2 ^ k := by ring
        _ ≤ ((k + 1) * (k + 3) ^ 5) * 2 ^ k := Nat.mul_le_mul_right _ h4
        _ = (k + 1) * ((k + 3) ^ 5 * 2 ^ k) := by ring
        _ ≤ (k + 1) * (20000 * k.factorial) := Nat.mul_le_mul_left _ ih
        _ = 20000 * ((k + 1) * k.factorial) := by ring

theorem series_bound (R : ℕ) :
    ∑ k ∈ range R, ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) ≤ 1440000 := by
  have hterm : ∀ k : ℕ, ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ)
      ≤ 720000 * ((1 : ℝ) / 2) ^ k := by
    intro k
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h := pow5_le_factorial k
    have hR : ((k : ℝ) + 3) ^ 5 * 2 ^ k ≤ 20000 * (k.factorial : ℝ) := by exact_mod_cast h
    have h6 : (6 * (k : ℝ) + 16) ^ 2 ≤ 36 * ((k : ℝ) + 3) ^ 2 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [div_le_iff₀ hf]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hh : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    calc ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2
        ≤ ((k : ℝ) + 3) ^ 3 * (36 * ((k : ℝ) + 3) ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 36 * (((k : ℝ) + 3) ^ 5 * 2 ^ k) * ((1 : ℝ) / 2) ^ k := by
          rw [show 36 * (((k : ℝ) + 3) ^ 5 * 2 ^ k) * ((1 : ℝ) / 2) ^ k
            = 36 * ((k : ℝ) + 3) ^ 5 * (((1 : ℝ) / 2) ^ k * 2 ^ k) by ring, hh]; ring
      _ ≤ 36 * (20000 * (k.factorial : ℝ)) * ((1 : ℝ) / 2) ^ k := by gcongr
      _ = 720000 * ((1 : ℝ) / 2) ^ k * (k.factorial : ℝ) := by ring
  calc _ ≤ ∑ k ∈ range R, 720000 * ((1 : ℝ) / 2) ^ k := Finset.sum_le_sum (fun k _ => hterm k)
    _ = 720000 * ∑ k ∈ range R, ((1 : ℝ) / 2) ^ k := by rw [Finset.mul_sum]
    _ ≤ 720000 * 2 := by gcongr; exact sum_geometric_two_le R
    _ = 1440000 := by norm_num

theorem poly4_le_two_pow (b : ℕ) (hb : 40 ≤ b) :
    3 * ((2 * b + 3) * ((2 * b + 3) * ((12 * b + 21) * (b + 1) + 2))) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h2 : b * 40 ≤ b * b := Nat.mul_le_mul_left b hb
    have h1 : b * b * 40 ≤ b * b * b := Nat.mul_le_mul_left (b * b) hb
    have h0 : b * b * b * 40 ≤ b * b * b * b := Nat.mul_le_mul_left (b * b * b) hb
    have hstep : 3 * ((2 * (b + 1) + 3) * ((2 * (b + 1) + 3) * ((12 * (b + 1) + 21) * (b + 1 + 1) + 2)))
        ≤ 2 * (3 * ((2 * b + 3) * ((2 * b + 3) * ((12 * b + 21) * (b + 1) + 2)))) := by
      ring_nf; ring_nf at h0 h1 h2; nlinarith [h0, h1, h2]
    calc _ ≤ 2 * (3 * ((2 * b + 3) * ((2 * b + 3) * ((12 * b + 21) * (b + 1) + 2)))) := hstep
      _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1) := by ring

#print axioms series_bound
#print axioms poly4_le_two_pow

/-- Theorem 2 per-`r` estimate in the large-`n` regime, with the error in terms of `log(n+1)`. -/
theorem Cr_second_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) (k : ℕ) (hk : k ≤ 2 * Nat.log 2 (Fintype.card G) + 1) :
    |Cr G (Fintype.card G) (k + 2)
        - ((Fintype.card G).choose (k + 2) : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) / (((Fintype.card G : ℝ) - 1) * (k.factorial : ℝ))|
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
  have h := Cr_second G k L hLlo H2
  refine le_trans h ?_
  apply div_le_div_of_nonneg_right _ hN.le
  suffices hX : ((k : ℝ) + 3) ^ 3 * (L : ℝ) ^ 2 / (k.factorial : ℝ)
      ≤ ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) * lam ^ 2 by linarith
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hL2 : (L : ℝ) ^ 2 ≤ (6 * (k : ℝ) + 16) ^ 2 * lam ^ 2 := by
    have h1 : (L : ℝ) ≤ (6 * (k : ℝ) + 16) * lam := by nlinarith
    have h0 : (0 : ℝ) ≤ L := by positivity
    calc (L : ℝ) ^ 2 ≤ ((6 * (k : ℝ) + 16) * lam) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by ring
  calc ((k : ℝ) + 3) ^ 3 * (L : ℝ) ^ 2 / (k.factorial : ℝ)
      ≤ ((k : ℝ) + 3) ^ 3 * ((6 * (k : ℝ) + 16) ^ 2 * lam ^ 2) / (k.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hf.le
        exact mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = _ := by ring

#print axioms Cr_second_large

theorem fin_arith (lam b : ℝ) (hl : 1 ≤ lam) (hb : b ≤ 2 * lam) :
    2 + 1440000 * lam ^ 2 + 1 + ((2 * b + 1) + 1440000 * lam ^ 2) + 2 ≤ 2880010 * lam ^ 2 := by
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  have : b ≤ 2 * lam ^ 2 := by nlinarith
  nlinarith

theorem second_order_large (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hlarge : 2 ^ 40 ≤ Fintype.card G) :
    |EN G (Fintype.card G)
        - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ Fintype.card G)
        - ((tcount G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1) * Real.exp (-1)|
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
  -- factorial facts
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
  -- the per-k errors
  set o : ℕ → ℝ := fun i => (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i with ho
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
  set E : ℕ → ℝ := fun k => Cr G n (k + 2) - o (k + 1) + τ / (k.factorial : ℝ) with hE
  set term : ℕ → ℝ := fun k => ((k : ℝ) + 3) ^ 3 * (6 * (k : ℝ) + 16) ^ 2 / (k.factorial : ℝ) with hterm
  have hEb : ∀ k, k ≤ 2 * b + 1 → |E k| ≤ (1 + term k * lam ^ 2) / n := by
    intro k hk
    have := Cr_second_large G hlarge k hk
    have hk' : τ / (k.factorial : ℝ) = ((tcount G : ℝ) - 1) / (((n : ℝ) - 1) * (k.factorial : ℝ)) := by
      rw [hτ, div_div]
    simp only [hE, ho, hterm, hk']
    convert this using 3
  have hterm0 : ∀ k, 0 ≤ term k := fun k => by simp only [hterm]; positivity
  have hS := series_bound (2 * b + 2)
  have hterm_le : ∀ k, k < 2 * b + 2 → term k ≤ 1440000 := by
    intro k hk
    exact le_trans (Finset.single_le_sum (fun j _ => hterm0 j) (Finset.mem_range.mpr hk)) hS
  -- Bonferroni with R
  have hB := bonferroni_paper G n hne R (by omega)
  rw [sum_Icc_one_eq_range, show R = (2 * b + 1) + 1 by omega, Finset.sum_range_succ'] at hB
  simp only [zero_add, Nat.sub_self, pow_zero, one_mul] at hB
  rw [Cr_one G n hne] at hB
  -- rewrite the Bonferroni sum
  have hCk : ∀ k, (-1 : ℝ) ^ (k + 1 + 1 - 1) * Cr G n (k + 1 + 1)
      = (-1 : ℝ) ^ (k + 1) * o (k + 1) + τ * ((-1 : ℝ) ^ k / (k.factorial : ℝ)) + (-1 : ℝ) ^ (k + 1) * E k := by
    intro k
    simp only [hE]
    rw [show k + 1 + 1 - 1 = k + 1 by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hCk k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hB
  -- occupancy
  have hocc := occ_eq_sum n hnpos
  rw [← Finset.sum_range_add_sum_Ico _ (show (2 * b + 1) + 1 ≤ n by omega), Finset.sum_range_succ'] at hocc
  have ho0 : (-1 : ℝ) ^ 0 * ((n.choose (0 + 1) : ℝ) / (n : ℝ) ^ 0) = n := by simp
  rw [ho0] at hocc
  have hocc' : ∑ i ∈ range (2 * b + 1), (-1 : ℝ) ^ (i + 1) * ((n.choose (i + 1 + 1) : ℝ) / (n : ℝ) ^ (i + 1))
      = ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * o (k + 1) := by simp [ho]
  rw [hocc'] at hocc
  -- bounds
  have hCR : Cr G n (R + 1) ≤ 2 / n + 1440000 * lam ^ 2 / n := by
    have hk : 2 * b + 1 ≤ 2 * b + 1 := le_refl _
    have hEk := hEb (2 * b + 1) hk
    have h1 : Cr G n (R + 1) = o (2 * b + 2) - τ / ((2 * b + 1).factorial : ℝ) + E (2 * b + 1) := by
      simp only [hE]; rw [show R + 1 = 2 * b + 1 + 2 by omega]; ring
    have h2 : o (2 * b + 2) ≤ 1 / n := by
      simp only [ho]
      refine le_trans (choose_div_pow_le n (2 * b + 2) hnpos) ?_
      rw [div_le_div_iff₀ hfRpos hN]
      rw [show 2 * b + 2 + 1 = R + 1 by omega]; nlinarith
    have h3 : 0 ≤ τ / ((2 * b + 1).factorial : ℝ) := by positivity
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
  have htail : |∑ i ∈ Ico ((2 * b + 1) + 1) n, (-1 : ℝ) ^ i * ((n.choose (i + 1) : ℝ) / (n : ℝ) ^ i)| ≤ 2 / n := by
    calc _ ≤ ∑ i ∈ Ico ((2 * b + 1) + 1) n, |(-1 : ℝ) ^ i * ((n.choose (i + 1) : ℝ) / (n : ℝ) ^ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Ico ((2 * b + 1) + 1) n, (n.choose (i + 1) : ℝ) / (n : ℝ) ^ i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * n / (((2 * b + 1) + 1 + 1).factorial : ℝ) := occ_tail n _ hnpos
      _ ≤ 2 / n := by
          rw [show (2 * b + 1) + 1 + 1 = R + 1 by omega, div_le_div_iff₀ hfRpos hN]
          nlinarith
  have hexp := exp_neg_one_tail (2 * b) (by omega)
  have hexp' : |τ * (∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ)) - τ * Real.exp (-1)| ≤ 1 / n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hτ0, abs_sub_comm]
    calc τ * |Real.exp (-1) - ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ)|
        ≤ 1 * (1 / ((2 * b).factorial : ℝ)) := mul_le_mul hτ1 hexp (abs_nonneg _) (by norm_num)
      _ ≤ 1 / n := by
          rw [one_mul]
          exact one_div_le_one_div_of_le hN hf2b
  -- combine
  set Bsum := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * o (k + 1) with hBsum
  set Se := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) with hSe
  set SE := ∑ k ∈ range (2 * b + 1), (-1 : ℝ) ^ (k + 1) * E k with hSE
  set Tl := ∑ i ∈ Ico ((2 * b + 1) + 1) n, (-1 : ℝ) ^ i * ((n.choose (i + 1) : ℝ) / (n : ℝ) ^ i) with hTl
  have hkey : EN G n - (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ n) - τ * Real.exp (-1)
      = (EN G n - (n + (Bsum + τ * Se + SE))) + (τ * Se - τ * Real.exp (-1)) + SE - Tl := by
    rw [hocc]; ring
  rw [hkey]
  have h1 := abs_sub ((EN G n - (n + (Bsum + τ * Se + SE))) + (τ * Se - τ * Real.exp (-1)) + SE) Tl
  have h2 := abs_add_le ((EN G n - (n + (Bsum + τ * Se + SE))) + (τ * Se - τ * Real.exp (-1))) SE
  have h3 := abs_add_le (EN G n - (n + (Bsum + τ * Se + SE))) (τ * Se - τ * Real.exp (-1))
  have hfin : (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / n
      ≤ 2880010 * lam ^ 2 / n := by
    have e : (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / (n : ℝ)
        = (2 + 1440000 * lam ^ 2 + 1 + ((2 * b + 1) + 1440000 * lam ^ 2) + 2) / n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (fin_arith lam (b : ℝ) hlam1 hb2lam) hN.le
  have hB' : |EN G n - (n + (Bsum + τ * Se + SE))| ≤ Cr G n (R + 1) := by
    rw [show (n : ℝ) + (Bsum + τ * Se + SE) = Bsum + τ * Se + SE + n by ring,
      show R + 1 = 2 * b + 1 + 1 + 1 by omega]
    exact hB
  calc _ ≤ |EN G n - (n + (Bsum + τ * Se + SE))| + |τ * Se - τ * Real.exp (-1)| + |SE| + |Tl| := by
        linarith
    _ ≤ (2 / n + 1440000 * lam ^ 2 / n) + 1 / n + ((2 * b + 1) + 1440000 * lam ^ 2) / n + 2 / n := by
        gcongr
        · exact le_trans hB' hCR
    _ ≤ _ := hfin

#print axioms second_order_large

/-- **Theorem 2 of the paper.** `E(N) = n(1-(1-1/n)^n) + (t-1)/(e(n-1)) + O(log² n / n)`,
    uniformly over finite abelian groups, with `t = |G[2]|`. -/
theorem second_order_thm :
    ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], 2 ≤ Fintype.card G →
      |EN G (Fintype.card G)
          - (Fintype.card G : ℝ) * (1 - (1 - 1 / (Fintype.card G : ℝ)) ^ Fintype.card G)
          - ((tcount G : ℝ) - 1) / (Real.exp 1 * ((Fintype.card G : ℝ) - 1))|
        ≤ C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by
  refine ⟨2 ^ 90, ?_⟩
  intro G _ _ _ hn2
  set n := Fintype.card G with hndef
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n := hn1
  have hne : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  set lam := Real.log ((n : ℝ) + 1) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  set occ := (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ n) with hocc
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  have htR : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
  have htn : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  set τ := ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) with hτ
  have hτ0 : 0 ≤ τ := by rw [hτ]; apply div_nonneg <;> linarith
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hn1R]; linarith
  have hcorr : ((tcount G : ℝ) - 1) / (Real.exp 1 * ((n : ℝ) - 1)) = τ * Real.exp (-1) := by
    rw [hτ, Real.exp_neg]; field_simp
  rw [hcorr]
  have hEN := EN_bounds G n hne
  by_cases hsmall : n < 2 ^ 40
  · -- small n
    have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hN]; exact_mod_cast hn1
    have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have hp0 : 0 ≤ (1 - 1 / (n : ℝ)) ^ n := pow_nonneg hq0 n
    have hp1 : (1 - 1 / (n : ℝ)) ^ n ≤ 1 := pow_le_one₀ hq0 hq1
    have ho0 : 0 ≤ occ := by rw [hocc]; apply mul_nonneg hN.le; linarith
    have ho1 : occ ≤ n := by rw [hocc]; nlinarith
    have he1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hτe : 0 ≤ τ * Real.exp (-1) ∧ τ * Real.exp (-1) ≤ 1 :=
      ⟨mul_nonneg hτ0 he0, by nlinarith⟩
    have hlhs : |EN G n - occ - τ * Real.exp (-1)| ≤ n + 1 := by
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
    refine le_trans (second_order_large G hsmall) ?_
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

#print axioms second_order_thm

/-! ## Section 10: remarks after Theorem 2 -/

/-- A random 2-subset sums to zero with probability `(n - t)/(n(n-1))`. -/
theorem pj_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (hn : 2 ≤ n) : pj e 2 = ((n : ℝ) - tcount G) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have h := Zc_two e
  have hR : 2 * (Zc e 2 0 : ℝ) + tcount G = n := by exact_mod_cast h
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [pj, Nat.cast_choose_two]
  field_simp
  linarith

/-- For groups of odd order, `t = 1`, so the correction of Theorem 2 vanishes. -/
theorem tcount_odd (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) : tcount G = 1 := by
  unfold tcount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hx
    have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact hx)
    have hn : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
    have h1 : addOrderOf x ∣ Nat.gcd 2 (Fintype.card G) := Nat.dvd_gcd h2 hn
    have hg : Nat.gcd 2 (Fintype.card G) = 1 := by
      rw [Nat.gcd_comm]; exact Nat.coprime_two_right.mpr hodd
    rw [hg, Nat.dvd_one] at h1
    have := addOrderOf_nsmul_eq_zero x
    rw [h1, one_nsmul] at this
    exact this
  · intro hx; rw [hx, add_zero]

/-- For cyclic groups, `t ≤ 2`. -/
theorem tcount_cyclic (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G] :
    tcount G ≤ 2 := by
  classical
  have h := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) (by norm_num)
  unfold tcount
  convert h using 2
  ext x; simp [two_nsmul]

/-- For elementary abelian 2-groups, `t = n` and the correction is exactly `1/e`. -/
theorem tcount_elementary (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : ∀ x : G, x + x = 0) : tcount G = Fintype.card G := by
  unfold tcount
  rw [Finset.filter_true_of_mem (fun x _ => h2 x), Finset.card_univ]

theorem correction_elementary (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : ∀ x : G, x + x = 0) (hn : 2 ≤ Fintype.card G) :
    ((tcount G : ℝ) - 1) / (Real.exp 1 * ((Fintype.card G : ℝ) - 1)) = 1 / Real.exp 1 := by
  rw [tcount_elementary G h2]
  have : (Fintype.card G : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hn
    linarith
  field_simp

/-- The correction of Theorem 2 lies in `[0, 1/e]`; hence groups of the same order differ by at
    most `1/e + O(log² n / n)`. -/
theorem correction_bounds (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hn : 2 ≤ Fintype.card G) :
    0 ≤ ((tcount G : ℝ) - 1) / (Real.exp 1 * ((Fintype.card G : ℝ) - 1)) ∧
      ((tcount G : ℝ) - 1) / (Real.exp 1 * ((Fintype.card G : ℝ) - 1)) ≤ 1 / Real.exp 1 := by
  obtain ⟨h1, h2⟩ := tcount_bounds G
  have h1R : (1 : ℝ) ≤ tcount G := by exact_mod_cast h1
  have h2R : (tcount G : ℝ) ≤ Fintype.card G := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hn
    linarith
  have he := Real.exp_pos 1
  constructor
  · apply div_nonneg <;> [linarith; positivity]
  · rw [div_le_div_iff₀ (by positivity) he]
    nlinarith

theorem same_order_differ :
    ∃ C : ℝ, ∀ (G H : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      [AddCommGroup H] [Fintype H] [DecidableEq H], 2 ≤ Fintype.card G →
      Fintype.card H = Fintype.card G →
      |EN G (Fintype.card G) - EN H (Fintype.card H)|
        ≤ 1 / Real.exp 1 + C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by
  obtain ⟨C, hC⟩ := second_order_thm
  refine ⟨2 * C, ?_⟩
  intro G H _ _ _ _ _ _ hn hHG
  have hG := hC G hn
  have hH := hC H (by rw [hHG]; exact hn)
  rw [hHG] at hH
  obtain ⟨g0, g1⟩ := correction_bounds G hn
  obtain ⟨h0, h1⟩ := correction_bounds H (by rw [hHG]; exact hn)
  rw [hHG] at h0 h1
  rw [hHG]
  rw [abs_le] at hG hH ⊢
  constructor
  · have : 2 * C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G
        = C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G
          + C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by ring
    rw [this]; linarith
  · have : 2 * C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G
        = C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G
          + C * Real.log (Fintype.card G + 1) ^ 2 / Fintype.card G := by ring
    rw [this]; linarith

#print axioms tcount_odd
#print axioms tcount_cyclic
#print axioms same_order_differ

/-! # Theorem 3 (the variance)

## Two-variable inclusion–exclusion -/

/-- Number of group elements never hit by a partial sum. -/
def Zfree {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) : ℕ :=
  (univ.filter (fun g => Hcount σ g = 0)).card

theorem Zfree_add_Ndist {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) : Zfree σ + Ndist σ = Fintype.card G := by
  rw [Zfree, Ndist_eq, ← Finset.card_univ]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  · rw [Finset.disjoint_filter]; intro g _ h1 h2; omega

/-- The pair moment `F_{a,b}(σ) = Σ_{g ≠ g'} C(H_g, a) C(H_{g'}, b)`. -/
def Fab {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (σ : Fin n → G)
    (a b : ℕ) : ℕ :=
  ∑ g, ∑ g', if g ≠ g' then (Hcount σ g).choose a * (Hcount σ g').choose b else 0

/-- Truncated alternating sum `T_R(H) = Σ_{a ≤ R} (-1)^a C(H,a)`. -/
noncomputable def Ttrunc (R H : ℕ) : ℝ := ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * (H.choose a : ℝ)

theorem Ttrunc_close (R H : ℕ) :
    |(if H = 0 then (1 : ℝ) else 0) - Ttrunc R H| ≤ (H.choose (R + 1) : ℝ) := by
  unfold Ttrunc
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
  by_cases hH : H = 0
  · subst hH
    rw [Finset.sum_eq_zero (fun a _ => by rw [Nat.choose_eq_zero_of_lt (show 0 < a + 1 by omega)]; simp)]
    simp
  · rw [if_neg hH]
    have hb := bonferroni_identity H R (by omega)
    have hbR : (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (H.choose r : ℝ))
        = 1 - (-1 : ℝ) ^ R * (((H - 1).choose R : ℕ) : ℝ) := by exact_mod_cast hb
    rw [sum_Icc_one_eq_range] at hbR
    have hconv : ∑ a ∈ range R, (-1 : ℝ) ^ (a + 1) * (H.choose (a + 1) : ℝ)
        = -∑ a ∈ range R, (-1 : ℝ) ^ (a + 1 - 1) * (H.choose (a + 1) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [hconv, hbR]
    have : (0 : ℝ) - (-(1 - (-1 : ℝ) ^ R * (((H - 1).choose R : ℕ) : ℝ)) + 1)
        = -((-1 : ℝ) ^ R * (((H - 1).choose R : ℕ) : ℝ)) := by ring
    rw [this, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    have hmono : (H - 1).choose R ≤ H.choose (R + 1) := by
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ]; omega
    exact_mod_cast hmono

theorem prod_close (x y X Y c d : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hX : |x - X| ≤ c) (hY : |y - Y| ≤ d) : |x * y - X * Y| ≤ c + d + c * d := by
  have hc : 0 ≤ c := le_trans (abs_nonneg _) hX
  have e : x * y - X * Y = x * (y - Y) + (x - X) * y - (x - X) * (y - Y) := by ring
  rw [e]
  calc |x * (y - Y) + (x - X) * y - (x - X) * (y - Y)|
      ≤ |x * (y - Y)| + |(x - X) * y| + |(x - X) * (y - Y)| := by
        have h1 := abs_sub (x * (y - Y) + (x - X) * y) ((x - X) * (y - Y))
        have h2 := abs_add_le (x * (y - Y)) ((x - X) * y)
        linarith
    _ ≤ 1 * d + c * 1 + c * d := by
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
    _ = c + d + c * d := by ring

/-- **Two-variable Bonferroni (pointwise).**
    `|Z(Z-1) - Σ_{a,b ≤ R} (-1)^{a+b} F_{a,b}| ≤ 2(|G|-1) A_{R+1} + F_{R+1,R+1}`. -/
theorem pointwise_pair_bonferroni {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (R : ℕ) :
    |((Zfree σ : ℝ) * ((Zfree σ : ℝ) - 1))
        - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (Fab σ a b : ℝ)|
      ≤ 2 * ((Fintype.card G : ℝ) - 1) * (Acount σ (R + 1) : ℝ) + (Fab σ (R + 1) (R + 1) : ℝ) := by
  classical
  set z : G → ℝ := fun g => if Hcount σ g = 0 then 1 else 0 with hz
  set T : G → ℝ := fun g => Ttrunc R (Hcount σ g) with hT
  set c : G → ℝ := fun g => ((Hcount σ g).choose (R + 1) : ℝ) with hc
  have hZ : (Zfree σ : ℝ) = ∑ g, z g := by
    rw [Zfree, Finset.card_filter]; push_cast; rfl
  -- Z(Z-1) as a sum over ordered pairs of distinct elements
  have hpair : (Zfree σ : ℝ) * ((Zfree σ : ℝ) - 1) = ∑ g, ∑ g', if g ≠ g' then z g * z g' else 0 := by
    have h1 : ∀ g, ∑ g', (if g ≠ g' then z g * z g' else 0) = z g * (∑ g', z g') - z g * z g := by
      intro g
      rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
      simp only [ne_eq, not_true_eq_false, if_false, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g), add_sub_cancel_right]
      refine Finset.sum_congr rfl (fun g' hg' => ?_)
      rw [if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZ]
    have hzz : ∀ g, z g * z g = z g := by intro g; simp only [hz]; split_ifs <;> norm_num
    simp_rw [hzz]; rw [← hZ]; ring
  -- the truncated double sum
  have hinner : ∀ g g', (if g ≠ g' then T g * T g' else 0)
      = ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) *
          (if g ≠ g' then ((Hcount σ g).choose a : ℝ) * ((Hcount σ g').choose b : ℝ) else 0) := by
    intro g g'
    split_ifs
    · simp only [hT, Ttrunc]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    · simp
  have hdouble : ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (Fab σ a b : ℝ)
      = ∑ g, ∑ g', if g ≠ g' then T g * T g' else 0 := by
    set f : ℕ → ℕ → G → G → ℝ := fun a b g g' => (-1 : ℝ) ^ (a + b) *
      (if g ≠ g' then ((Hcount σ g).choose a : ℝ) * ((Hcount σ g').choose b : ℝ) else 0) with hf
    calc ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (Fab σ a b : ℝ)
        = ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ g, ∑ g', f a b g g' := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          simp only [Fab, hf]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ a ∈ range (R + 1), ∑ g, ∑ b ∈ range (R + 1), ∑ g', f a b g g' :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ g, ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ g', f a b g g' := Finset.sum_comm
      _ = ∑ g, ∑ a ∈ range (R + 1), ∑ g', ∑ b ∈ range (R + 1), f a b g g' :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
      _ = ∑ g, ∑ g', ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), f a b g g' :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => (hinner g g').symm))
  have hFR : (Fab σ (R + 1) (R + 1) : ℝ) = ∑ g, ∑ g', if g ≠ g' then c g * c g' else 0 := by
    simp only [Fab, hc]; push_cast
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => ?_))
    split_ifs <;> simp
  have hA : (Acount σ (R + 1) : ℝ) = ∑ g, c g := by
    rw [← sum_choose_H σ (R + 1) (by omega)]; push_cast; rfl
  rw [hpair, hdouble, ← Finset.sum_sub_distrib]
  have hterm : ∀ g g', |(if g ≠ g' then z g * z g' else 0) - (if g ≠ g' then T g * T g' else 0)|
      ≤ if g ≠ g' then c g + c g' + c g * c g' else 0 := by
    intro g g'
    split_ifs
    · have hz1 : ∀ g, |z g| ≤ 1 := fun g => by simp only [hz]; split_ifs <;> norm_num
      exact prod_close _ _ _ _ _ _ (hz1 g) (hz1 g') (Ttrunc_close R _) (Ttrunc_close R _)
    · simp
  calc |∑ g, ((∑ g', if g ≠ g' then z g * z g' else 0) - ∑ g', if g ≠ g' then T g * T g' else 0)|
      ≤ ∑ g, |(∑ g', if g ≠ g' then z g * z g' else 0) - ∑ g', if g ≠ g' then T g * T g' else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, ∑ g', (if g ≠ g' then c g + c g' + c g * c g' else 0) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun g' _ => hterm g g'))
    _ = ∑ g, ∑ g', (if g ≠ g' then c g else 0) + ∑ g, ∑ g', (if g ≠ g' then c g' else 0)
        + ∑ g, ∑ g', (if g ≠ g' then c g * c g' else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g' _ => ?_)
        split_ifs <;> ring
    _ ≤ 2 * ((Fintype.card G : ℝ) - 1) * (Acount σ (R + 1) : ℝ) + (Fab σ (R + 1) (R + 1) : ℝ) := by
        have hc0 : ∀ g, 0 ≤ c g := fun g => by simp only [hc]; positivity
        have e1 : ∑ g, ∑ g', (if g ≠ g' then c g else 0) = ((Fintype.card G : ℝ) - 1) * ∑ g, c g := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
          simp only [ne_eq, not_true_eq_false, if_false, add_zero]
          rw [Finset.sum_congr rfl (fun g' hg' => if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        have e2 : ∑ g, ∑ g', (if g ≠ g' then c g' else 0) = ((Fintype.card G : ℝ) - 1) * ∑ g, c g := by
          rw [Finset.sum_comm, ← e1]
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => ?_))
          simp only [ne_comm]
        rw [e1, e2, ← hA, ← hFR]
        exact le_of_eq (by ring)

#print axioms pointwise_pair_bonferroni

end LevConjecture
