import LevConjecture.CLT.Prefix.TwoTimeX

/-!
# Prefix CLT, part 2: the key covariance estimate for the first `m` steps

`ThetaP i = E[Z_m inc_i] + q^{m-i-1} E[π_{i+1}(1 - π_{i+1})]`, `Z_m = ZcX · (Tm n m)`. The swap identity, the
straddle expansion, the truncation and all per-configuration bounds carry over from the full time range;
the O-class sum is now `n · oSumX = -q^{m-i-1}(p₁ - p₂)` (`nOsumX_eq`), which cancels the new weight.
Hence `keyErrP = o(n)` uniformly in `m ≤ n` (`key_hypP`).
-/

open Finset Filter Topology

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- **Swap identity** for any functional `F` of the ordering. -/
theorem sum_F_inc_swap (i : ℕ) (hi : i < n) (F : (Fin n ≃ G) → ℝ) :
    ∑ σ : Fin n ≃ G, F σ * inc (σ : Fin n → G) i
      = (∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
          xi (σ : Fin n → G) (i + 1) * (F σ - F ((Equiv.swap ⟨i, hi⟩ j).trans σ)))
        / ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) := by
  have hr : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 ≠ 0 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    push_cast at this ⊢; linarith
  have hcard : ((univ.filter (fun j : Fin n => i ≤ j.val)).card : ℝ) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by
    rw [show univ.filter (fun j : Fin n => i ≤ j.val) = Finset.Ici ⟨i, hi⟩ by
      ext j; simp [Fin.le_def], Fin.card_Ici, Nat.cast_sub hi.le]
    push_cast; ring
  have hpi := sum_piK_mul (G := G) i hi F
  have hmove : ∀ j : Fin n, ∑ σ : Fin n ≃ G,
      xi (((Equiv.swap ⟨i, hi⟩ j).trans σ : Fin n ≃ G) : Fin n → G) (i + 1) * F σ
      = ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * F ((Equiv.swap ⟨i, hi⟩ j).trans σ) := by
    intro j
    rw [← sum_swap ⟨i, hi⟩ j (fun σ => xi (σ : Fin n → G) (i + 1) * F ((Equiv.swap ⟨i, hi⟩ j).trans σ))]
    refine sum_congr rfl (fun σ _ => ?_)
    have hinv : (Equiv.swap (⟨i, hi⟩ : Fin n) j).trans ((Equiv.swap ⟨i, hi⟩ j).trans σ) = σ := by
      refine Equiv.ext (fun q => ?_)
      simp only [Equiv.trans_apply, Equiv.swap_apply_self]
    rw [hinv]
  have h1 : ∑ σ : Fin n ≃ G, F σ * inc (σ : Fin n → G) i
      = ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * F σ
        - ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * F σ := by
    unfold inc; rw [← sum_sub_distrib]; exact sum_congr rfl (fun σ _ => by ring)
  have h2 : ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * F σ
      = (∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1)
          * F ((Equiv.swap ⟨i, hi⟩ j).trans σ))
        / ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) := by
    rw [hpi]; simp_rw [hmove]
  have h3 : ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
      xi (σ : Fin n → G) (i + 1) * (F σ - F ((Equiv.swap ⟨i, hi⟩ j).trans σ))
      = ((n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1)
          * ∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * F σ
        - ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.val), ∑ σ : Fin n ≃ G,
          xi (σ : Fin n → G) (i + 1) * F ((Equiv.swap ⟨i, hi⟩ j).trans σ) := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [sum_const, nsmul_eq_mul, hcard]
  rw [h1, h2, h3]
  field_simp

/-! ### Crude bounds -/

theorem cardX_swap_le_aux (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (X : Finset (Fin n)) :
    ((X.image (psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))).card : ℝ)
      ≤ (X.image (psum (σ : Fin n → G))).card + (j.val - κ.val : ℕ) := by
  have hsub : X.image (psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))
      ⊆ X.image (psum (σ : Fin n → G))
        ∪ (win κ j).image (psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G)) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    by_cases htw : κ ≤ t ∧ t < j
    · exact mem_union_right _ (mem_image.mpr ⟨t, by simp [win, htw], rfl⟩)
    · refine mem_union_left _ (mem_image.mpr ⟨t, ht, ?_⟩)
      rw [psum_swap σ κ j t hκj, if_neg htw, add_zero]
  have hw : (win κ j).card ≤ j.val - κ.val :=
    card_of_window _ κ.val (j.val - κ.val) (fun t ht => by
      simp only [win, mem_filter, mem_univ, true_and, Fin.le_def, Fin.lt_def] at ht; omega)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl (card_image_le.trans hw)))
  exact_mod_cast this

theorem ZcX_swap_le (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (X : Finset (Fin n)) :
    |ZcX (σ : Fin n → G) X - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X|
      ≤ (j.val - κ.val : ℕ) := by
  have h1 := cardX_swap_le_aux σ κ j hκj X
  have h2 := cardX_swap_le_aux ((Equiv.swap κ j).trans σ) κ j hκj X
  have hinv : (Equiv.swap κ j).trans ((Equiv.swap κ j).trans σ) = σ := by ext x; simp
  rw [hinv] at h2
  rw [ZcX_eq_card, ZcX_eq_card]
  rw [abs_le]; constructor <;> linarith

theorem Gamma_nearX (e : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (X : Finset (Fin n)) :
    |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)) / Fintype.card (Fin n ≃ G)|
      ≤ (j.val - κ.val : ℕ) := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)|
      ≤ ∑ σ : Fin n ≃ G, |xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin n ≃ G, ((j.val - κ.val : ℕ) : ℝ) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        have hx : |xi (σ : Fin n → G) (κ.val + 1)| ≤ 1 := by
          rcases xi_mem (σ : Fin n → G) (κ.val + 1) with h | h <;> rw [h] <;> simp
        calc _ ≤ 1 * ((j.val - κ.val : ℕ) : ℝ) :=
              mul_le_mul hx (ZcX_swap_le σ κ j hκj X) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

theorem Gamma_selfX (κ : Fin n) (σ : Fin n ≃ G) (X : Finset (Fin n)) :
    ZcX (σ : Fin n → G) X - ZcX (((Equiv.swap κ κ).trans σ : Fin n ≃ G) : Fin n → G) X = 0 := by
  rw [Equiv.swap_self]; simp

theorem abs_ZcX_le (e : Fin n ≃ G) (σ : Fin n → G) (X : Finset (Fin n)) : |ZcX σ X| ≤ n := by
  have hnG : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  rw [ZcX_eq_card, hnG]
  have h1 : ((X.image (psum σ)).card : ℝ) ≤ n := by
    have := card_le_univ (X.image (psum σ)); rw [hnG] at this; exact_mod_cast this
  have h0 : (0 : ℝ) ≤ ((X.image (psum σ)).card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-- Small `i`: crude bound on `E[ZcX · inc_i]`. -/
theorem mean_ZX_inc_small (e : Fin n ≃ G) (X : Finset (Fin n)) (i : ℕ) (hi : i < n) :
    |(∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) X * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)|
      ≤ 2 * n * ((i : ℝ) / ((n : ℝ) - i)) := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  set q := (i : ℝ) / ((n : ℝ) - i) with hq
  have hinc : ∀ σ : Fin n ≃ G, |inc (σ : Fin n → G) i|
      ≤ (1 - xi (σ : Fin n → G) (i + 1)) + (1 - piK (σ : Fin n → G) (i + 1)) := by
    intro σ
    unfold inc
    have h0 := piK_nonneg (σ : Fin n → G) i hi
    have h1 := piK_le_one (σ : Fin n → G) i hi
    rcases xi_mem (σ : Fin n → G) (i + 1) with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;> linarith
  have hsum0 := sum_inc_zero (G := G) i hi
  have hxi_eq : ∑ σ : Fin n ≃ G, (1 - xi (σ : Fin n → G) (i + 1))
      = ∑ σ : Fin n ≃ G, (1 - piK (σ : Fin n → G) (i + 1)) := by
    unfold inc at hsum0
    have : ∑ σ : Fin n ≃ G, (1 - xi (σ : Fin n → G) (i + 1)) - ∑ σ : Fin n ≃ G, (1 - piK (σ : Fin n → G) (i + 1))
        = -∑ σ : Fin n ≃ G, (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1)) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]; refine sum_congr rfl (fun σ _ => by ring)
    rw [hsum0, neg_zero, sub_eq_zero] at this; exact this
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) X * inc (σ : Fin n → G) i|
      ≤ ∑ σ : Fin n ≃ G, |ZcX (σ : Fin n → G) X * inc (σ : Fin n → G) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Fin n ≃ G, (n : ℝ) * ((1 - xi (σ : Fin n → G) (i + 1)) + (1 - piK (σ : Fin n → G) (i + 1))) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_ZcX_le e _ X) (hinc σ) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * n * ∑ σ : Fin n ≃ G, (1 - piK (σ : Fin n → G) (i + 1)) := by
        rw [← mul_sum, sum_add_distrib, hxi_eq]; ring
    _ ≤ 2 * n * ∑ _σ : Fin n ≃ G, q := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum (fun σ _ => one_sub_piK_le σ i hi)) (by positivity)
    _ = 2 * n * q * Fintype.card (Fin n ≃ G) := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

theorem image_Tm_eq_V (σ : Fin n → G) (m : ℕ) (hm : m ≤ n) :
    (Prefix.Tm n m).image (psum σ) = V σ m := by
  ext x
  simp only [mem_image, Prefix.mem_Tm, V, mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t.val, ht, S_succ_eq_psum σ t⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, by omega⟩, ha, (S_succ_eq_psum σ ⟨a, by omega⟩).symm⟩

/-- `|E[N_m inc_i]| ≤ m - i`. -/
theorem abs_mean_NP_inc_le (e : Fin n ≃ G) (i : ℕ) (hi : i < n) (m : ℕ) (him : i ≤ m) :
    |(∑ σ : Fin n ≃ G, ((V (σ : Fin n → G) m).card : ℝ) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)|
      ≤ (m : ℝ) - i := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have horth := martingale_orth (G := G) i hi (fun σ => ((V (σ : Fin n → G) i).card : ℝ))
    (fun σ τ h => by
      congr 2
      unfold V
      refine image_congr (fun a ha => ?_)
      have ha' := mem_range.mp ha
      unfold S
      exact sum_congr rfl (fun q hq => h q (by have := (mem_filter.mp hq).2; omega)))
  have hsplit : ∑ σ : Fin n ≃ G, ((V (σ : Fin n → G) m).card : ℝ) * inc (σ : Fin n → G) i
      = ∑ σ : Fin n ≃ G, (((V (σ : Fin n → G) m).card : ℝ) - (V (σ : Fin n → G) i).card)
          * inc (σ : Fin n → G) i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib]
    unfold inc
    rw [horth, sub_zero]
  rw [hsplit, abs_div, abs_of_pos hord, div_le_iff₀ hord]
  calc |∑ σ : Fin n ≃ G, (((V (σ : Fin n → G) m).card : ℝ) - (V (σ : Fin n → G) i).card) * inc (σ : Fin n → G) i|
      ≤ ∑ σ : Fin n ≃ G, |(((V (σ : Fin n → G) m).card : ℝ) - (V (σ : Fin n → G) i).card) * inc (σ : Fin n → G) i| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin n ≃ G, ((m : ℝ) - i) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        have h1 := card_V_le_add (σ : Fin n → G) i (m - i)
        have h2 := card_V_mono (σ : Fin n → G) i (m - i)
        rw [show i + (m - i) = m by omega] at h1 h2
        have h1' : (((V (σ : Fin n → G) m).card : ℕ) : ℝ) ≤ ((V (σ : Fin n → G) i).card : ℝ) + (m - i : ℕ) := by
          exact_mod_cast h1
        have h2' : ((V (σ : Fin n → G) i).card : ℝ) ≤ ((V (σ : Fin n → G) m).card : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_sub him] at h1'
        have habs : |((V (σ : Fin n → G) m).card : ℝ) - (V (σ : Fin n → G) i).card| ≤ (m : ℝ) - i := by
          rw [abs_le]; constructor <;> linarith
        calc |((V (σ : Fin n → G) m).card : ℝ) - (V (σ : Fin n → G) i).card| * |inc (σ : Fin n → G) i|
            ≤ ((m : ℝ) - i) * 1 := mul_le_mul habs (abs_inc_le _ i hi) (abs_nonneg _)
                (by have : (i : ℝ) ≤ m := by exact_mod_cast him
                    linarith)
          _ = (m : ℝ) - i := mul_one _
    _ = ((m : ℝ) - i) * Fintype.card (Fin n ≃ G) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ### The prefix weights and the O-class main term -/

/-- The prefix weight `q^{m-i-1}`. -/
noncomputable def wP (n m i : ℕ) : ℝ := (1 - 1 / (n : ℝ)) ^ (m - (i + 1))

theorem wP_nonneg_le (n m i : ℕ) : 0 ≤ wP n m i ∧ wP n m i ≤ 1 := by
  unfold wP
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hpos)]; exact_mod_cast hpos
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

theorem before_sub_Tm (m : ℕ) (κ : Fin n) (hκ : κ.val < m) : before κ ⊆ Prefix.Tm n m := by
  intro t ht
  simp only [before, mem_filter, mem_univ, true_and] at ht
  rw [Prefix.mem_Tm]
  have := Fin.lt_def.mp ht
  omega

theorem nOsumX_eq (i m : ℕ) (hi : i < n) (him : i < m) (hm : m ≤ n) (hn0 : 0 < n) :
    (n : ℝ) * oSumX (⟨i, hi⟩ : Fin n) (Prefix.Tm n m) (1 / n)
      = -(wP n m i * ((1 - 1 / (n : ℝ)) ^ i - (1 - 2 / (n : ℝ)) ^ i)) := by
  have hnR0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR : (n : ℝ) ≠ 0 := hnR0.ne'
  rw [oSumX_eq _ _ ((Prefix.mem_Tm _).mpr him) (before_sub_Tm m _ him),
    card_Tm_after m hm ⟨i, hi⟩ him]
  unfold wP
  simp only [Fin.val_mk]
  rw [show m - i - 1 = m - (i + 1) by omega, show (2 : ℝ) * (1 / n) = 2 / n by ring]
  field_simp

theorem abs_nOsumX_le (i m : ℕ) (hi : i < n) (him : i < m) (hm : m ≤ n) (hn2 : 2 ≤ n) :
    |(n : ℝ) * oSumX (⟨i, hi⟩ : Fin n) (Prefix.Tm n m) (1 / n)| ≤ 1 := by
  rw [nOsumX_eq i m hi him hm (by omega), abs_neg]
  have hw := wP_nonneg_le n m i
  obtain ⟨b0, b1, b2⟩ := p12_bounds (n := n) i hn2
  rw [abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (by linarith)]
  calc wP n m i * ((1 - 1 / (n : ℝ)) ^ i - (1 - 2 / (n : ℝ)) ^ i) ≤ 1 * 1 :=
        mul_le_mul hw.2 (by linarith) (by linarith) zero_le_one
    _ = 1 := by ring

/-- `Θ_i^{(m)}`, the summand of the prefix key error. -/
noncomputable def ThetaP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m i : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) (Prefix.Tm n m) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
    + wP n m i * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)

/-- **Middle range.** -/
theorem ThetaP_mid (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp R' : ℕ) (hM : 2 ≤ M) (m i : ℕ) (hi : i < n)
    (him : i < m) (hm : m ≤ n)
    (hiM : M + 1 ≤ i) (hir : i + M + 2 ≤ n)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2) (hR6 : 6 ≤ R)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp)
    (hfree' : Mpar R' n + 2 + (i - 1) + 1 ≤ n) (hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n) :
    |ThetaP G n m i| ≤ GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2
      + ((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) / ((n : ℝ) - i) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hin : (i : ℝ) + M + 2 ≤ n := by exact_mod_cast hir
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set X := Prefix.Tm n m with hXdef
  set r : ℝ := (n : ℝ) - i with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set κ : Fin n := ⟨i, hi⟩ with hκ
  set gam : Fin n → ℝ := fun j => (∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * (ZcX (σ : Fin n → G) X
      - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)) / Fintype.card (Fin n ≃ G) with hgam
  set J := univ.filter (fun j : Fin n => i ≤ j.val) with hJ
  have hJc : (J.card : ℝ) = r := by rw [hJ, card_tail i hi.le, Nat.cast_sub hi.le]
  have hE : (∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) X * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
      = (∑ j ∈ J, gam j) / r := by
    rw [sum_F_inc_swap i hi (fun σ => ZcX (σ : Fin n → G) X)]
    have : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 = r := by rw [hr]; push_cast; ring
    rw [this, hgam]
    simp only
    rw [← sum_div]
    field_simp
    rfl
  set OPv := OPX G κ X R with hOPv
  have hOPa := OP_approxX (G := G) e hn0 κ X M R Lp (by simp [hκ]; omega) hR6 (by nlinarith)
    (by have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        nlinarith)
  have hns := abs_nOsumX_le (n := n) i m hi him hm (by omega)
  have hOP1 : |OPv| ≤ 1 + oErr n R M := by
    have := abs_sub_abs_le_abs_sub OPv ((n : ℝ) * oSumX κ X (1 / n))
    linarith
  set f : Fin n → ℝ := fun j => if j.val ≤ i + M then (M : ℝ) + |OPv| else GErr n R M + GEnd n M j with hf
  have hfj : ∀ j ∈ J, |gam j - OPv| ≤ f j := by
    intro j hj
    have hij : i ≤ j.val := (mem_filter.mp hj).2
    simp only [hf]
    split_ifs with hjM
    · have hg : |gam j| ≤ M := by
        by_cases hjeq : j = κ
        · rw [hgam]; simp only
          rw [hjeq]
          simp only [Gamma_selfX, mul_zero, sum_const_zero, zero_div, abs_zero]
          positivity
        · have hlt : κ < j := by
            rw [Fin.lt_def]; simp only [hκ]
            have : j.val ≠ i := fun h => hjeq (Fin.ext (by simp [hκ, h]))
            omega
          have := Gamma_nearX (G := G) e κ j hlt X
          rw [hgam]; simp only
          refine this.trans ?_
          have : (j.val - κ.val : ℕ) ≤ M := by simp [hκ]; omega
          exact_mod_cast this
      have := tri_sub (gam j) OPv
      linarith
    · have := Gamma_approxX (G := G) e hn0 M R Lp hM κ j X (by simp [hκ]; omega) (by simp [hκ]; omega)
        hsm h7 hn hLp
      rw [hgam]; simp only
      exact this
  have hsumf : ∑ j ∈ J, f j ≤ (M + 1) * (M + |OPv|) + r * GErr n R M + 2 ^ 10 * Real.exp 8 * M * M := by
    have hGE0 : 0 ≤ GErr n R M := by
      unfold GErr; positivity
    have hsplit : ∀ j ∈ J, f j ≤ (if j.val ≤ i + M then (M : ℝ) + |OPv| else 0) + GErr n R M
        + (if n < j.val + M + 1 then 2 ^ 10 * Real.exp 8 * M else 0) := by
      intro j _
      have hpos : (0 : ℝ) ≤ 2 ^ 10 * Real.exp 8 * M := by positivity
      simp only [hf, GEnd]
      split_ifs <;> linarith [abs_nonneg OPv]
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hJc]
    have c1 : ∑ j ∈ J, (if j.val ≤ i + M then (M : ℝ) + |OPv| else 0) ≤ (M + 1) * (M + |OPv|) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : (J.filter (fun j : Fin n => j.val ≤ i + M)).card ≤ M + 1 :=
        card_of_window _ i (M + 1) (fun t ht => by
          rw [mem_filter, hJ, mem_filter] at ht; omega)
      exact_mod_cast this
    have c2 : ∑ j ∈ J, (if n < j.val + M + 1 then 2 ^ 10 * Real.exp 8 * (M : ℝ) else 0)
        ≤ 2 ^ 10 * Real.exp 8 * M * M := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (J.filter (fun j : Fin n => n < j.val + M + 1)).card ≤ M :=
        card_of_window _ (n - M) M (fun t ht => by
          rw [mem_filter] at ht; have := t.isLt; omega)
      have : ((J.filter (fun j : Fin n => n < j.val + M + 1)).card : ℝ) ≤ M := by exact_mod_cast this
      have h0 : (0 : ℝ) ≤ 2 ^ 10 * Real.exp 8 * M := by positivity
      nlinarith
    linarith
  have hZ : |(∑ j ∈ J, gam j) / r - OPv| ≤ ((M + 1) * (M + |OPv|) + 2 ^ 10 * Real.exp 8 * M * M) / r
      + GErr n R M := by
    have : (∑ j ∈ J, gam j) / r - OPv = (∑ j ∈ J, (gam j - OPv)) / r := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hJc]; field_simp
    rw [this, abs_div, abs_of_pos hr0]
    have h1 := (abs_sum_le_sum_abs (fun j => gam j - OPv) J).trans (sum_le_sum hfj)
    have h2 := h1.trans hsumf
    rw [div_le_iff₀ hr0]
    have : (((M + 1) * (M + |OPv|) + 2 ^ 10 * Real.exp 8 * M * M) / r + GErr n R M) * r
        = (M + 1) * (M + |OPv|) + 2 ^ 10 * Real.exp 8 * M * M + r * GErr n R M := by
      field_simp
    rw [this]; linarith
  set β : Fin n := ⟨i - 1, by omega⟩ with hβ
  have hb2 : β.val + 2 = i + 1 := by simp [hβ]; omega
  have hb1 : β.val + 1 = i := by simp [hβ]; omega
  have hm1 := mean_piK (G := G) e β R' (by rw [hb1] at *; omega) hsmall'
  have hm2 := mean_piK_sq (G := G) e β R' (by omega) hsmall'
  rw [hb2, hb1] at hm1 hm2
  have hrr : (n : ℝ) - β.val - 1 = r := by
    rw [hr]; have : (β.val : ℝ) + 1 = i := by exact_mod_cast hb1
    linarith
  rw [hrr] at hm2
  obtain ⟨b0, b1, b2⟩ := p12_bounds (n := n) i (by omega)
  set p1 := (1 - 1 / (n : ℝ)) ^ i
  set p2 := (1 - 2 / (n : ℝ)) ^ i
  have hvar : |(∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
      / Fintype.card (Fin n ≃ G) - (p1 - p2)| ≤ 2 * errG R' n 1 + errG R' n 2 + 1 / r := by
    have hsplit : (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)
        = (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)) / Fintype.card (Fin n ≃ G)
          - (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) ^ 2) / Fintype.card (Fin n ≃ G) := by
      rw [← sub_div, ← sum_sub_distrib]; congr 1; refine sum_congr rfl (fun σ _ => by ring)
    rw [hsplit]
    have hr1 : 1 ≤ r := by rw [hr]; linarith
    have hpr : |p1 / r - p2 / r| ≤ 1 / r := by
      rw [← sub_div, abs_div, abs_of_pos hr0, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hr0.le
    have key : (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)) / Fintype.card (Fin n ≃ G)
        - (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) ^ 2) / Fintype.card (Fin n ≃ G) - (p1 - p2)
        = ((∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)) / Fintype.card (Fin n ≃ G) - p1)
          - ((∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) ^ 2) / Fintype.card (Fin n ≃ G)
              - (p1 / r + (1 - 1 / r) * p2))
          - (p1 / r - p2 / r) := by ring
    rw [key]
    set X1 := (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1)) / Fintype.card (Fin n ≃ G) - p1
    set X2 := (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) ^ 2) / Fintype.card (Fin n ≃ G)
              - (p1 / r + (1 - 1 / r) * p2)
    set X3 := p1 / r - p2 / r
    have t1 := tri_sub (X1 - X2) X3
    have t2 := tri_sub X1 X2
    linarith
  have hw := wP_nonneg_le n m i
  have hO := nOsumX_eq (n := n) i m hi him hm hn0
  unfold ThetaP
  rw [← hXdef, hE, mul_div_assoc]
  set V := (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
      / Fintype.card (Fin n ≃ G) with hV
  have hdecomp : (∑ j ∈ J, gam j) / r + wP n m i * V
      = ((∑ j ∈ J, gam j) / r - OPv) + (OPv - (n : ℝ) * oSumX κ X (1 / n))
        + wP n m i * (V - (p1 - p2)) := by rw [hO]; ring
  rw [hdecomp]
  have hwv : |wP n m i * (V - (p1 - p2))| ≤ 2 * errG R' n 1 + errG R' n 2 + 1 / r := by
    rw [abs_mul, abs_of_nonneg hw.1]
    calc wP n m i * |V - (p1 - p2)| ≤ 1 * |V - (p1 - p2)| :=
          mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hvar
  have hfin : ((M + 1) * (M + |OPv|) + 2 ^ 10 * Real.exp 8 * M * M) / r + 1 / r
      ≤ ((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) / r := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hr0.le
    have : (M + 1 : ℝ) * (M + |OPv|) ≤ (M + 1) * (M + 1 + oErr n R M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have := tri_add ((∑ j ∈ J, gam j) / r - OPv + (OPv - (n : ℝ) * oSumX κ X (1 / n))) (wP n m i * (V - (p1 - p2)))
  have := tri_add ((∑ j ∈ J, gam j) / r - OPv) (OPv - (n : ℝ) * oSumX κ X (1 / n))
  have := abs_sub_comm OPv ((n : ℝ) * oSumX κ X (1 / n))
  linarith

theorem var_term_leP (e : Fin n ≃ G) (m i : ℕ) (hi : i < n) :
    |wP n m i * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)| ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hw := wP_nonneg_le n m i
  have h01 : ∀ σ : Fin n ≃ G, 0 ≤ piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1))
      ∧ piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) ≤ 1 := by
    intro σ
    have a := piK_nonneg (σ : Fin n → G) i hi
    have b := piK_le_one (σ : Fin n → G) i hi
    constructor <;> nlinarith
  have hS0 : 0 ≤ ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) :=
    sum_nonneg (fun σ _ => (h01 σ).1)
  have hS1 : ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1))
      ≤ Fintype.card (Fin n ≃ G) := by
    calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := sum_le_sum (fun σ _ => (h01 σ).2)
      _ = _ := by simp
  rw [abs_div, abs_of_pos hc, div_le_one hc, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hS0]
  calc wP n m i * _ ≤ 1 * (Fintype.card (Fin n ≃ G) : ℝ) := mul_le_mul hw.2 hS1 hS0 zero_le_one
    _ = _ := one_mul _

theorem ZcX_Tm_eq (e : Fin n ≃ G) (σ : Fin n → G) (m : ℕ) (hm : m ≤ n) :
    ZcX σ (Prefix.Tm n m) = (n : ℝ) - (V σ m).card := by
  have hnG : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  rw [ZcX_eq_card, hnG, image_Tm_eq_V σ m hm]

theorem ThetaP_tail (e : Fin n ≃ G) (m i : ℕ) (hi : i < n) (him : i ≤ m) (hm : m ≤ n) :
    |ThetaP G n m i| ≤ ((n : ℝ) - i) + 1 := by
  have hN : ∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) (Prefix.Tm n m) * inc (σ : Fin n → G) i
      = -∑ σ : Fin n ≃ G, ((V (σ : Fin n → G) m).card : ℝ) * inc (σ : Fin n → G) i := by
    have h0 := sum_inc_zero (G := G) i hi
    simp_rw [ZcX_Tm_eq e _ m hm, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, h0]; ring
  have h1 := abs_mean_NP_inc_le (G := G) e i hi m him
  have h2 := var_term_leP e m i hi
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hmn : (m : ℝ) - i ≤ (n : ℝ) - i := by linarith
  unfold ThetaP
  rw [hN, neg_div]
  have := tri_add (-((∑ σ : Fin n ≃ G, ((V (σ : Fin n → G) m).card : ℝ) * inc (σ : Fin n → G) i)
      / Fintype.card (Fin n ≃ G)))
    (wP n m i * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G))
  rw [abs_neg] at this
  linarith

theorem ThetaP_small (e : Fin n ≃ G) (m i : ℕ) (hi : i < n) :
    |ThetaP G n m i| ≤ 2 * n * ((i : ℝ) / ((n : ℝ) - i)) + 1 := by
  have h1 := mean_ZX_inc_small e (Prefix.Tm n m) i hi
  have h2 := var_term_leP e m i hi
  unfold ThetaP
  have := tri_add ((∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) (Prefix.Tm n m) * inc (σ : Fin n → G) i)
      / Fintype.card (Fin n ≃ G))
    (wP n m i * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G))
  linarith

/-! ### The prefix key error -/

/-- The key covariance error for the first `m` steps, `E[N_m M_m] - E[M_m²]`, per time. -/
noncomputable def keyErrP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) : ℝ :=
  ∑ i ∈ range m, wP n m i *
    ((∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
      - wP n m i * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
          / Fintype.card (Fin n ≃ G))

theorem keyErrP_eq_Theta (e : Fin n ≃ G) (m : ℕ) (hm : m ≤ n) :
    keyErrP G n m = -∑ i ∈ range m, wP n m i * ThetaP G n m i := by
  unfold keyErrP ThetaP
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  have hin : i < n := lt_of_lt_of_le (mem_range.mp hi) hm
  have hN : ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * inc (σ : Fin n → G) i
      = -∑ σ : Fin n ≃ G, ZcX (σ : Fin n → G) (Prefix.Tm n m) * inc (σ : Fin n → G) i := by
    have h0 := sum_inc_zero (G := G) i hin
    simp_rw [ZcX_eq_card, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, h0]
    unfold Prefix.NdistP
    ring
  rw [hN]; ring

theorem abs_keyErrP_le (e : Fin n ≃ G) (m : ℕ) (hm : m ≤ n) :
    |keyErrP G n m| ≤ ∑ i ∈ range m, |ThetaP G n m i| := by
  rw [keyErrP_eq_Theta e m hm, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  have hw := wP_nonneg_le n m i
  rw [abs_of_nonneg hw.1]
  calc wP n m i * |ThetaP G n m i| ≤ 1 * |ThetaP G n m i| := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
    _ = _ := one_mul _

/-- **Parametric bound on the prefix key error**, uniform in `m ≤ n`. -/
theorem keyErr_paramP (e : Fin n ≃ G) (hn0 : 0 < n) (m : ℕ) (hm : m ≤ n) (M R Lp R' T : ℕ) (hM : 2 ≤ M)
    (hT1 : M + 2 ≤ T) (hT2 : Mpar R' n + 2 ≤ T) (h2M : 2 * M ≤ n)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2) (hR6 : 6 ≤ R)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp)
    (hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n) :
    |keyErrP G n m| ≤ (M + 1) * (4 * M + 1) + T * (T + 1)
      + n * (GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2)
      + n * (((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) / T) := by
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
  have hb : ∀ i ∈ range m, |ThetaP G n m i| ≤ s1 i + s2 i + (X + Y / T) := by
    intro i hi
    have him := mem_range.mp hi
    have hi' : i < n := lt_of_lt_of_le him hm
    have hs1 : 0 ≤ s1 i := by simp only [s1]; split_ifs <;> positivity
    have hs2 : 0 ≤ s2 i := by simp only [s2]; split_ifs <;> positivity
    have hYT : 0 ≤ Y / T := by positivity
    by_cases hsm' : i ≤ M
    · have h := ThetaP_small e m i hi'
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
      · have h := ThetaP_tail e m i hi' him.le hm
        have : s2 i = (T : ℝ) + 1 := by simp only [s2]; rw [if_pos htl]
        have : (n : ℝ) - i ≤ T := by
          have : n ≤ i + T := htl.le
          have : (n : ℝ) ≤ i + T := by exact_mod_cast this
          linarith
        linarith
      · have h := ThetaP_mid (G := G) e hn0 M R Lp R' hM m i hi' him hm (by omega) (by omega) hsm h7 hR6
          hn hLp (by omega) hsmall'
        have hT : (T : ℝ) ≤ (n : ℝ) - i := by
          have : i + T ≤ n := by omega
          have : ((i + T : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at this; linarith
        have : Y / ((n : ℝ) - i) ≤ Y / T := div_le_div_of_nonneg_left hY0 hTpos hT
        rw [← hX, ← hY] at h
        linarith
  refine (abs_keyErrP_le e m hm).trans ((sum_le_sum hb).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have c1 : ∑ i ∈ range m, s1 i ≤ (M + 1) * (4 * M + 1) := by
    simp only [s1]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((range m).filter (fun i => i ≤ M)).card ≤ M + 1 := by
      calc _ ≤ (range (M + 1)).card := card_le_card (fun i hi => by
              rw [mem_filter] at hi; rw [mem_range]; omega)
        _ = M + 1 := card_range _
    exact_mod_cast this
  have c2 : ∑ i ∈ range m, s2 i ≤ T * (T + 1) := by
    simp only [s2]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((range m).filter (fun i => n < i + T)).card ≤ T := by
      have hinj : Set.InjOn (fun i => n - 1 - i) ((range m).filter (fun i => n < i + T)) := by
        intro a ha b hb h
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb h
        omega
      have := card_le_card_of_injOn _ (fun i hi => by
        rw [mem_coe, mem_filter, mem_range] at hi
        show n - 1 - i ∈ range T
        rw [mem_range]; omega) hinj
      simpa using this
    exact_mod_cast this
  have hmn : (m : ℝ) * (X + Y / T) ≤ n * (X + Y / T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have e3 : (n : ℝ) * (X + Y / T) = n * X + n * (Y / T) := by ring
  linarith

/-- **The prefix key hypothesis**: `E[N_m M_m] - E[M_m²] = o(n)` uniformly in `m ≤ n` and in the group. -/
def KeyHypP : Prop :=
  ∀ ε > 0, ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ),
    N0 ≤ Fintype.card G → m ≤ Fintype.card G → |keyErrP G (Fintype.card G) m| ≤ ε * Fintype.card G

theorem key_hypP : KeyHypP := by
  intro ε hε
  have hcA := ((tendsto_cA1 1).const_mul 2).add (tendsto_cA1 2)
  rw [mul_zero, add_zero] at hcA
  obtain ⟨R', hR'⟩ := (hcA.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists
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
  refine ⟨N0, fun G _ _ _ m hG hm => ?_⟩
  set n := Fintype.card G with hn
  obtain ⟨hBn, hMn, ⟨h2M, hsm, hnL⟩, hn1⟩ := hN0 n hG
  have e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hn0 : 0 < n := hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n := by
    rw [add_zero, mul_div_assoc', div_lt_one hnR] at hMn
    have : ((4 * ((R' + 1 + 2) * Mpar R' n) : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this.le
  have hkey := keyErr_paramP (G := G) e hn0 m hm (Mp (cpar n)) (Rp (cpar n)) (Lppar n) R' (Tpar R' n)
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

end CLT
end LevConjecture
