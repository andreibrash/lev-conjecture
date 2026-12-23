import LevConjecture.CLT.TwoTime.GammaJ

/-!
# Two-time estimate, part 25: crude bounds for the edge ranges

* `one_sub_piK_le`: `1 − π_{i+1} ≤ i/(n − i)`;
* `mean_Z_inc_small`: `|E[Zc · inc_i]| ≤ 2 n i/(n − i)`;
* `Ndist_swap_le`: swapping `κ < j` changes the number of distinct partial sums by at most `j − κ`;
* `Gamma_near`: hence `|Γ_j| ≤ j − κ`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem card_V_le_self (σ : Fin n → G) (i : ℕ) : (V σ i).card ≤ i := by
  unfold V; exact card_image_le.trans (by simp)

theorem one_sub_piK_le (σ : Fin n ≃ G) (i : ℕ) (hi : i < n) :
    1 - piK (σ : Fin n → G) (i + 1) ≤ (i : ℝ) / ((n : ℝ) - i) := by
  have hin : (i : ℝ) < n := by exact_mod_cast hi
  have hr : (0 : ℝ) < (n : ℝ) - i := by linarith
  unfold piK
  simp only [Nat.add_sub_cancel]
  have hden : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 = (n : ℝ) - i := by push_cast; ring
  rw [hden]
  -- the complement count
  set T := univ.filter (fun j : Fin n => i ≤ j.val) with hT
  set A := univ.filter (fun j : Fin n => i ≤ j.val ∧ S (σ : Fin n → G) i + (σ : Fin n → G) j ∉ V (σ : Fin n → G) i)
  set B := T.filter (fun j => S (σ : Fin n → G) i + (σ : Fin n → G) j ∈ V (σ : Fin n → G) i)
  have hTc : T.card = n - i := card_tail i hi.le
  have hsplit : A.card + B.card = T.card := by
    have : A = T.filter (fun j => S (σ : Fin n → G) i + (σ : Fin n → G) j ∉ V (σ : Fin n → G) i) := by
      ext j; simp [A, hT]
    rw [this, add_comm, ← card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  have hB : B.card ≤ i := by
    have hinj : Set.InjOn (fun j : Fin n => S (σ : Fin n → G) i + (σ : Fin n → G) j) B := by
      intro x _ y _ h; exact σ.injective (add_left_cancel h)
    have := card_le_card_of_injOn _ (fun j hj => (mem_filter.mp hj).2) hinj
    exact this.trans (card_V_le_self _ i)
  have hAc : ((n : ℝ) - i) - i ≤ (A.card : ℝ) := by
    have : n - i ≤ A.card + i := by omega
    have h2 : ((n - i : ℕ) : ℝ) ≤ A.card + i := by exact_mod_cast this
    rw [Nat.cast_sub hi.le] at h2; linarith
  have h3 : ((n : ℝ) - i - i) / ((n : ℝ) - i) ≤ (A.card : ℝ) / ((n : ℝ) - i) := div_le_div_of_nonneg_right hAc hr.le
  have h4 : 1 - ((n : ℝ) - i - i) / ((n : ℝ) - i) = (i : ℝ) / ((n : ℝ) - i) := by field_simp; ring
  linarith

theorem xi_mem (σ : Fin n → G) (k : ℕ) : xi σ k = 0 ∨ xi σ k = 1 := by
  unfold xi; split_ifs <;> simp

/-- Small `i`: crude bound on `E[Zc · inc_i]`. -/
theorem mean_Z_inc_small (e : Fin n ≃ G) (i : ℕ) (hi : i < n) :
    |(∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)|
      ≤ 2 * n * ((i : ℝ) / ((n : ℝ) - i)) := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hnG : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  set q := (i : ℝ) / ((n : ℝ) - i) with hq
  have hZ : ∀ σ : Fin n ≃ G, |Zc (σ : Fin n → G)| ≤ n := by
    intro σ; unfold Zc
    have h1 : Ndist (σ : Fin n → G) ≤ n := by
      unfold Ndist; exact (card_le_univ _).trans (by rw [hnG])
    rw [abs_le]; constructor <;> push_cast <;> [linarith [(Nat.cast_le (α := ℝ)).mpr h1]; linarith [(Nat.cast_nonneg (α := ℝ) (Ndist (σ : Fin n → G)))]]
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
  calc |∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i|
      ≤ ∑ σ : Fin n ≃ G, |Zc (σ : Fin n → G) * inc (σ : Fin n → G) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Fin n ≃ G, (n : ℝ) * ((1 - xi (σ : Fin n → G) (i + 1)) + (1 - piK (σ : Fin n → G) (i + 1))) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hZ σ) (hinc σ) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = 2 * n * ∑ σ : Fin n ≃ G, (1 - piK (σ : Fin n → G) (i + 1)) := by
        rw [← mul_sum, sum_add_distrib, hxi_eq]; ring
    _ ≤ 2 * n * ∑ _σ : Fin n ≃ G, q := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum (fun σ _ => one_sub_piK_le σ i hi)) (by positivity)
    _ = 2 * n * q * Fintype.card (Fin n ≃ G) := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

/-- One direction of the swap bound on the number of distinct partial sums. -/
theorem Ndist_swap_le_aux (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) :
    (Ndist (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) : ℝ)
      ≤ Ndist (σ : Fin n → G) + (j.val - κ.val : ℕ) := by
  unfold Ndist
  have hsub : univ.image (psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))
      ⊆ univ.image (psum (σ : Fin n → G))
        ∪ (win κ j).image (psum (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G)) := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    by_cases ht : κ ≤ t ∧ t < j
    · exact mem_union_right _ (mem_image.mpr ⟨t, by simp [win, ht], rfl⟩)
    · refine mem_union_left _ (mem_image.mpr ⟨t, mem_univ _, ?_⟩)
      rw [psum_swap σ κ j t hκj, if_neg ht, add_zero]
  have hw : (win κ j).card ≤ j.val - κ.val :=
    card_of_window _ κ.val (j.val - κ.val) (fun t ht => by
      simp only [win, mem_filter, mem_univ, true_and, Fin.le_def, Fin.lt_def] at ht; omega)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl (card_image_le.trans hw)))
  exact_mod_cast this

theorem Zc_swap_le (σ : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) :
    |Zc (σ : Fin n → G) - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G)| ≤ (j.val - κ.val : ℕ) := by
  have h1 := Ndist_swap_le_aux σ κ j hκj
  have h2 := Ndist_swap_le_aux ((Equiv.swap κ j).trans σ) κ j hκj
  have hinv : (Equiv.swap κ j).trans ((Equiv.swap κ j).trans σ) = σ := by ext x; simp
  rw [hinv] at h2
  unfold Zc
  rw [abs_le]; constructor <;> linarith

/-- `|Γ_j| ≤ j − κ`. -/
theorem Gamma_near (e : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) :
    |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))) / Fintype.card (Fin n ≃ G)|
      ≤ (j.val - κ.val : ℕ) := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))|
      ≤ ∑ σ : Fin n ≃ G, |xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Fin n ≃ G, ((j.val - κ.val : ℕ) : ℝ) := by
        refine sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        have hx : |xi (σ : Fin n → G) (κ.val + 1)| ≤ 1 := by
          rcases xi_mem (σ : Fin n → G) (κ.val + 1) with h | h <;> rw [h] <;> simp
        calc _ ≤ 1 * ((j.val - κ.val : ℕ) : ℝ) :=
              mul_le_mul hx (Zc_swap_le σ κ j hκj) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

theorem nOsum_eq (i : ℕ) (hi : i < n) (hn0 : 0 < n) :
    (n : ℝ) * oSum (⟨i, hi⟩ : Fin n) (1 / n)
      = -(w n (i + 1) * ((1 - 1 / (n : ℝ)) ^ i - (1 - 2 / (n : ℝ)) ^ i)) := by
  have hnR0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnR : (n : ℝ) ≠ 0 := hnR0.ne'
  rw [oSum_eq]
  unfold w
  simp only
  have : n - i - 1 = n - (i + 1) := by omega
  rw [this, show (2 : ℝ) * (1 / n) = 2 / n by ring]
  field_simp

theorem p12_bounds (i : ℕ) (hn2 : 2 ≤ n) :
    0 ≤ (1 - 2 / (n : ℝ)) ^ i ∧ (1 - 2 / (n : ℝ)) ^ i ≤ (1 - 1 / (n : ℝ)) ^ i ∧ (1 - 1 / (n : ℝ)) ^ i ≤ 1 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have a0 : 0 ≤ 1 - 2 / (n : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hn
  have a1 : 1 - 2 / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 2 / n := div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  have a3 : 0 ≤ 1 / (n : ℝ) := by positivity
  have a2 : 1 - 1 / (n : ℝ) ≤ 1 := by linarith
  exact ⟨pow_nonneg a0 _, pow_le_pow_left₀ a0 a1 _, pow_le_one₀ (a0.trans a1) a2⟩

theorem abs_nOsum_le (i : ℕ) (hi : i < n) (hn2 : 2 ≤ n) :
    |(n : ℝ) * oSum (⟨i, hi⟩ : Fin n) (1 / n)| ≤ 1 := by
  rw [nOsum_eq i hi (by omega), abs_neg]
  have hw := w_nonneg_le n (i + 1)
  obtain ⟨b0, b1, b2⟩ := p12_bounds (n := n) i hn2
  rw [abs_mul, abs_of_nonneg hw.1, abs_of_nonneg (by linarith)]
  calc w n (i + 1) * ((1 - 1 / (n : ℝ)) ^ i - (1 - 2 / (n : ℝ)) ^ i) ≤ 1 * 1 :=
        mul_le_mul hw.2 (by linarith) (by linarith) zero_le_one
    _ = 1 := by ring

theorem tri_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rcases le_total 0 (a - b) with h | h
  · rw [abs_of_nonneg h]; linarith [le_abs_self a, neg_abs_le b]
  · rw [abs_of_nonpos h]; linarith [neg_abs_le a, le_abs_self b]

theorem tri_add (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  have := tri_sub a (-b); rwa [sub_neg_eq_add, abs_neg] at this

/-- `Θ_i`, the summand of the key error. -/
noncomputable def Theta (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n i : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
    + w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)

theorem Gamma_self (κ : Fin n) (σ : Fin n ≃ G) :
    Zc (σ : Fin n → G) - Zc (((Equiv.swap κ κ).trans σ : Fin n ≃ G) : Fin n → G) = 0 := by
  rw [Equiv.swap_self]; simp

/-- **Middle range.** -/
theorem Theta_mid (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp R' : ℕ) (hM : 2 ≤ M) (i : ℕ) (hi : i < n)
    (hiM : M + 1 ≤ i) (hir : i + M + 2 ≤ n)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2) (hR6 : 6 ≤ R)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp)
    (hfree' : Mpar R' n + 2 + (i - 1) + 1 ≤ n) (hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n) :
    |Theta G n i| ≤ GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2
      + ((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) / ((n : ℝ) - i) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hin : (i : ℝ) + M + 2 ≤ n := by exact_mod_cast hir
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set r : ℝ := (n : ℝ) - i with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set κ : Fin n := ⟨i, hi⟩ with hκ
  set gam : Fin n → ℝ := fun j => (∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (i + 1) * (Zc (σ : Fin n → G)
      - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))) / Fintype.card (Fin n ≃ G) with hgam
  set J := univ.filter (fun j : Fin n => i ≤ j.val) with hJ
  have hJc : (J.card : ℝ) = r := by rw [hJ, card_tail i hi.le, Nat.cast_sub hi.le]
  have hE : (∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G)
      = (∑ j ∈ J, gam j) / r := by
    rw [sum_Z_inc_swap i hi]
    have : (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 = r := by rw [hr]; push_cast; ring
    rw [this, hgam]
    simp only
    rw [← sum_div]
    field_simp
    rfl
  -- |OP|
  set OPv := OP G κ R with hOPv
  have hOPa := OP_approx (G := G) e hn0 κ M R Lp (by simp [hκ]; omega) hR6 (by nlinarith)
    (by have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        nlinarith)
  have hns := abs_nOsum_le (n := n) i hi (by omega)
  have hOP1 : |OPv| ≤ 1 + oErr n R M := by
    have := abs_sub_abs_le_abs_sub OPv ((n : ℝ) * oSum κ (1 / n))
    linarith
  -- per-j bounds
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
          simp only [Gamma_self, mul_zero, sum_const_zero, zero_div, abs_zero]
          positivity
        · have hlt : κ < j := by
            rw [Fin.lt_def]; simp only [hκ]
            have : j.val ≠ i := fun h => hjeq (Fin.ext (by simp [hκ, h]))
            omega
          have := Gamma_near (G := G) e κ j hlt
          rw [hgam]; simp only
          refine this.trans ?_
          have : (j.val - κ.val : ℕ) ≤ M := by simp [hκ]; omega
          exact_mod_cast this
      have := tri_sub (gam j) OPv
      linarith
    · have := Gamma_approx (G := G) e hn0 M R Lp hM κ j (by simp [hκ]; omega) (by simp [hκ]; omega) hsm h7 hn hLp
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
  -- the π-variance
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
  -- assemble
  have hw := w_nonneg_le n (i + 1)
  have hO := nOsum_eq (n := n) i hi hn0
  unfold Theta
  rw [hE, mul_div_assoc]
  set V := (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
      / Fintype.card (Fin n ≃ G) with hV
  have hdecomp : (∑ j ∈ J, gam j) / r + w n (i + 1) * V
      = ((∑ j ∈ J, gam j) / r - OPv) + (OPv - (n : ℝ) * oSum κ (1 / n))
        + w n (i + 1) * (V - (p1 - p2)) := by rw [hO]; ring
  rw [hdecomp]
  have hwv : |w n (i + 1) * (V - (p1 - p2))| ≤ 2 * errG R' n 1 + errG R' n 2 + 1 / r := by
    rw [abs_mul, abs_of_nonneg hw.1]
    calc w n (i + 1) * |V - (p1 - p2)| ≤ 1 * |V - (p1 - p2)| :=
          mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hvar
  have hfin : ((M + 1) * (M + |OPv|) + 2 ^ 10 * Real.exp 8 * M * M) / r + 1 / r
      ≤ ((M + 1) * (M + 1 + oErr n R M) + 2 ^ 10 * Real.exp 8 * M * M + 1) / r := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hr0.le
    have : (M + 1 : ℝ) * (M + |OPv|) ≤ (M + 1) * (M + 1 + oErr n R M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have := tri_add ((∑ j ∈ J, gam j) / r - OPv + (OPv - (n : ℝ) * oSum κ (1 / n))) (w n (i + 1) * (V - (p1 - p2)))
  have := tri_add ((∑ j ∈ J, gam j) / r - OPv) (OPv - (n : ℝ) * oSum κ (1 / n))
  have := abs_sub_comm OPv ((n : ℝ) * oSum κ (1 / n))
  linarith

theorem var_term_le (e : Fin n ≃ G) (i : ℕ) (hi : i < n) :
    |w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G)| ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hw := w_nonneg_le n (i + 1)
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
  calc w n (i + 1) * _ ≤ 1 * (Fintype.card (Fin n ≃ G) : ℝ) := mul_le_mul hw.2 hS1 hS0 zero_le_one
    _ = _ := one_mul _

theorem Theta_tail (e : Fin n ≃ G) (i : ℕ) (hi : i < n) : |Theta G n i| ≤ ((n : ℝ) - i) + 1 := by
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hN : ∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i
      = -∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i := by
    have h0 := sum_inc_zero (G := G) i hi
    unfold Zc
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, h0]; ring
  have h1 := abs_mean_N_inc_le (G := G) e i hi
  have h2 := var_term_le e i hi
  unfold Theta
  rw [hN, neg_div]
  have := tri_add (-((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) * inc (σ : Fin n → G) i)
      / Fintype.card (Fin n ≃ G)))
    (w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G))
  rw [abs_neg] at this
  linarith

theorem Theta_small (e : Fin n ≃ G) (i : ℕ) (hi : i < n) :
    |Theta G n i| ≤ 2 * n * ((i : ℝ) / ((n : ℝ) - i)) + 1 := by
  have h1 := mean_Z_inc_small e i hi
  have h2 := var_term_le e i hi
  unfold Theta
  have := tri_add ((∑ σ : Fin n ≃ G, Zc (σ : Fin n → G) * inc (σ : Fin n → G) i) / Fintype.card (Fin n ≃ G))
    (w n (i + 1) * (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)))
        / Fintype.card (Fin n ≃ G))
  linarith

theorem keyErr_eq_Theta (e : Fin n ≃ G) : keyErr G n = -∑ i ∈ range n, w n (i + 1) * Theta G n i := by
  rw [keyErr_eq e]; rfl

theorem abs_keyErr_le (e : Fin n ≃ G) : |keyErr G n| ≤ ∑ i ∈ range n, |Theta G n i| := by
  rw [keyErr_eq_Theta e, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  have hw := w_nonneg_le n (i + 1)
  rw [abs_of_nonneg hw.1]
  calc w n (i + 1) * |Theta G n i| ≤ 1 * |Theta G n i| := mul_le_mul_of_nonneg_right hw.2 (abs_nonneg _)
    _ = _ := one_mul _

theorem GErr_nonneg (n R M : ℕ) : 0 ≤ GErr n R M := by unfold GErr; positivity
theorem oErr_nonneg (n R L : ℕ) : 0 ≤ oErr n R L := by unfold oErr; positivity

/-- **Parametric bound on the key error.** -/
theorem keyErr_param (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp R' T : ℕ) (hM : 2 ≤ M)
    (hT1 : M + 2 ≤ T) (hT2 : Mpar R' n + 2 ≤ T) (h2M : 2 * M ≤ n)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2) (hR6 : 6 ≤ R)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp)
    (hsmall' : 4 * ((R' + 1 + 2) * Mpar R' n) ≤ n) :
    |keyErr G n| ≤ (M + 1) * (4 * M + 1) + T * (T + 1)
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
  have hb : ∀ i ∈ range n, |Theta G n i| ≤ s1 i + s2 i + (X + Y / T) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hs1 : 0 ≤ s1 i := by simp only [s1]; split_ifs <;> positivity
    have hs2 : 0 ≤ s2 i := by simp only [s2]; split_ifs <;> positivity
    have hYT : 0 ≤ Y / T := by positivity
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
        have hT : (T : ℝ) ≤ (n : ℝ) - i := by
          have : i + T ≤ n := by omega
          have : ((i + T : ℕ) : ℝ) ≤ n := by exact_mod_cast this
          push_cast at this; linarith
        have : Y / ((n : ℝ) - i) ≤ Y / T := div_le_div_of_nonneg_left hY0 hTpos hT
        rw [← hX, ← hY] at h
        have : X + Y / ((n : ℝ) - i) = GErr n R M + oErr n R M + 2 * errG R' n 1 + errG R' n 2
            + Y / ((n : ℝ) - i) := by rw [hX]
        linarith
  refine (abs_keyErr_le e).trans ((sum_le_sum hb).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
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
  have e3 : (n : ℝ) * (X + Y / T) = n * X + n * (Y / T) := by ring
  rw [e3]
  linarith

end CLT
end LevConjecture
