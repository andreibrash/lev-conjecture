import LevConjecture.CLT.TwoTime.Final
import LevConjecture.Prefix.Mean

/-!
# Prefix CLT, part 1: the two-time machinery for a set of times `X`

`ZcX ρ X` counts the group elements that are not a partial sum at a time in `X`
(`X = univ` gives `Zc`, `X = Tm n m` gives `n - N_m`). The Bonferroni expansion of `ξ_k ZcX` runs over
configurations `(A₁, A₂)` with `A₂ ⊆ X`. Every per-configuration estimate of the two-time analysis is reused
verbatim; every summed bound over `A₂ ⊆ univ` of nonnegative terms dominates the sum over `A₂ ⊆ X`.
The only new computation is the O-class generating sum `oSumX` (`oSumX_eq`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-! ### Counting over a set of times -/

/-- Number of times in `X` whose partial sum is `g`. -/
def HcX (ρ : Fin n → G) (X : Finset (Fin n)) (g : G) : ℕ := (X.filter (fun t => psum ρ t = g)).card

/-- Number of group elements that are not a partial sum at a time in `X`. -/
noncomputable def ZcX (ρ : Fin n → G) (X : Finset (Fin n)) : ℝ :=
  ∑ g : G, (if HcX ρ X g = 0 then (1 : ℝ) else 0)

theorem ZcX_eq_card (ρ : Fin n → G) (X : Finset (Fin n)) :
    ZcX ρ X = (Fintype.card G : ℝ) - (X.image (psum ρ)).card := by
  unfold ZcX
  rw [sum_boole]
  have h : (univ.filter (fun g => HcX ρ X g = 0)).card + (X.image (psum ρ)).card = Fintype.card G := by
    rw [← card_univ, ← card_union_of_disjoint]
    · congr 1; ext g
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, iff_true]
      by_cases h : ∃ t ∈ X, psum ρ t = g
      · exact Or.inr h
      · left; unfold HcX; rw [card_eq_zero, filter_eq_empty_iff]; intro t ht h'; exact h ⟨t, ht, h'⟩
    · rw [disjoint_left]; intro g h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
      unfold HcX at h1; rw [card_eq_zero, filter_eq_empty_iff] at h1
      exact h1 ht rfl
  have h' : (((univ.filter (fun g => HcX ρ X g = 0)).card : ℕ) : ℝ) + ((X.image (psum ρ)).card : ℝ)
      = Fintype.card G := by exact_mod_cast h
  linarith

theorem choose_HcX (ρ : Fin n → G) (X : Finset (Fin n)) (g : G) (c : ℕ) :
    (((HcX ρ X g).choose c : ℕ) : ℝ)
      = ∑ A2 ∈ X.powersetCard c, (if ∀ t ∈ A2, psum ρ t = g then (1 : ℝ) else 0) := by
  rw [sum_boole, HcX, ← card_powersetCard]
  congr 2
  ext A
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs.trans (filter_subset _ _), hc⟩, fun t ht => (mem_filter.mp (hs ht)).2⟩
  · rintro ⟨⟨hs, hc⟩, h⟩
    exact ⟨fun t ht => mem_filter.mpr ⟨hs ht, h t ht⟩, hc⟩

/-- Configuration sum of total size `a`, with `A₂ ⊆ X`. -/
noncomputable def cfgSumX (ρ1 ρ2 : Fin n → G) (κ : Fin n) (X : Finset (Fin n)) (a : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard p.1,
    ∑ A2 ∈ X.powersetCard p.2, Wt ρ1 ρ2 κ A1 A2

theorem cfgSumX_eq (e : Fin n ≃ G) (ρ1 ρ2 : Fin n → G) (κ : Fin n) (X : Finset (Fin n)) (a : ℕ) :
    ∑ g : G, ((((hit1 ρ1 κ).card + HcX ρ2 X g).choose a : ℕ) : ℝ) = cfgSumX ρ1 ρ2 κ X a := by
  unfold cfgSumX
  simp_rw [Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, choose_hit1, choose_HcX, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A1 _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A2 _ => ?_)
  unfold Wt
  rw [← mul_sum, sum_g_const e]

/-- **Pointwise Bonferroni over configurations with `A₂ ⊆ X`.** -/
theorem pointwise_cfgX (e : Fin n ≃ G) (ρ1 ρ2 : Fin n → G) (κ : Fin n) (X : Finset (Fin n)) (R : ℕ) :
    |xi ρ1 (κ.val + 1) * ZcX ρ2 X - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSumX ρ1 ρ2 κ X a|
      ≤ cfgSumX ρ1 ρ2 κ X (R + 1) := by
  rw [xi_eq_ite]
  unfold ZcX
  rw [mul_sum]
  simp_rw [card_add_eq_zero_ite]
  rw [← cfgSumX_eq e]
  have hsw : ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSumX ρ1 ρ2 κ X a
      = ∑ g : G, ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * ((((hit1 ρ1 κ).card + HcX ρ2 X g).choose a : ℕ) : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← cfgSumX_eq e, mul_sum]
  rw [hsw, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun g _ => ?_))
  exact bonf_err _ R

/-! ### Straddling configurations -/

/-- The straddling part of the configuration sums with `A₂ ⊆ X`. -/
noncomputable def stradSumX (κ j : Fin n) (X : Finset (Fin n)) (a : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard p.1,
    ∑ A2 ∈ (X.powersetCard p.2).filter (fun A => straddles κ j A),
      ∑ σ : Fin n ≃ G, (Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
        - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2)

theorem sum_cfgSumX_sub (κ j : Fin n) (hκj : κ < j) (X : Finset (Fin n)) (a : ℕ) :
    ∑ σ : Fin n ≃ G, (cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X a
      - cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X a)
      = stradSumX (G := G) κ j X a := by
  unfold cfgSumX stradSumX
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A1 _ => ?_)
  rw [sum_comm, sum_filter]
  refine sum_congr rfl (fun A2 _ => ?_)
  split_ifs with h
  · rfl
  · exact sum_eq_zero (fun σ _ => Wt_sub_eq_zero σ κ j hκj A1 A2 h)

/-- **Expansion of `Γ_j^X`.** -/
theorem Gamma_expandX (e : Fin n ≃ G) (κ j : Fin n) (hκj : κ < j) (X : Finset (Fin n)) (R : ℕ) :
    |∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)
      - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSumX (G := G) κ j X a|
      ≤ ∑ σ : Fin n ≃ G, (cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X (R + 1)
          + cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X (R + 1)) := by
  have hexp : ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSumX (G := G) κ j X a
      = ∑ σ : Fin n ≃ G, (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X a
        - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X a) := by
    simp_rw [← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_sum, sum_cfgSumX_sub κ j hκj X a]
  rw [hexp, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => ?_))
  have h1 := pointwise_cfgX e (σ : Fin n → G) (σ : Fin n → G) κ X R
  have h2 := pointwise_cfgX e (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X R
  have : xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)
      - (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X a
        - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
          * cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X a)
      = (xi (σ : Fin n → G) (κ.val + 1) * ZcX (σ : Fin n → G) X
          - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X a)
        - (xi (σ : Fin n → G) (κ.val + 1) * ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X
          - ∑ a ∈ range (R + 1), (-1 : ℝ) ^ a
            * cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X a) := by ring
  rw [this]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-! ### Monotonicity in `X` -/

theorem Wt_nonneg (ρ1 ρ2 : Fin n → G) (κ : Fin n) (A1 A2 : Finset (Fin n)) : 0 ≤ Wt ρ1 ρ2 κ A1 A2 := by
  unfold Wt; split_ifs <;> positivity

theorem cfgSumX_le (ρ1 ρ2 : Fin n → G) (κ : Fin n) (X : Finset (Fin n)) (a : ℕ) :
    cfgSumX ρ1 ρ2 κ X a ≤ cfgSum ρ1 ρ2 κ a := by
  unfold cfgSumX cfgSum
  refine sum_le_sum (fun p _ => sum_le_sum (fun A1 _ => ?_))
  exact sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_univ X))
    (fun A2 _ _ => Wt_nonneg _ _ _ _ _)

theorem trunc_boundX (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j)
    (X : Finset (Fin n)) (a : ℕ) (h7 : 7 ≤ (a + 1) / 2)
    (hn : 4 * ((a + 6) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 6) * Real.log (n + 1) ≤ Lp) :
    (∑ σ : Fin n ≃ G, (cfgSumX (σ : Fin n → G) (σ : Fin n → G) κ X a
        + cfgSumX (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ X a))
        / Fintype.card (Fin n ≃ G)
      ≤ (a + 1) ^ 2 * (64 * (n : ℝ) ^ 3 * (8 ^ ((a + 1) / 2) / ((a + 1) / 2).factorial)) := by
  refine le_trans ?_ (trunc_bound (G := G) e hn0 (Lp := Lp) κ j hκ hκj a h7 hn hL)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun σ _ => add_le_add (cfgSumX_le _ _ _ _ _) (cfgSumX_le _ _ _ _ _))

theorem sum_pairs_monoX (Y X : Finset (Fin n)) (f : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hf : ∀ A1 A2, 0 ≤ f A1 A2) :
    ∑ A1 ∈ Y.powerset, ∑ A2 ∈ X.powerset, f A1 A2
      ≤ ∑ A1 ∈ Y.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset, f A1 A2 :=
  sum_le_sum (fun A1 _ => sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (subset_univ X))
    (fun A2 _ _ => hf A1 A2))

/-- `sum_sizes_eq` with `A₂ ⊆ Y`. -/
theorem sum_sizes_eqX (X Y : Finset (Fin n)) (R : ℕ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ a ∈ range (R + 1), ∑ x ∈ antidiagonal a, ∑ A1 ∈ X.powersetCard x.1,
      ∑ A2 ∈ Y.powersetCard x.2, f A1 A2
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ Y.powerset,
          (if A1.card + A2.card ≤ R then f A1 A2 else 0) := by
  have h1 : ∀ x : ℕ × ℕ, ∑ A1 ∈ X.powersetCard x.1, ∑ A2 ∈ Y.powersetCard x.2, f A1 A2
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ Y.powerset,
          (if (A1.card, A2.card) = x then f A1 A2 else 0) := by
    intro x
    rw [powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl (fun A1 _ => ?_)
    rw [powersetCard_eq_filter, sum_filter]
    split_ifs with h
    · refine sum_congr rfl (fun A2 _ => ?_)
      by_cases h2 : A2.card = x.2
      · rw [if_pos h2, if_pos (Prod.ext h h2)]
      · rw [if_neg h2, if_neg (fun e => h2 (congrArg Prod.snd e))]
    · symm; refine sum_eq_zero (fun A2 _ => ?_)
      rw [if_neg (fun e => h (congrArg Prod.fst e))]
  simp only [h1]
  have hswap : ∀ (T : Finset (ℕ × ℕ)), ∑ x ∈ T, ∑ A1 ∈ X.powerset, ∑ A2 ∈ Y.powerset,
      (if (A1.card, A2.card) = x then f A1 A2 else 0)
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ Y.powerset, ∑ x ∈ T,
          (if (A1.card, A2.card) = x then f A1 A2 else 0) := by
    intro T
    rw [sum_comm]
    refine sum_congr rfl (fun A1 _ => ?_)
    rw [sum_comm]
  simp only [hswap]
  rw [sum_comm]
  refine sum_congr rfl (fun A1 _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun A2 _ => ?_)
  simp only [sum_ite_eq]
  rw [← sum_filter]
  by_cases h : A1.card + A2.card ≤ R
  · rw [if_pos h]
    have : (range (R + 1)).filter (fun a => (A1.card, A2.card) ∈ Finset.HasAntidiagonal.antidiagonal a) = {A1.card + A2.card} := by
      ext a; simp only [mem_filter, mem_range, mem_singleton, Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [this, sum_singleton]
  · rw [if_neg h]
    have : (range (R + 1)).filter (fun a => (A1.card, A2.card) ∈ Finset.HasAntidiagonal.antidiagonal a) = ∅ := by
      ext a; simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false,
        Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [this, sum_empty]

/-! ### The O-class sum over `A₂ ⊆ X` -/

/-- Truncated signed O-class sum of collision probabilities, `A₂ ⊆ X`. -/
noncomputable def OPX (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (κ : Fin n) (X : Finset (Fin n))
    (R : ℕ) : ℝ :=
  ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
    (if A1.card + A2.card ≤ R ∧ κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
      then (-1 : ℝ) ^ (A1.card + A2.card) * Pcoll G (A1 ∪ A2) else 0)

/-- The O-class generating sum, `A₂ ⊆ X`. -/
noncomputable def oSumX (κ : Fin n) (X : Finset (Fin n)) (x : ℝ) : ℝ :=
  ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
    (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0)

theorem oSumX_eq (κ : Fin n) (X : Finset (Fin n)) (hκX : κ ∈ X) (hBX : before κ ⊆ X) (x : ℝ) :
    oSumX κ X x = -x * (1 - x) ^ (X.filter (fun t => κ < t)).card
      * ((1 - x) ^ κ.val - (1 - 2 * x) ^ κ.val) := by
  classical
  set Bf := before κ with hBf
  set Af := X.filter (fun t : Fin n => κ < t) with hAf
  have hdisj : Disjoint Bf Af := by
    rw [disjoint_left]; intro t h1 h2
    simp only [hBf, before, hAf, mem_filter, mem_univ, true_and] at h1 h2
    exact absurd (h1.trans h2.2) (lt_irrefl _)
  have hκB : κ ∉ Bf := by simp [hBf, before]
  have hκA : κ ∉ Af := by simp [hAf]
  have hX : X = insert κ (Bf ∪ Af) := by
    ext t
    simp only [mem_insert, mem_union, hAf, mem_filter]
    constructor
    · intro ht
      rcases lt_trichotomy t κ with h | h | h
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨ht, h⟩)
    · rintro (h | h | h)
      · exact h ▸ hκX
      · exact hBX h
      · exact h.1
  have hcardB : Bf.card = κ.val := card_before κ
  unfold oSumX
  rw [← hBf]
  have hinner : ∀ A1 ∈ Bf.powerset, ∑ A2 ∈ X.powerset,
      (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0)
      = -x * (1 - x) ^ Af.card * ∑ B ∈ Bf.powerset,
          (if (A1 ∩ B).Nonempty then (-1 : ℝ) ^ (A1.card + B.card) * x ^ (A1 ∪ B).card else 0) := by
    intro A1 hA1
    have hA1B : A1 ⊆ Bf := mem_powerset.mp hA1
    rw [hX, sum_powerset_insert (show κ ∉ Bf ∪ Af by simp [hκB, hκA])]
    have h0 : ∑ A2 ∈ (Bf ∪ Af).powerset,
        (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * x ^ (A1 ∪ A2).card else 0) = 0 := by
      refine sum_eq_zero (fun A2 hA2 => ?_)
      have : κ ∉ A2 := fun h => (show κ ∉ Bf ∪ Af by simp [hκB, hκA]) (mem_powerset.mp hA2 h)
      rw [if_neg (fun h => this h.1)]
    rw [h0, zero_add, sum_powerset_union_disj Bf Af hdisj, mul_sum]
    refine sum_congr rfl (fun B hB => ?_)
    have hBB : B ⊆ Bf := mem_powerset.mp hB
    rw [← sum_neg_pow_card Af x, mul_sum, sum_mul]
    refine sum_congr rfl (fun C hC => ?_)
    have hCA : C ⊆ Af := mem_powerset.mp hC
    have hBC : Disjoint B C := disjoint_of_subset_left hBB (disjoint_of_subset_right hCA hdisj)
    have hA1C : Disjoint A1 C := disjoint_of_subset_left hA1B (disjoint_of_subset_right hCA hdisj)
    have hκBC : κ ∉ B ∪ C := by
      simp only [mem_union, not_or]; exact ⟨fun h => hκB (hBB h), fun h => hκA (hCA h)⟩
    have hκ1 : κ ∉ A1 := fun h => hκB (hA1B h)
    have hint : A1 ∩ insert κ (B ∪ C) = A1 ∩ B := by
      ext t; simp only [mem_inter, mem_insert, mem_union]
      constructor
      · rintro ⟨h1, h2 | h2 | h2⟩
        · exact absurd (h2 ▸ h1) hκ1
        · exact ⟨h1, h2⟩
        · exact absurd h2 (disjoint_left.mp hA1C h1)
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inl h2)⟩
    have hcard2 : (insert κ (B ∪ C)).card = B.card + C.card + 1 := by
      rw [card_insert_of_notMem hκBC, card_union_of_disjoint hBC]
    have hU : A1 ∪ insert κ (B ∪ C) = insert κ ((A1 ∪ B) ∪ C) := by ext t; simp
    have hκU : κ ∉ (A1 ∪ B) ∪ C := by
      simp only [mem_union, not_or]; exact ⟨⟨hκ1, fun h => hκB (hBB h)⟩, fun h => hκA (hCA h)⟩
    have hdisj2 : Disjoint (A1 ∪ B) C := disjoint_union_left.mpr ⟨hA1C, hBC⟩
    have hcardU : (A1 ∪ insert κ (B ∪ C)).card = (A1 ∪ B).card + C.card + 1 := by
      rw [hU, card_insert_of_notMem hκU, card_union_of_disjoint hdisj2]
    rw [hint, hcard2, hcardU]
    simp only [mem_insert_self, true_and]
    split_ifs
    · rw [neg_pow]; ring
    · ring
  rw [sum_congr rfl hinner, ← mul_sum]
  have hov : ∑ A1 ∈ Bf.powerset, ∑ B ∈ Bf.powerset,
      (if (A1 ∩ B).Nonempty then (-1 : ℝ) ^ (A1.card + B.card) * x ^ (A1 ∪ B).card else 0)
      = (1 - x) ^ Bf.card - (1 - 2 * x) ^ Bf.card := by
    rw [← pair_sum_all Bf x, ← pair_sum_disj Bf x, ← sum_sub_distrib]
    refine sum_congr rfl (fun A _ => ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun B _ => ?_)
    by_cases h : (A ∩ B).Nonempty
    · rw [if_pos h, if_neg (fun hd => by
        obtain ⟨t, ht⟩ := h; rw [mem_inter] at ht; exact disjoint_left.mp hd ht.1 ht.2)]; ring
    · rw [if_neg h, if_pos (by rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.mp h)]; ring
  rw [hov, hcardB]

theorem card_Tm_after (m : ℕ) (hm : m ≤ n) (κ : Fin n) (hκ : κ.val < m) :
    ((Prefix.Tm n m).filter (fun t => κ < t)).card = m - κ.val - 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Prefix.Tm n m) (fun t => κ < t)
  have h2 : (Prefix.Tm n m).filter (fun t => ¬ κ < t) = Finset.Iic κ := by
    ext t
    simp only [Prefix.Tm, mem_filter, mem_univ, true_and, mem_Iic, Fin.lt_def, Fin.le_def]
    omega
  rw [h2, Fin.card_Iic, Prefix.card_Tm hm] at h1
  omega

theorem OP_approxX (e : Fin n ≃ G) (hn0 : 0 < n) (κ : Fin n) (X : Finset (Fin n)) (L R Lp : ℕ)
    (hκL : L ≤ κ.val) (hR : 6 ≤ R)
    (hn : 4 * (R * (Lp + 1)) ≤ n) (hLp : 6 * (R : ℝ) * Real.log (n + 1) ≤ Lp) :
    |OPX G κ X R - n * oSumX κ X (1 / n)| ≤ oErr n R L := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set R0 := R / 2 + 1 with hR0
  have hκb : κ ∉ before κ := by simp [before]
  set E1 : Finset (Fin n) → ℝ := fun U => if κ ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ R then
      ((n : ℝ) + 1) ^ U.card * Real.exp (-(L : ℝ) / 2)
        + 2 ^ (U.card + 1) * ((n : ℝ) / (n : ℝ) ^ U.card)
          * (indP (∃ t ∈ TO2 κ L, t ⊆ U) + indP (∃ t ∈ TO3 κ L, t ⊆ U)) else 0 with hE1
  set E2 : Finset (Fin n) → ℝ := fun U => if κ ∈ U ∧ R0 ≤ U.card then (n : ℝ) / (n : ℝ) ^ U.card else 0
    with hE2
  have hE1n : ∀ U, 0 ≤ E1 U := by
    intro U; simp only [hE1]; split_ifs
    · have := indP_nonneg (∃ t ∈ TO2 κ L, t ⊆ U); have := indP_nonneg (∃ t ∈ TO3 κ L, t ⊆ U); positivity
    · exact le_rfl
  have hE2n : ∀ U, 0 ≤ E2 U := by intro U; simp only [hE2]; split_ifs <;> positivity
  have hO : (n : ℝ) * oSumX κ X (1 / n) = ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
      (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2).card)
        else 0) := by
    unfold oSumX
    rw [mul_sum]
    refine sum_congr rfl (fun A1 _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun A2 _ => ?_)
    split_ifs
    · rw [one_div_pow]; field_simp
    · ring
  have hpt : ∀ A1 ∈ (before κ).powerset, ∀ A2 ∈ X.powerset,
      |(if A1.card + A2.card ≤ R ∧ κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
          then (-1 : ℝ) ^ (A1.card + A2.card) * Pcoll G (A1 ∪ A2) else 0)
        - (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card)
            * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2).card) else 0)|
      ≤ (if True then E1 (A1 ∪ A2) + E2 (A1 ∪ A2) else 0) := by
    intro A1 hA1 A2 _
    rw [if_pos trivial]
    have hA1b : A1 ⊆ before κ := mem_powerset.mp hA1
    by_cases hc : κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
    · obtain ⟨hκ2, hov⟩ := hc
      have hκU : κ ∈ A1 ∪ A2 := mem_union_right _ hκ2
      obtain ⟨s, hs⟩ := hov
      rw [mem_inter] at hs
      have hsκ : s ≠ κ := fun h => hκb (h ▸ hA1b hs.1)
      have hU2 : 2 ≤ (A1 ∪ A2).card := by
        have : ({s, κ} : Finset (Fin n)) ⊆ A1 ∪ A2 := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_union_left _ hs.1
          · exact hκU
        have := card_le_card this; rw [card_pair hsκ] at this; exact this
      have hUa : (A1 ∪ A2).card ≤ A1.card + A2.card := card_union_le _ _
      have hsgn : |(-1 : ℝ) ^ (A1.card + A2.card)| = 1 := by simp
      by_cases ha : A1.card + A2.card ≤ R
      · rw [if_pos ⟨ha, hκ2, ⟨s, mem_inter.mpr hs⟩⟩, if_pos ⟨hκ2, ⟨s, mem_inter.mpr hs⟩⟩, ← mul_sub, abs_mul,
          hsgn, one_mul]
        have hE1v : E1 (A1 ∪ A2) = ((n : ℝ) + 1) ^ (A1 ∪ A2).card * Real.exp (-(L : ℝ) / 2)
            + 2 ^ ((A1 ∪ A2).card + 1) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2).card)
              * (indP (∃ t ∈ TO2 κ L, t ⊆ A1 ∪ A2) + indP (∃ t ∈ TO3 κ L, t ⊆ A1 ∪ A2)) := by
          simp only [hE1]; rw [if_pos ⟨hκU, hU2, by omega⟩]
        have hlp := lp_mono (n := n) (b := (A1 ∪ A2).card) (c := R) (Lp := Lp) (by omega) hn hLp
        have := Pcoll_err (G := G) e hn0 κ L hκL (A1 ∪ A2) hκU hU2 hlp.1 hlp.2
        rw [← hE1v] at this
        linarith [hE2n (A1 ∪ A2)]
      · rw [if_neg (fun h => ha h.1), if_pos ⟨hκ2, ⟨s, mem_inter.mpr hs⟩⟩, zero_sub, abs_neg, abs_mul, hsgn,
          one_mul, abs_of_nonneg (by positivity)]
        have hE2v : E2 (A1 ∪ A2) = (n : ℝ) / (n : ℝ) ^ (A1 ∪ A2).card := by
          simp only [hE2]
          rw [if_pos ⟨hκU, by
            have : A1.card ≤ (A1 ∪ A2).card := card_le_card subset_union_left
            have : A2.card ≤ (A1 ∪ A2).card := card_le_card subset_union_right
            omega⟩]
        rw [hE2v]; linarith [hE1n (A1 ∪ A2)]
    · rw [if_neg (fun h => hc h.2), if_neg hc, sub_zero, abs_zero]
      linarith [hE1n (A1 ∪ A2), hE2n (A1 ∪ A2)]
  have hsumpt := sum_le_sum (fun A1 hA1 => sum_le_sum (fun A2 hA2 => hpt A1 hA1 A2 hA2))
  have hmono := sum_pairs_monoX (before κ) X (fun A1 A2 => if True then E1 (A1 ∪ A2) + E2 (A1 ∪ A2) else 0)
    (fun A1 A2 => by rw [if_pos trivial]; exact add_nonneg (hE1n _) (hE2n _))
  have hpairs := sum_pairs_gen (before κ) (fun _ _ => True) (fun U => E1 U + E2 U)
    (fun U => add_nonneg (hE1n U) (hE2n U))
  have hU1 : ∑ U ∈ (univ : Finset (Fin n)).powerset, (4 : ℝ) ^ U.card * E1 U
      ≤ (R + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2)) + 2 ^ 12 * L * Real.exp 8 / n := by
    have hsplit : ∀ U, (4 : ℝ) ^ U.card * E1 U
        ≤ (if U.card ≤ R then (4 : ℝ) ^ U.card * (((n : ℝ) + 1) ^ U.card * Real.exp (-(L : ℝ) / 2)) else 0)
          + 2 * ((if U.card ≤ R then (4 : ℝ) ^ U.card * ((2 : ℝ) ^ U.card * ((n : ℝ) ^ 1 / (n : ℝ) ^ U.card)
                * (if ∃ t ∈ TO2 κ L, t ⊆ U then 1 else 0)) else 0)
            + (if U.card ≤ R then (4 : ℝ) ^ U.card * ((2 : ℝ) ^ U.card * ((n : ℝ) ^ 1 / (n : ℝ) ^ U.card)
                * (if ∃ t ∈ TO3 κ L, t ⊆ U then 1 else 0)) else 0)) := by
      intro U
      simp only [hE1]
      by_cases h : κ ∈ U ∧ 2 ≤ U.card ∧ U.card ≤ R
      · rw [if_pos h, if_pos h.2.2, if_pos h.2.2, if_pos h.2.2]
        unfold indP
        rw [pow_one, pow_succ]
        apply le_of_eq; ring
      · rw [if_neg h, mul_zero]
        have : ∀ (T : Finset (Finset (Fin n))), 0 ≤ (if U.card ≤ R then (4 : ℝ) ^ U.card *
            ((2 : ℝ) ^ U.card * ((n : ℝ) ^ 1 / (n : ℝ) ^ U.card) * (if ∃ t ∈ T, t ⊆ U then 1 else 0)) else 0) := by
          intro T; split_ifs <;> positivity
        have h0 : 0 ≤ (if U.card ≤ R then (4 : ℝ) ^ U.card * (((n : ℝ) + 1) ^ U.card * Real.exp (-(L : ℝ) / 2))
          else 0) := by split_ifs <;> positivity
        linarith [this (TO2 κ L), this (TO3 κ L)]
    refine (sum_le_sum (fun U _ => hsplit U)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
    have s1 := sum_spread_part (n := n) R L
    have s2 := sum_U_pattern hn0 (TO2 κ L) 2 (fun t ht => (mem_filter.mp ht).2) R 1 2 (by norm_num)
    have s3 := sum_U_pattern hn0 (TO3 κ L) 3 (fun t ht => (mem_filter.mp ht).2) R 1 2 (by norm_num)
    have c2 : ((TO2 κ L).card : ℝ) ≤ 3 * L := by exact_mod_cast card_TO2 κ L
    have c3 : ((TO3 κ L).card : ℝ) ≤ 2 * L * n := by exact_mod_cast card_TO3 κ L
    have e2 : (n : ℝ) ^ 1 / (n : ℝ) ^ 2 * ((4 * 2) ^ 2 * Real.exp (4 * 2)) = 64 * Real.exp 8 / n := by
      field_simp; norm_num
    have e3 : (n : ℝ) ^ 1 / (n : ℝ) ^ 3 * ((4 * 2) ^ 3 * Real.exp (4 * 2)) = 512 * Real.exp 8 / n / n := by
      field_simp; norm_num
    rw [e2] at s2; rw [e3] at s3
    have hE : 0 ≤ Real.exp 8 / n := by positivity
    have s2' : ((TO2 κ L).card : ℝ) * (64 * Real.exp 8 / n) ≤ 192 * L * (Real.exp 8 / n) := by
      have : ((TO2 κ L).card : ℝ) * (64 * Real.exp 8 / n) = ((TO2 κ L).card : ℝ) * 64 * (Real.exp 8 / n) := by ring
      rw [this]; nlinarith
    have s3' : ((TO3 κ L).card : ℝ) * (512 * Real.exp 8 / n / n) ≤ 1024 * L * (Real.exp 8 / n) := by
      have : ((TO3 κ L).card : ℝ) * (512 * Real.exp 8 / n / n) = ((TO3 κ L).card : ℝ) / n * 512 * (Real.exp 8 / n) := by
        ring
      rw [this]
      have : ((TO3 κ L).card : ℝ) / n ≤ 2 * L := by rw [div_le_iff₀ hnR]; linarith
      nlinarith
    have : 2 ^ 12 * (L : ℝ) * Real.exp 8 / n = 4096 * L * (Real.exp 8 / n) := by ring
    rw [this]
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hU2 : ∑ U ∈ (univ : Finset (Fin n)).powerset, (4 : ℝ) ^ U.card * E2 U
      ≤ ((n : ℝ) + 1) * (4 ^ R0 / (R0 - 1).factorial) := by
    have := sum_tail_part hn0 κ R0 (by omega)
    refine le_trans (le_of_eq (sum_congr rfl (fun U _ => ?_))) this
    simp only [hE2]; split_ifs <;> ring
  unfold OPX
  rw [hO, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun A1 _ => abs_sum_le_sum_abs _ _)).trans ?_
  refine hsumpt.trans (hmono.trans (hpairs.trans ?_))
  simp only [mul_add, sum_add_distrib]
  unfold oErr
  rw [show R0 - 1 = R / 2 by omega] at hU2
  linarith

/-! ### `Γ_j^X ≈ OPX` -/

/-- The truncated signed straddle sum as a sum over all pairs with `A₂ ⊆ X`. -/
theorem strad_as_pairsX (κ j : Fin n) (X : Finset (Fin n)) (R : ℕ) :
    (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSumX (G := G) κ j X a) / Fintype.card (Fin n ≃ G)
      = ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
          (if A1.card + A2.card ≤ R then
            (if straddles κ j A2 then (-1 : ℝ) ^ (A1.card + A2.card) * dcfg G κ j A1 A2 else 0) else 0) := by
  rw [← sum_sizes_eqX (before κ) X R (fun A1 A2 =>
    if straddles κ j A2 then (-1 : ℝ) ^ (A1.card + A2.card) * dcfg G κ j A1 A2 else 0), sum_div]
  refine sum_congr rfl (fun a _ => ?_)
  unfold stradSumX
  rw [mul_sum, sum_div]
  refine sum_congr rfl (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [mul_sum, sum_div]
  refine sum_congr rfl (fun A1 hA1 => ?_)
  rw [sum_filter, mul_sum, sum_div]
  refine sum_congr rfl (fun A2 hA2 => ?_)
  have h1 := (mem_powersetCard.mp hA1).2
  have h2 := (mem_powersetCard.mp hA2).2
  split_ifs
  · unfold dcfg; rw [h1, h2, hx]; ring
  · simp

/-- **`Γ_j^X ≈ OPX`** for `j` in the good range. -/
theorem Gamma_approxX (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp : ℕ) (hM : 2 ≤ M) (κ j : Fin n)
    (X : Finset (Fin n))
    (hκM : M + 1 ≤ κ.val) (hκj : κ.val + M + 1 ≤ j.val)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp) :
    |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)) / Fintype.card (Fin n ≃ G)
      - OPX G κ X R| ≤ GErr n R M + GEnd n M j := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hκj' : κ < j := by rw [Fin.lt_def]; omega
  have hGE := Gamma_expandX (G := G) e κ j hκj' X R
  have hTB := trunc_boundX (G := G) e hn0 (Lp := Lp) κ j (by omega) hκj' X (R + 1) h7
    (by have := hn; nlinarith) (by push_cast; linarith)
  set S := (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSumX (G := G) κ j X a) / Fintype.card (Fin n ≃ G) with hS
  have h1 : |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)) / Fintype.card (Fin n ≃ G) - S|
      ≤ ((R + 1 : ℕ) + 1 : ℝ) ^ 2 * (64 * (n : ℝ) ^ 3 * (8 ^ ((R + 1 + 1) / 2) / ((R + 1 + 1) / 2).factorial)) := by
    rw [hS, ← sub_div, abs_div, abs_of_pos hc]
    rw [div_le_iff₀ hc]
    have := (div_le_iff₀ hc).mp hTB
    push_cast at this ⊢
    linarith
  set gE := 2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4)))) with hgE
  have hgE0 : 0 ≤ gE := by positivity
  set β : Fin n := ⟨κ.val - 1, by omega⟩
  set j' : Fin n := ⟨j.val - 1, by omega⟩
  have hpt : ∀ A1 ∈ (before κ).powerset, ∀ A2 ∈ X.powerset,
      |(if A1.card + A2.card ≤ R then
          (if straddles κ j A2 then (-1 : ℝ) ^ (A1.card + A2.card) * dcfg G κ j A1 A2 else 0) else 0)
        - (if A1.card + A2.card ≤ R ∧ κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
            then (-1 : ℝ) ^ (A1.card + A2.card) * Pcoll G (A1 ∪ A2) else 0)|
      ≤ gE * (if A1.card + A2.card ≤ R then (1 : ℝ) else 0)
        + (if A1.card + A2.card ≤ R then Gleft β κ j' j M (A1 ∪ A2) else 0) := by
    intro A1 hA1 A2 _
    have hA1b := mem_powerset.mp hA1
    by_cases ha : A1.card + A2.card ≤ R
    · rw [if_pos ha, if_pos ha, if_pos ha, mul_one]
      have hsgn : |(-1 : ℝ) ^ (A1.card + A2.card)| = 1 := by simp
      by_cases hO : (A1 ∩ A2).Nonempty ∧ κ ∈ A2
      · obtain ⟨⟨s, hs⟩, hκ2⟩ := hO
        rw [mem_inter] at hs
        have hsκ : s < κ := by have := hA1b hs.1; unfold before at this; simpa using this
        have hstr : straddles κ j A2 := by
          refine ⟨⟨κ, mem_inter.mpr ⟨hκ2, ?_⟩⟩, ⟨s, mem_sdiff.mpr ⟨hs.2, ?_⟩⟩⟩
          · simp [win, hκj']
          · simp only [win, mem_filter, mem_univ, true_and, not_and, not_lt]
            intro h; exact absurd h (not_le.mpr hsκ)
        rw [if_pos hstr, if_pos ⟨ha, hκ2, ⟨s, mem_inter.mpr hs⟩⟩, dcfg, dO_eq κ j hκj' A1 A2 hA1b
          ⟨s, mem_inter.mpr hs⟩ hκ2, sub_self, abs_zero]
        linarith [Gleft_nonneg β κ j' j M (A1 ∪ A2)]
      · have hz : (if A1.card + A2.card ≤ R ∧ κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
            then (-1 : ℝ) ^ (A1.card + A2.card) * Pcoll G (A1 ∪ A2) else 0) = 0 :=
          if_neg (fun h => hO ⟨h.2.2, h.2.1⟩)
        rw [hz, sub_zero]
        by_cases hstr : straddles κ j A2
        · rw [if_pos hstr, abs_mul, hsgn, one_mul]
          have hA2 : A2.Nonempty := hstr.1.mono inter_subset_left
          exact nonO_bound e hn0 M R Lp hM κ j hκM hκj (le_trans (by omega) hsm)
            (by nlinarith) (by
              have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
              nlinarith) A1 A2 hA1b hA2 ha hO
        · rw [if_neg hstr, abs_zero]; linarith [Gleft_nonneg β κ j' j M (A1 ∪ A2)]
    · rw [if_neg ha, if_neg ha, if_neg (fun h => ha h.1), if_neg ha]; simp
  have c1 : ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
      (if A1.card + A2.card ≤ R then (1 : ℝ) else 0) ≤ (R + 1) * (4 * ((n : ℝ) + 1)) ^ R :=
    (sum_pairs_monoX (before κ) X (fun A1 A2 => if A1.card + A2.card ≤ R then (1 : ℝ) else 0)
      (fun A1 A2 => by split_ifs <;> norm_num)).trans (count_pairs_le κ R)
  have c2 : ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ X.powerset,
      (if A1.card + A2.card ≤ R then Gleft β κ j' j M (A1 ∪ A2) else 0)
      ≤ 2 ^ 20 * Real.exp 8 * ((M : ℝ) ^ 2 + 1) / n
        + (if n < j.val + M + 1 then 2 ^ 10 * Real.exp 8 * M else 0) :=
    (sum_pairs_monoX (before κ) X (fun A1 A2 => if A1.card + A2.card ≤ R then Gleft β κ j' j M (A1 ∪ A2) else 0)
      (fun A1 A2 => by split_ifs; exact Gleft_nonneg _ _ _ _ _ _; exact le_rfl)).trans
      ((sum_pairs_le (before κ) R (Gleft β κ j' j M) (Gleft_nonneg β κ j' j M)).trans
        (leftover_total hn0 β κ j' j M R))
  have h2 : |S - OPX G κ X R| ≤ gE * ((R + 1) * (4 * ((n : ℝ) + 1)) ^ R)
      + 2 ^ 20 * Real.exp 8 * ((M : ℝ) ^ 2 + 1) / n + GEnd n M j := by
    rw [hS, strad_as_pairsX, OPX, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun A1 _ => abs_sum_le_sum_abs _ _)).trans ?_
    refine (sum_le_sum (fun A1 hA1 => sum_le_sum (fun A2 hA2 => hpt A1 hA1 A2 hA2))).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    have := mul_le_mul_of_nonneg_left c1 hgE0
    unfold GEnd
    linarith
  unfold GErr
  have h3 := abs_sub_le ((∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (ZcX (σ : Fin n → G) X
        - ZcX (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) X)) / Fintype.card (Fin n ≃ G)) S (OPX G κ X R)
  have e : gE * ((R + 1) * (4 * ((n : ℝ) + 1)) ^ R) = (R + 1) * (4 * ((n : ℝ) + 1)) ^ R * gE := by ring
  linarith

end CLT
end LevConjecture
