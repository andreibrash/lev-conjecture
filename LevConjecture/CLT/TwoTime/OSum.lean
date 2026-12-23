import LevConjecture.CLT.TwoTime.OClass

/-!
# Two-time estimate, part 23: the O-class sum

`OP κ R`, the truncated signed sum of O-class collision probabilities, equals `n · oSum κ (1/n)` up to
`osum_err` (`OP_approx`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem sum_pairs_gen (X : Finset (Fin n)) (P : Finset (Fin n) → Finset (Fin n) → Prop)
    [∀ A B, Decidable (P A B)] (g : Finset (Fin n) → ℝ) (hg : ∀ U, 0 ≤ g U) :
    ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset, (if P A1 A2 then g (A1 ∪ A2) else 0)
      ≤ ∑ U ∈ (univ : Finset (Fin n)).powerset, (4 : ℝ) ^ U.card * g U := by
  rw [← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2)
    (t := (univ : Finset (Fin n)).powerset) (fun p _ => mem_powerset.mpr (subset_univ _))]
  refine sum_le_sum (fun U _ => ?_)
  calc ∑ p ∈ (X.powerset ×ˢ (univ : Finset (Fin n)).powerset).filter (fun p => p.1 ∪ p.2 = U),
        (if P p.1 p.2 then g (p.1 ∪ p.2) else 0)
      ≤ ∑ _p ∈ (X.powerset ×ˢ (univ : Finset (Fin n)).powerset).filter (fun p => p.1 ∪ p.2 = U), g U := by
        refine sum_le_sum (fun p hp => ?_)
        rw [mem_filter] at hp
        split_ifs
        · rw [hp.2]
        · exact hg U
    _ = ((X.powerset ×ˢ (univ : Finset (Fin n)).powerset).filter (fun p => p.1 ∪ p.2 = U)).card * g U := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ U.card * g U := by
        apply mul_le_mul_of_nonneg_right _ (hg U)
        have hsub : (X.powerset ×ˢ (univ : Finset (Fin n)).powerset).filter (fun p => p.1 ∪ p.2 = U)
            ⊆ U.powerset ×ˢ U.powerset := by
          intro p hp
          rw [mem_filter] at hp
          rw [mem_product, mem_powerset, mem_powerset]
          exact ⟨hp.2 ▸ subset_union_left, hp.2 ▸ subset_union_right⟩
        have := card_le_card hsub
        rw [card_product, card_powerset] at this
        have h4 : (2 : ℕ) ^ U.card * 2 ^ U.card = 4 ^ U.card := by rw [← mul_pow]; norm_num
        rw [h4] at this
        exact_mod_cast this

/-- Sums over sets grouped by size. -/
theorem sum_by_card (F : ℕ → ℝ) :
    ∑ U ∈ (univ : Finset (Fin n)).powerset, F U.card = ∑ u ∈ range (n + 1), (n.choose u : ℝ) * F u := by
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun U _ => by rw [mem_range]; have := card_le_univ U; simp at this; omega)]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← powersetCard_eq_filter]
  have : ∀ U ∈ (univ : Finset (Fin n)).powersetCard u, F U.card = F u := fun U hU => by
    rw [(mem_powersetCard.mp hU).2]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_TO2 (κ : Fin n) (L : ℕ) : (TO2 κ L).card ≤ 3 * L := by
  unfold TO2
  refine (card_filter_le _ _).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
  have h1 : (univ.filter (fun x : Fin n => x ≠ κ ∧ Close L κ x)).card ≤ 2 * L :=
    (card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hx).2.2.2),
      ((mem_filter.mp hx).2.2.1)⟩)).trans (card_close L κ)
  have h2 := card_Rbot (n := n) L
  omega

theorem card_TO3 (κ : Fin n) (L : ℕ) : (TO3 κ L).card ≤ 2 * L * n := by
  unfold TO3
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  have := card_close_prod L (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at this
  exact (card_le_card (fun p hp => by
    rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩)).trans this

/-- Spread part of the O-class error. -/
theorem sum_spread_part (R L : ℕ) :
    ∑ U ∈ (univ : Finset (Fin n)).powerset,
      (if U.card ≤ R then (4 : ℝ) ^ U.card * (((n : ℝ) + 1) ^ U.card * Real.exp (-(L : ℝ) / 2)) else 0)
      ≤ (R + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2)) := by
  rw [sum_by_card (fun u => if u ≤ R then (4 : ℝ) ^ u * (((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2)) else 0)]
  have hb : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ∑ u ∈ range (n + 1), (n.choose u : ℝ) *
        (if u ≤ R then (4 : ℝ) ^ u * (((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2)) else 0)
      ≤ ∑ u ∈ range (R + 1), ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2)) := by
        rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun u => u ≤ R)]
        have h0 : ∑ u ∈ (range (n + 1)).filter (fun u => ¬ u ≤ R), (n.choose u : ℝ) *
            (if u ≤ R then (4 : ℝ) ^ u * (((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2)) else 0) = 0 :=
          sum_eq_zero (fun u hu => by rw [if_neg (mem_filter.mp hu).2, mul_zero])
        rw [h0, add_zero]
        refine (sum_le_sum (fun u hu => ?_)).trans (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
          (fun _ _ _ => by positivity))
        · rw [mem_filter] at hu
          rw [if_pos hu.2]
          have hc : (n.choose u : ℝ) ≤ ((n : ℝ) + 1) ^ u := by
            have : n.choose u ≤ (n + 1) ^ u :=
              (Nat.choose_le_pow n u).trans (Nat.pow_le_pow_left (by omega) u)
            exact_mod_cast this
          calc (n.choose u : ℝ) * ((4 : ℝ) ^ u * (((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2)))
              ≤ ((n : ℝ) + 1) ^ u * ((4 : ℝ) ^ u * (((n : ℝ) + 1) ^ u * Real.exp (-(L : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = (4 * ((n : ℝ) + 1) ^ 2) ^ u * Real.exp (-(L : ℝ) / 2) := by
                rw [mul_pow, ← pow_mul, mul_comm 2 u, pow_mul]; ring
            _ ≤ (4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hu.2) (by positivity)
        · rw [mem_filter, mem_range] at hu; rw [mem_range]; omega
    _ = (R + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem four_pow_div_fact_anti (u0 : ℕ) (h4 : 4 ≤ u0) :
    ∀ u, u0 ≤ u → (4 : ℝ) ^ u / (u - 1).factorial ≤ 4 ^ u0 / (u0 - 1).factorial := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    refine le_trans ?_ ih
    have hu1 : u + 1 - 1 = (u - 1) + 1 := by omega
    rw [hu1, pow_succ, Nat.factorial_succ]
    have hf : (0 : ℝ) < (u - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    push_cast
    rw [div_le_div_iff₀ (by positivity) hf]
    have h4u : (4 : ℝ) ≤ ((u - 1 : ℕ) : ℝ) + 1 := by
      have : 4 ≤ u := h4.trans hu
      have : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; have : (4 : ℝ) ≤ u := by exact_mod_cast (h4.trans hu)
      linarith
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right h4u hf.le

/-- Tail part (truncation) of the O-class sum. -/
theorem sum_tail_part (hn0 : 0 < n) (κ : Fin n) (R0 : ℕ) (h4 : 4 ≤ R0) :
    ∑ U ∈ (univ : Finset (Fin n)).powerset,
      (if κ ∈ U ∧ R0 ≤ U.card then (4 : ℝ) ^ U.card * ((n : ℝ) / (n : ℝ) ^ U.card) else 0)
      ≤ ((n : ℝ) + 1) * (4 ^ R0 / (R0 - 1).factorial) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun U _ => by rw [mem_range]; have := card_le_univ U; simp at this; omega)]
  have hlev : ∀ u ∈ range (n + 1),
      ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card = u),
        (if κ ∈ U ∧ R0 ≤ U.card then (4 : ℝ) ^ U.card * ((n : ℝ) / (n : ℝ) ^ U.card) else 0)
      ≤ 4 ^ R0 / (R0 - 1).factorial := by
    intro u _
    rw [← powersetCard_eq_filter]
    by_cases hu : R0 ≤ u
    · have hval : ∀ U ∈ (univ : Finset (Fin n)).powersetCard u,
          (if κ ∈ U ∧ R0 ≤ U.card then (4 : ℝ) ^ U.card * ((n : ℝ) / (n : ℝ) ^ U.card) else 0)
          = (4 : ℝ) ^ u * ((n : ℝ) / (n : ℝ) ^ u) * (if {κ} ⊆ U then 1 else 0) := by
        intro U hU
        rw [(mem_powersetCard.mp hU).2]
        by_cases hk : κ ∈ U
        · rw [if_pos ⟨hk, hu⟩, if_pos (singleton_subset_iff.mpr hk), mul_one]
        · rw [if_neg (fun h => hk h.1), if_neg (fun h => hk (singleton_subset_iff.mp h)), mul_zero]
      rw [sum_congr rfl hval, ← mul_sum, sum_boole]
      have hc := card_supset ({κ} : Finset (Fin n)) u
      rw [card_singleton, if_pos (by omega)] at hc
      have hcR : ((((univ : Finset (Fin n)).powersetCard u).filter (fun U => {κ} ⊆ U)).card : ℝ)
          ≤ (n : ℝ) ^ (u - 1) / (u - 1).factorial :=
        (Nat.cast_le.mpr hc).trans (Nat.choose_le_pow_div _ _)
      calc (4 : ℝ) ^ u * ((n : ℝ) / (n : ℝ) ^ u)
            * ((((univ : Finset (Fin n)).powersetCard u).filter (fun U => {κ} ⊆ U)).card : ℝ)
          ≤ (4 : ℝ) ^ u * ((n : ℝ) / (n : ℝ) ^ u) * ((n : ℝ) ^ (u - 1) / (u - 1).factorial) :=
            mul_le_mul_of_nonneg_left hcR (by positivity)
        _ = (4 : ℝ) ^ u / (u - 1).factorial := by
            have : (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [this]; field_simp
        _ ≤ 4 ^ R0 / (R0 - 1).factorial := four_pow_div_fact_anti R0 h4 u hu
    · have : ∀ U ∈ (univ : Finset (Fin n)).powersetCard u,
          (if κ ∈ U ∧ R0 ≤ U.card then (4 : ℝ) ^ U.card * ((n : ℝ) / (n : ℝ) ^ U.card) else 0) = 0 := by
        intro U hU; rw [(mem_powersetCard.mp hU).2, if_neg (fun h => hu h.2)]
      rw [sum_congr rfl this, sum_const_zero]; positivity
  refine (sum_le_sum hlev).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl

/-- Truncated signed O-class sum of collision probabilities. -/
noncomputable def OP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (κ : Fin n) (R : ℕ) : ℝ :=
  ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
    (if A1.card + A2.card ≤ R ∧ κ ∈ A2 ∧ (A1 ∩ A2).Nonempty
      then (-1 : ℝ) ^ (A1.card + A2.card) * Pcoll G (A1 ∪ A2) else 0)

/-- The O-class error. -/
noncomputable def oErr (n R L : ℕ) : ℝ :=
  (R + 1) * ((4 * ((n : ℝ) + 1) ^ 2) ^ R * Real.exp (-(L : ℝ) / 2))
    + 2 ^ 12 * L * Real.exp 8 / n + ((n : ℝ) + 1) * (4 ^ (R / 2 + 1) / (R / 2).factorial)

theorem OP_approx (e : Fin n ≃ G) (hn0 : 0 < n) (κ : Fin n) (L R Lp : ℕ) (hκL : L ≤ κ.val) (hR : 6 ≤ R)
    (hn : 4 * (R * (Lp + 1)) ≤ n) (hLp : 6 * (R : ℝ) * Real.log (n + 1) ≤ Lp) :
    |OP G κ R - n * oSum κ (1 / n)| ≤ oErr n R L := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set R0 := R / 2 + 1 with hR0
  have hκb : κ ∉ before κ := by simp [before]
  -- the error functions on unions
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
  -- n · oSum as a pair sum
  have hO : (n : ℝ) * oSum κ (1 / n) = ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
      (if κ ∈ A2 ∧ (A1 ∩ A2).Nonempty then (-1 : ℝ) ^ (A1.card + A2.card) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2).card)
        else 0) := by
    unfold oSum
    rw [mul_sum]
    refine sum_congr rfl (fun A1 _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun A2 _ => ?_)
    split_ifs
    · rw [one_div_pow]; field_simp
    · ring
  -- pointwise bound
  have hpt : ∀ A1 ∈ (before κ).powerset, ∀ A2 ∈ (univ : Finset (Fin n)).powerset,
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
  have hpairs := sum_pairs_gen (before κ) (fun _ _ => True) (fun U => E1 U + E2 U)
    (fun U => add_nonneg (hE1n U) (hE2n U))
  -- unions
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
  unfold OP
  rw [hO, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun A1 _ => abs_sum_le_sum_abs _ _)).trans ?_
  refine hsumpt.trans (hpairs.trans ?_)
  simp only [mul_add, sum_add_distrib]
  unfold oErr
  rw [show R0 - 1 = R / 2 by omega] at hU2
  linarith

end CLT
end LevConjecture
