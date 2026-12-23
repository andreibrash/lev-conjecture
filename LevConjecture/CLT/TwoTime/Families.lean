import LevConjecture.CLT.TwoTime.GoodCfg

/-!
# Two-time estimate, part 17: counting configurations with prescribed points

* `card_supset`: at most `C(n, u − m)` sets of size `u` contain a given `m`-set.
* `sum_pattern`: sums over sets containing one of a family of `m`-point patterns.
* `sum_pairs_le`: sums over pairs `(A1, A2)` reduce to sums over unions, with a factor `4^|U|`.
* `pattern_numeric`: `∑_u C(n,u−m) c^u n^(e−u) ≤ n^(e−m) c^m e^c`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {n : ℕ}

theorem card_supset (t : Finset (Fin n)) (u : ℕ) :
    (((univ : Finset (Fin n)).powersetCard u).filter (fun U => t ⊆ U)).card
      ≤ if t.card ≤ u then n.choose (u - t.card) else 0 := by
  split_ifs with h
  · have hmaps : ∀ U ∈ ((univ : Finset (Fin n)).powersetCard u).filter (fun U => t ⊆ U),
        U \ t ∈ (univ : Finset (Fin n)).powersetCard (u - t.card) := by
      intro U hU
      rw [mem_filter, mem_powersetCard] at hU
      rw [mem_powersetCard]
      exact ⟨subset_univ _, by rw [card_sdiff_of_subset hU.2, hU.1.2]⟩
    have hinj : Set.InjOn (fun U : Finset (Fin n) => U \ t)
        (((univ : Finset (Fin n)).powersetCard u).filter (fun U => t ⊆ U)) := by
      intro U hU V hV h
      simp only [coe_filter, Set.mem_setOf_eq] at hU hV
      have e1 : U = (U \ t) ∪ t := (sdiff_union_of_subset hU.2).symm
      have e2 : V = (V \ t) ∪ t := (sdiff_union_of_subset hV.2).symm
      simp only at h
      rw [e1, e2, h]
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_powersetCard, card_univ, Fintype.card_fin] at this
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro U hU ht
    rw [mem_powersetCard] at hU
    exact h (hU.2 ▸ card_le_card ht)

/-- Sets of size `u` containing at least one pattern from a family of `m`-sets. -/
theorem card_pattern (T : Finset (Finset (Fin n))) (m u : ℕ) (hT : ∀ t ∈ T, t.card = m) :
    (((univ : Finset (Fin n)).powersetCard u).filter (fun U => ∃ t ∈ T, t ⊆ U)).card
      ≤ T.card * (if m ≤ u then n.choose (u - m) else 0) := by
  have hsub : ((univ : Finset (Fin n)).powersetCard u).filter (fun U => ∃ t ∈ T, t ⊆ U)
      ⊆ T.biUnion (fun t => ((univ : Finset (Fin n)).powersetCard u).filter (fun U => t ⊆ U)) := by
    intro U hU
    rw [mem_filter] at hU
    obtain ⟨t, ht, htU⟩ := hU.2
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hU.1, htU⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ t ∈ T, (((univ : Finset (Fin n)).powersetCard u).filter (fun U => t ⊆ U)).card
      ≤ ∑ _t ∈ T, (if m ≤ u then n.choose (u - m) else 0) := by
        refine sum_le_sum (fun t ht => ?_)
        have := card_supset t u
        rwa [hT t ht] at this
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Pairs `(A1, A2)` with `A1 ⊆ X` reduce to their unions, at most `4^|U|` pairs per union. -/
theorem sum_pairs_le (X : Finset (Fin n)) (R : ℕ) (g : Finset (Fin n) → ℝ) (hg : ∀ U, 0 ≤ g U) :
    ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
      (if A1.card + A2.card ≤ R then g (A1 ∪ A2) else 0)
      ≤ ∑ U ∈ (univ : Finset (Fin n)).powerset, (if U.card ≤ R then (4 : ℝ) ^ U.card * g U else 0) := by
  rw [← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2)
    (t := (univ : Finset (Fin n)).powerset) (fun p _ => mem_powerset.mpr (subset_univ _))]
  refine sum_le_sum (fun U _ => ?_)
  by_cases hU : U.card ≤ R
  · rw [if_pos hU]
    calc ∑ p ∈ (X.powerset ×ˢ (univ : Finset (Fin n)).powerset).filter (fun p => p.1 ∪ p.2 = U),
          (if p.1.card + p.2.card ≤ R then g (p.1 ∪ p.2) else 0)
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
  · rw [if_neg hU]
    refine sum_nonpos (fun p hp => ?_)
    rw [mem_filter] at hp
    rw [if_neg]
    intro h
    apply hU
    rw [← hp.2]
    exact (card_union_le _ _).trans h

theorem pattern_numeric (hn0 : 0 < n) (m e R : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ u ∈ range (R + 1), (if m ≤ u then (n.choose (u - m) : ℝ) else 0) * (c ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))
      ≤ (n : ℝ) ^ e / (n : ℝ) ^ m * (c ^ m * Real.exp c) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hterm : ∀ u ∈ range (R + 1), (if m ≤ u then (n.choose (u - m) : ℝ) else 0) * (c ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))
      ≤ (if m ≤ u then (n : ℝ) ^ e / (n : ℝ) ^ m * (c ^ m * (c ^ (u - m) / (u - m).factorial)) else 0) := by
    intro u _
    split_ifs with h
    · have hc1 : (n.choose (u - m) : ℝ) ≤ (n : ℝ) ^ (u - m) / (u - m).factorial := Nat.choose_le_pow_div _ _
      have hu : u = m + (u - m) := by omega
      calc (n.choose (u - m) : ℝ) * (c ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))
          ≤ ((n : ℝ) ^ (u - m) / (u - m).factorial) * (c ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u)) :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = (n : ℝ) ^ e / (n : ℝ) ^ m * (c ^ m * (c ^ (u - m) / (u - m).factorial)) := by
            rw [hu, pow_add, pow_add]
            simp only [Nat.add_sub_cancel_left]
            field_simp
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  have hcoef : (0 : ℝ) ≤ (n : ℝ) ^ e / (n : ℝ) ^ m * c ^ m := by positivity
  calc ∑ u ∈ (range (R + 1)).filter (fun u => m ≤ u),
        (n : ℝ) ^ e / (n : ℝ) ^ m * (c ^ m * (c ^ (u - m) / (u - m).factorial))
      = (n : ℝ) ^ e / (n : ℝ) ^ m * c ^ m * ∑ u ∈ (range (R + 1)).filter (fun u => m ≤ u),
          c ^ (u - m) / (u - m).factorial := by rw [mul_sum]; refine sum_congr rfl (fun u _ => by ring)
    _ ≤ (n : ℝ) ^ e / (n : ℝ) ^ m * c ^ m * Real.exp c := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        calc ∑ u ∈ (range (R + 1)).filter (fun u => m ≤ u), c ^ (u - m) / (u - m).factorial
            ≤ ∑ i ∈ range (R + 1), c ^ i / i.factorial := by
              have hinj : Set.InjOn (fun u => u - m) ((range (R + 1)).filter (fun u => m ≤ u)) := by
                intro u hu v hv h
                simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hu hv h
                omega
              rw [← sum_image (f := fun i => c ^ i / (i.factorial : ℝ)) hinj]
              apply sum_le_sum_of_subset_of_nonneg
              · intro i hi
                rw [mem_image] at hi
                obtain ⟨u, hu, rfl⟩ := hi
                rw [mem_filter, mem_range] at hu
                rw [mem_range]; omega
              · intro i _ _; positivity
          _ ≤ Real.exp c := Real.sum_le_exp_of_nonneg hc _
    _ = _ := by ring

/-- **Family bound at the level of unions.** -/
theorem sum_U_pattern (hn0 : 0 < n) (T : Finset (Finset (Fin n))) (m : ℕ) (hT : ∀ t ∈ T, t.card = m)
    (R e : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∑ U ∈ (univ : Finset (Fin n)).powerset,
      (if U.card ≤ R then (4 : ℝ) ^ U.card * (C ^ U.card * ((n : ℝ) ^ e / (n : ℝ) ^ U.card)
        * (if ∃ t ∈ T, t ⊆ U then 1 else 0)) else 0)
      ≤ T.card * ((n : ℝ) ^ e / (n : ℝ) ^ m * ((4 * C) ^ m * Real.exp (4 * C))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set F : Finset (Fin n) → ℝ := fun U => (if U.card ≤ R then (4 : ℝ) ^ U.card * (C ^ U.card *
      ((n : ℝ) ^ e / (n : ℝ) ^ U.card) * (if ∃ t ∈ T, t ⊆ U then 1 else 0)) else 0) with hF
  have hF0 : ∀ U, 0 ≤ F U := by intro U; simp only [hF]; split_ifs <;> positivity
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun U _ => by rw [mem_range]; have := card_le_univ U; simp at this; omega)]
  have hlev : ∀ u ∈ range (n + 1), ∑ U ∈ (univ : Finset (Fin n)).powerset.filter (fun U => U.card = u), F U
      ≤ if u ≤ R then T.card * ((if m ≤ u then (n.choose (u - m) : ℝ) else 0)
          * ((4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))) else 0 := by
    intro u _
    rw [← powersetCard_eq_filter]
    by_cases hu : u ≤ R
    · rw [if_pos hu]
      have hval : ∀ U ∈ (univ : Finset (Fin n)).powersetCard u, F U
          = (4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u) * (if ∃ t ∈ T, t ⊆ U then 1 else 0) := by
        intro U hU
        rw [mem_powersetCard] at hU
        simp only [hF, hU.2, if_pos hu, mul_pow]; ring
      rw [sum_congr rfl hval, ← mul_sum, sum_boole]
      have hcnt := card_pattern T m u hT
      have hcR : ((((univ : Finset (Fin n)).powersetCard u).filter (fun U => ∃ t ∈ T, t ⊆ U)).card : ℝ)
          ≤ T.card * (if m ≤ u then (n.choose (u - m) : ℝ) else 0) := by
        have : ((T.card * (if m ≤ u then n.choose (u - m) else 0) : ℕ) : ℝ)
            = T.card * (if m ≤ u then (n.choose (u - m) : ℝ) else 0) := by
          push_cast; split_ifs <;> simp
        rw [← this]; exact_mod_cast hcnt
      calc (4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u)
            * ((((univ : Finset (Fin n)).powersetCard u).filter (fun U => ∃ t ∈ T, t ⊆ U)).card : ℝ)
          ≤ (4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u) * (T.card * (if m ≤ u then (n.choose (u - m) : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left hcR (by positivity)
        _ = _ := by ring
    · rw [if_neg hu]
      refine sum_nonpos (fun U hU => ?_)
      rw [mem_powersetCard] at hU
      simp only [hF, hU.2, if_neg hu, le_refl]
  refine (sum_le_sum hlev).trans ?_
  have hnum := pattern_numeric hn0 m e R (4 * C) (by positivity)
  calc ∑ u ∈ range (n + 1), (if u ≤ R then T.card * ((if m ≤ u then (n.choose (u - m) : ℝ) else 0)
          * ((4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))) else 0)
      ≤ ∑ u ∈ range (R + 1), T.card * ((if m ≤ u then (n.choose (u - m) : ℝ) else 0)
          * ((4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u))) := by
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro u hu; rw [mem_filter, mem_range] at hu; rw [mem_range]; omega
        · intro u _ _; split_ifs <;> positivity
    _ = T.card * ∑ u ∈ range (R + 1), (if m ≤ u then (n.choose (u - m) : ℝ) else 0)
          * ((4 * C) ^ u * ((n : ℝ) ^ e / (n : ℝ) ^ u)) := by rw [mul_sum]
    _ ≤ T.card * ((n : ℝ) ^ e / (n : ℝ) ^ m * ((4 * C) ^ m * Real.exp (4 * C))) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)

end CLT
end LevConjecture
