import LevConjecture.CLT.TwoTime.OSum

/-!
# Two-time estimate, part 24: assembling `Γ_j`

`nonO_bound`: every straddling non-O configuration has `|d| ≤ goodErr + Gleft(A1 ∪ A2)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Normalized straddle term of a configuration. -/
noncomputable def dcfg (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (κ j : Fin n)
    (A1 A2 : Finset (Fin n)) : ℝ :=
  (∑ σ : Fin n ≃ G, (Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
      - Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2))
    / Fintype.card (Fin n ≃ G)

theorem nonO_bound (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp : ℕ) (hM : 2 ≤ M) (κ j : Fin n)
    (hκM : M + 1 ≤ κ.val) (hκj : κ.val + M + 1 ≤ j.val)
    (hsm : 4 * ((R + 3) * M) ≤ n)
    (hn : 4 * ((R + 4) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 4) * Real.log (n + 1) ≤ Lp)
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty) (hR : A1.card + A2.card ≤ R)
    (hnotO : ¬ ((A1 ∩ A2).Nonempty ∧ κ ∈ A2)) :
    |dcfg G κ j A1 A2| ≤ 2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4))))
      + Gleft ⟨κ.val - 1, by omega⟩ κ ⟨j.val - 1, by omega⟩ j M (A1 ∪ A2) := by
  classical
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  set β : Fin n := ⟨κ.val - 1, by omega⟩ with hβdef
  set j' : Fin n := ⟨j.val - 1, by omega⟩ with hj'def
  set K := A1 ∪ A2 ∪ {β, κ, j', j} with hKdef
  have hKpos : 0 < K.card := card_pos.mpr ⟨κ, by simp [hKdef]⟩
  set a := K.card - 1 with ha
  have hK : K.card = a + 1 := by omega
  have hKu : K.card ≤ (A1 ∪ A2).card + 4 := by
    calc K.card ≤ (A1 ∪ A2).card + ({β, κ, j', j} : Finset (Fin n)).card := card_union_le _ _
      _ ≤ (A1 ∪ A2).card + 4 := by
          have : ({β, κ, j', j} : Finset (Fin n)).card ≤ 4 := by
            refine (card_insert_le _ _).trans ?_
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            simp
          omega
  have haR : a ≤ R + 3 := by have := card_union_le A1 A2; omega
  have hκj' : κ < j := by rw [Fin.lt_def]; omega
  have hd : dcfg G κ j A1 A2
      = ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
          / Fintype.card (Fin n ≃ G)
        - ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
          / Fintype.card (Fin n ≃ G) := by
    unfold dcfg
    rw [strad_term_eq κ j (by omega) hκj' A1 A2 hA1 (nonempty_iff_ne_empty.mp hA2) K hK
      (fun x hx => by simp [hKdef, hx]) (fun x hx => by simp [hKdef, hx]) (show β ∈ K by simp [hKdef])
      (by simp [hKdef]) (show j' ∈ K by simp [hKdef]) (by simp [hKdef]), sub_div]
  have hGl := Gleft_nonneg β κ j' j M (A1 ∪ A2)
  have hge : (2 : ℝ) * ((n : ℝ) ^ a * (((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4))))
      ≤ 2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4)))) := by
    have h1 : (n : ℝ) ^ a ≤ (n : ℝ) ^ (R + 3) := pow_le_pow_right₀ hnR haR
    have h2 : ((n : ℝ) + 1) ^ (a + 1) ≤ ((n : ℝ) + 1) ^ (R + 4) := pow_le_pow_right₀ (by linarith) (by omega)
    have : (n : ℝ) ^ a * (((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)))
        ≤ (n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4))) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity) (by positivity)
    linarith
  have hgood0 : (0 : ℝ) ≤ 2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4)))) := by
    positivity
  rw [hd]
  by_cases H : M ≤ typeOf (Llab (k := a) K) 0 ∧
      ((Disjoint A1 A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          (elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) (l.val + 1) ∈ A1
            ↔ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ∈ A1))
      ∨ (κ ∉ A2 ∧ j ∉ A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ κ
            ∧ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ j))
  · have := good_diff (G := G) e hn0 M hM β κ j' j (by simp [hβdef]; omega) (by simp [hj'def]; omega)
      (by rw [Fin.lt_def]; simp [hj'def]; omega) A1 A2 hA1 hA2 K hKdef hK H.1
      (le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M (by omega))) hsm) H.2
    linarith
  · have hlp := lp_mono (n := n) (b := a + 1) (c := R + 4) (Lp := Lp) (by omega) hn (by push_cast; linarith)
    have := leftover_le (G := G) e hn0 M hM β κ j' j (by simp [hβdef]; omega) (by simp [hj'def]; omega)
      hκM hκj A1 A2 hA1 hA2 K hKdef hK hlp.1 (by push_cast at hlp ⊢; linarith [hlp.2]) hnotO H
    linarith

/-- The truncated signed straddle sum as a sum over all pairs. -/
theorem strad_as_pairs (κ j : Fin n) (R : ℕ) :
    (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSum (G := G) κ j a) / Fintype.card (Fin n ≃ G)
      = ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
          (if A1.card + A2.card ≤ R then
            (if straddles κ j A2 then (-1 : ℝ) ^ (A1.card + A2.card) * dcfg G κ j A1 A2 else 0) else 0) := by
  rw [← sum_sizes_eq (before κ) R (fun A1 A2 =>
    if straddles κ j A2 then (-1 : ℝ) ^ (A1.card + A2.card) * dcfg G κ j A1 A2 else 0), sum_div]
  refine sum_congr rfl (fun a _ => ?_)
  unfold stradSum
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

theorem count_pairs_le (κ : Fin n) (R : ℕ) :
    ∑ A1 ∈ (before κ).powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
      (if A1.card + A2.card ≤ R then (1 : ℝ) else 0) ≤ (R + 1) * (4 * ((n : ℝ) + 1)) ^ R := by
  have h := sum_pairs_le (before κ) R (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  refine h.trans ?_
  rw [sum_by_card (fun u => if u ≤ R then (4 : ℝ) ^ u * 1 else 0)]
  have hb : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ∑ u ∈ range (n + 1), (n.choose u : ℝ) * (if u ≤ R then (4 : ℝ) ^ u * 1 else 0)
      ≤ ∑ u ∈ range (R + 1), (4 * ((n : ℝ) + 1)) ^ R := by
        rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun u => u ≤ R)]
        have h0 : ∑ u ∈ (range (n + 1)).filter (fun u => ¬ u ≤ R),
            (n.choose u : ℝ) * (if u ≤ R then (4 : ℝ) ^ u * 1 else 0) = 0 :=
          sum_eq_zero (fun u hu => by rw [if_neg (mem_filter.mp hu).2, mul_zero])
        rw [h0, add_zero]
        refine (sum_le_sum (fun u hu => ?_)).trans (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
          (fun _ _ _ => by positivity))
        · rw [mem_filter] at hu
          rw [if_pos hu.2, mul_one]
          have hc : (n.choose u : ℝ) ≤ ((n : ℝ) + 1) ^ u := by
            have : n.choose u ≤ (n + 1) ^ u := (Nat.choose_le_pow n u).trans (Nat.pow_le_pow_left (by omega) u)
            exact_mod_cast this
          calc (n.choose u : ℝ) * 4 ^ u ≤ ((n : ℝ) + 1) ^ u * 4 ^ u := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = (4 * ((n : ℝ) + 1)) ^ u := by rw [mul_pow]; ring
            _ ≤ (4 * ((n : ℝ) + 1)) ^ R := pow_le_pow_right₀ hb hu.2
        · rw [mem_filter, mem_range] at hu; rw [mem_range]; omega
    _ = (R + 1) * (4 * ((n : ℝ) + 1)) ^ R := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Error in `Γ_j ≈ OP`. -/
noncomputable def GErr (n R M : ℕ) : ℝ :=
  ((R + 1 : ℕ) + 1 : ℝ) ^ 2 * (64 * (n : ℝ) ^ 3 * (8 ^ ((R + 1 + 1) / 2) / ((R + 1 + 1) / 2).factorial))
    + (R + 1) * (4 * ((n : ℝ) + 1)) ^ R
        * (2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4)))))
    + 2 ^ 20 * Real.exp 8 * ((M : ℝ) ^ 2 + 1) / n

/-- Extra error for `j` near the end of the time range. -/
noncomputable def GEnd (n M : ℕ) (j : Fin n) : ℝ := if n < j.val + M + 1 then 2 ^ 10 * Real.exp 8 * M else 0

/-- **`Γ_j ≈ OP`** for `j` in the good range. -/
theorem Gamma_approx (e : Fin n ≃ G) (hn0 : 0 < n) (M R Lp : ℕ) (hM : 2 ≤ M) (κ j : Fin n)
    (hκM : M + 1 ≤ κ.val) (hκj : κ.val + M + 1 ≤ j.val)
    (hsm : 4 * ((R + 3) * M) ≤ n) (h7 : 7 ≤ (R + 1 + 1) / 2)
    (hn : 4 * ((R + 7) * (Lp + 1)) ≤ n) (hLp : 6 * ((R : ℝ) + 7) * Real.log (n + 1) ≤ Lp) :
    |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))) / Fintype.card (Fin n ≃ G)
      - OP G κ R| ≤ GErr n R M + GEnd n M j := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hκj' : κ < j := by rw [Fin.lt_def]; omega
  -- truncation
  have hGE := Gamma_expand (G := G) e κ j hκj' R
  have hTB := trunc_bound (G := G) e hn0 (Lp := Lp) κ j (by omega) hκj' (R + 1) h7
    (by have := hn; nlinarith) (by push_cast; linarith)
  set S := (∑ a ∈ range (R + 1), (-1 : ℝ) ^ a * stradSum (G := G) κ j a) / Fintype.card (Fin n ≃ G) with hS
  have h1 : |(∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))) / Fintype.card (Fin n ≃ G) - S|
      ≤ ((R + 1 : ℕ) + 1 : ℝ) ^ 2 * (64 * (n : ℝ) ^ 3 * (8 ^ ((R + 1 + 1) / 2) / ((R + 1 + 1) / 2).factorial)) := by
    rw [hS, ← sub_div, abs_div, abs_of_pos hc]
    rw [div_le_iff₀ hc]
    have := (div_le_iff₀ hc).mp hTB
    push_cast at this ⊢
    linarith
  -- comparison with OP
  set gE := 2 * ((n : ℝ) ^ (R + 3) * (((n : ℝ) + 1) ^ (R + 4) * Real.exp (-((M : ℝ) / 4)))) with hgE
  have hgE0 : 0 ≤ gE := by positivity
  set β : Fin n := ⟨κ.val - 1, by omega⟩
  set j' : Fin n := ⟨j.val - 1, by omega⟩
  have hpt : ∀ A1 ∈ (before κ).powerset, ∀ A2 ∈ (univ : Finset (Fin n)).powerset,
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
  have h2 : |S - OP G κ R| ≤ gE * ((R + 1) * (4 * ((n : ℝ) + 1)) ^ R) + 2 ^ 20 * Real.exp 8 * ((M : ℝ) ^ 2 + 1) / n
      + GEnd n M j := by
    rw [hS, strad_as_pairs, OP, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun A1 _ => abs_sum_le_sum_abs _ _)).trans ?_
    refine (sum_le_sum (fun A1 hA1 => sum_le_sum (fun A2 hA2 => hpt A1 hA1 A2 hA2))).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    have c1 := count_pairs_le κ R (n := n)
    have c2 := (sum_pairs_le (before κ) R (Gleft β κ j' j M) (Gleft_nonneg β κ j' j M)).trans
      (leftover_total hn0 β κ j' j M R)
    have := mul_le_mul_of_nonneg_left c1 hgE0
    unfold GEnd
    linarith
  unfold GErr
  have h3 := abs_sub_le ((∑ σ : Fin n ≃ G, xi (σ : Fin n → G) (κ.val + 1) * (Zc (σ : Fin n → G)
        - Zc (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G))) / Fintype.card (Fin n ≃ G)) S (OP G κ R)
  have e : gE * ((R + 1) * (4 * ((n : ℝ) + 1)) ^ R) = (R + 1) * (4 * ((n : ℝ) + 1)) ^ R * gE := by ring
  linarith

end CLT
end LevConjecture
