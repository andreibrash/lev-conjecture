import LevConjecture.CLT.TwoTime.RepCount

/-!
# Two-time estimate, part 14: the truncation remainder

Combinatorial sums over configurations grouped by the overlap `|A1 ∩ A2|` (`sum_A2_le`), and the
resulting superpolynomially small bound on the Bonferroni remainder.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem card_A2_overlap (A1 : Finset (Fin n)) (q m : ℕ) :
    (((univ : Finset (Fin n)).powersetCard q).filter (fun A2 => (A1 ∩ A2).card = m)).card
      ≤ A1.card.choose m * n.choose (q - m) := by
  have hmaps : ∀ A2 ∈ ((univ : Finset (Fin n)).powersetCard q).filter (fun A2 => (A1 ∩ A2).card = m),
      (A1 ∩ A2, A2 \ A1) ∈ A1.powersetCard m ×ˢ (univ : Finset (Fin n)).powersetCard (q - m) := by
    intro A2 hA2
    rw [mem_filter, mem_powersetCard] at hA2
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hA2.2⟩, subset_univ _, ?_⟩
    show (A2 \ A1).card = q - m
    have h1 := card_sdiff_add_card_inter A2 A1
    have h2 : (A2 ∩ A1).card = (A1 ∩ A2).card := by rw [inter_comm]
    omega
  have hinj : Set.InjOn (fun A2 : Finset (Fin n) => (A1 ∩ A2, A2 \ A1))
      (((univ : Finset (Fin n)).powersetCard q).filter (fun A2 => (A1 ∩ A2).card = m)) := by
    intro A2 _ A2' _ h
    simp only [Prod.mk.injEq] at h
    have e1 : A2 = (A1 ∩ A2) ∪ (A2 \ A1) := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have e2 : A2' = (A1 ∩ A2') ∪ (A2' \ A1) := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [e1, e2, h.1, h.2]
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin] at this
  exact this

/-- Sum over `A2` of a function of `|A1 ∪ A2|`, grouped by the overlap. -/
theorem sum_A2_le (A1 : Finset (Fin n)) (q : ℕ) (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard q, g (A1 ∪ A2).card
      ≤ ∑ m ∈ range (q + 1), ((A1.card.choose m * n.choose (q - m) : ℕ) : ℝ) * g (A1.card + q - m) := by
  rw [← sum_fiberwise_of_maps_to (g := fun A2 => (A1 ∩ A2).card) (t := range (q + 1))]
  · refine sum_le_sum (fun m hm => ?_)
    have hval : ∀ A2 ∈ ((univ : Finset (Fin n)).powersetCard q).filter (fun A2 => (A1 ∩ A2).card = m),
        g (A1 ∪ A2).card = g (A1.card + q - m) := by
      intro A2 hA2
      rw [mem_filter, mem_powersetCard] at hA2
      congr 1
      have := card_union_add_card_inter A1 A2
      omega
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_A2_overlap A1 q m) (hg _)
  · intro A2 hA2
    rw [mem_powersetCard] at hA2
    rw [mem_range]
    have := card_le_card (inter_subset_right (s₁ := A1) (s₂ := A2))
    omega

theorem pow_ratio_mono (hn0 : 0 < n) (a N u c d : ℕ) (ha : a + 1 ≤ u + c) (hN : u ≤ N + d) :
    (2 : ℝ) ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ N) ≤ 2 ^ (u + c) * ((n : ℝ) ^ (1 + d) / (n : ℝ) ^ u) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) ha) _ (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ', ← pow_add]
  calc (n : ℝ) ^ (u + 1) ≤ (n : ℝ) ^ (1 + d + N) := pow_le_pow_right₀ hnR (by omega)
    _ = (n : ℝ) ^ (1 + d + N) := rfl

theorem lp_mono {Lp b c : ℕ} (hbc : b ≤ c) (hn : 4 * (c * (Lp + 1)) ≤ n)
    (hL : 6 * (c : ℝ) * Real.log (n + 1) ≤ Lp) :
    4 * (b * (Lp + 1)) ≤ n ∧ 6 * (b : ℝ) * Real.log (n + 1) ≤ Lp := by
  refine ⟨le_trans (by apply Nat.mul_le_mul_left; exact Nat.mul_le_mul_right _ hbc) hn, le_trans ?_ hL⟩
  have : (b : ℝ) ≤ c := by exact_mod_cast hbc
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  nlinarith

/-- Time event with nonempty `A2`. -/
theorem time_bound (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ : Fin n) (A1 A2 : Finset (Fin n))
    (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty)
    (hn : 4 * (((A1 ∪ A2).card + 5) * (Lp + 1)) ≤ n)
    (hL : 6 * (((A1 ∪ A2).card : ℝ) + 5) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ 2 ^ ((A1 ∪ A2).card + 1) * ((n : ℝ) ^ (1 + 1) / (n : ℝ) ^ (A1 ∪ A2).card) := by
  have hκ1 : κ ∉ A1 := by
    intro h; have := hA1 h; unfold before at this; simp at this
  obtain ⟨t2, ht2, ht2κ⟩ : ∃ t2 ∈ A2, κ ∈ A2 → t2 = κ := by
    by_cases h : κ ∈ A2
    · exact ⟨κ, h, fun _ => rfl⟩
    · obtain ⟨t, ht⟩ := hA2; exact ⟨t, ht, fun h' => absurd h' h⟩
  set a := (A1 ∪ A2 ∪ {κ}).card - 1
  have hpos : 0 < (A1 ∪ A2 ∪ {κ}).card := card_pos.mpr ⟨κ, by simp⟩
  have hK : (A1 ∪ A2 ∪ {κ}).card = a + 1 := by omega
  have hKu : (A1 ∪ A2 ∪ {κ}).card ≤ (A1 ∪ A2).card + 1 := by
    calc _ ≤ (A1 ∪ A2).card + ({κ} : Finset (Fin n)).card := card_union_le _ _
      _ = _ := by simp
  obtain ⟨hn', hL'⟩ := lp_mono (b := a + 1) (by omega) hn (by push_cast at hL ⊢; linarith)
  have h := prob_TC_le e hn0 (Lp := Lp) κ A1 A2 hκ1 t2 ht2 ht2κ hK hn' (by push_cast at hL' ⊢; linarith)
  refine h.trans (pow_ratio_mono hn0 a _ _ 1 1 (by omega) ?_)
  have : (A1 ∪ A2).card ≤ (A1 ∪ A2.erase t2).card + 1 := by
    have hsub : A1 ∪ A2 ⊆ insert t2 (A1 ∪ A2.erase t2) := by
      intro x hx
      rw [mem_insert, mem_union, mem_erase]
      rcases mem_union.mp hx with h | h
      · exact Or.inr (Or.inl h)
      · by_cases hxt : x = t2
        · exact Or.inl hxt
        · exact Or.inr (Or.inr ⟨hxt, h⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  omega

/-- Ghost event with nonempty `A2`. -/
theorem ghost_bound (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j)
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty)
    (hn : 4 * (((A1 ∪ A2).card + 5) * (Lp + 1)) ≤ n)
    (hL : 6 * (((A1 ∪ A2).card : ℝ) + 5) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ 2 ^ ((A1 ∪ A2).card + 4) * ((n : ℝ) ^ (1 + 2) / (n : ℝ) ^ (A1 ∪ A2).card) := by
  set β : Fin n := ⟨κ.val - 1, by omega⟩ with hβ
  set j' : Fin n := ⟨j.val - 1, by omega⟩ with hj'
  set A1' := A1.erase β with hA1'
  have hlt : ∀ x ∈ A1, x < κ := by
    intro x hx; have := hA1 hx; unfold before at this; simpa using this
  obtain ⟨t2, ht2, ht2c⟩ : ∃ t2 ∈ A2, t2 ∉ A1' ∨ A2 ⊆ A1' := by
    by_cases h : (A2 \ A1').Nonempty
    · obtain ⟨t, ht⟩ := h; exact ⟨t, (mem_sdiff.mp ht).1, Or.inl (mem_sdiff.mp ht).2⟩
    · obtain ⟨t, ht⟩ := hA2
      refine ⟨t, ht, Or.inr (fun x hx => ?_)⟩
      by_contra hx'
      exact h ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩
  have hnotA1' : ∀ x, (x = β ∨ x = κ ∨ x = j' ∨ x = j) → x ∉ A1' := by
    intro x hx hxA
    have hxA1 := (mem_erase.mp hxA)
    rcases hx with h | h | h | h
    · exact hxA1.1 h
    · exact absurd (hlt x hxA1.2) (by rw [h]; exact lt_irrefl _)
    · have h1 := Fin.lt_def.mp (hlt x hxA1.2)
      have h2 : x.val = j.val - 1 := by rw [h]
      have h3 := Fin.lt_def.mp hκj
      omega
    · have := hlt x hxA1.2; rw [h] at this; exact absurd (this.trans hκj) (lt_irrefl _)
  have hfour : ∀ x, (x = β ∨ x = κ ∨ x = j' ∨ x = j) → x ∉ A1' ∧ (x ∈ A2 → x = t2 ∨ t2 ∉ A1') := by
    intro x hx
    refine ⟨hnotA1' x hx, fun hxA2 => ?_⟩
    rcases ht2c with h | h
    · exact Or.inr h
    · exact absurd (h hxA2) (hnotA1' x hx)
  set a := (A1' ∪ A2 ∪ {β, κ, j', j}).card - 1
  have hpos : 0 < (A1' ∪ A2 ∪ {β, κ, j', j}).card := card_pos.mpr ⟨κ, by simp⟩
  have hK : (A1' ∪ A2 ∪ {β, κ, j', j}).card = a + 1 := by omega
  have hA1'sub : A1' ⊆ A1 := erase_subset _ _
  have hKu : (A1' ∪ A2 ∪ {β, κ, j', j}).card ≤ (A1 ∪ A2).card + 4 := by
    calc _ ≤ (A1' ∪ A2).card + ({β, κ, j', j} : Finset (Fin n)).card := card_union_le _ _
      _ ≤ (A1 ∪ A2).card + 4 := by
          have h1 : (A1' ∪ A2).card ≤ (A1 ∪ A2).card := card_le_card (union_subset_union hA1'sub subset_rfl)
          have h2 : ({β, κ, j', j} : Finset (Fin n)).card ≤ 4 := by
            refine (card_insert_le _ _).trans ?_
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            simp
          omega
  obtain ⟨hn', hL'⟩ := lp_mono (b := a + 1) (by omega) hn (by push_cast at hL ⊢; linarith)
  have h := prob_GC_le (G := G) e hn0 (Lp := Lp) κ j hκ hκj A1' A2 t2 ht2 hfour hK hn'
    (by push_cast at hL' ⊢; linarith)
  have hmono : univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)
      ⊆ univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1', psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2) := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨fun s hs => hσ.1 s (hA1'sub hs), hσ.2⟩
  have hc : ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1', psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hmono) (by positivity)
  refine hc.trans (h.trans (pow_ratio_mono hn0 a _ _ 4 2 (by omega) ?_))
  have hsub : A1 ∪ A2 ⊆ insert β (insert t2 (A1' ∪ A2.erase t2)) := by
    intro x hx
    rw [mem_insert, mem_insert, mem_union, mem_erase, mem_erase]
    by_cases hxb : x = β
    · exact Or.inl hxb
    · by_cases hxt : x = t2
      · exact Or.inr (Or.inl hxt)
      · rcases mem_union.mp hx with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨hxb, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hxt, h⟩))
  have := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))
  omega

theorem sum_Wt_self (κ : Fin n) (A1 A2 : Finset (Fin n)) (hA2 : A2.Nonempty) :
    ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
      = ((univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl (fun σ _ => ?_)
  unfold Wt
  rw [if_neg (nonempty_iff_ne_empty.mp hA2)]
  split_ifs <;> simp_all

theorem sum_Wt_self_empty (κ : Fin n) (A1 : Finset (Fin n)) :
    ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 ∅
      = n * ((univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) {κ})).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  unfold Wt
  have hC : Ccon (σ : Fin n → G) {κ} := by
    intro s hs t ht; rw [mem_singleton.mp hs, mem_singleton.mp ht]
  simp only [if_pos rfl]
  split_ifs <;> simp_all

theorem sum_WtG (κ j : Fin n) (A1 A2 : Finset (Fin n)) (hA2 : A2.Nonempty) :
    ∑ σ : Fin n ≃ G, WtG (σ : Fin n → G) κ j A1 A2
      = ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl (fun σ _ => ?_)
  unfold WtG
  rw [if_neg (nonempty_iff_ne_empty.mp hA2)]
  split_ifs <;> simp_all

theorem sum_WtG_empty (κ j : Fin n) (A1 : Finset (Fin n)) :
    ∑ σ : Fin n ≃ G, WtG (σ : Fin n → G) κ j A1 ∅
      = n * ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) {κ})).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  unfold WtG
  have hC : Ccon (σ : Fin n → G) {κ} := by
    intro s hs t ht; rw [mem_singleton.mp hs, mem_singleton.mp ht]
  simp only [if_pos rfl]
  split_ifs <;> simp_all

/-- The per-configuration bound function. -/
noncomputable def Bfun (n u : ℕ) : ℝ := 2 ^ (u + 6) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u)

/-- **Per-configuration bound** for the two Bonferroni remainder weights. -/
theorem cfg_pair_le (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j)
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ)
    (hn : 4 * (((A1 ∪ A2).card + 6) * (Lp + 1)) ≤ n)
    (hL : 6 * (((A1 ∪ A2).card : ℝ) + 6) * Real.log (n + 1) ≤ Lp) :
    (∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
      + ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2)
        / Fintype.card (Fin n ≃ G) ≤ Bfun n (A1 ∪ A2).card := by
  rw [sum_Wt_swap κ j hκj A1 A2 hA1, add_div]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  unfold Bfun
  set u := (A1 ∪ A2).card with hu
  by_cases hA2 : A2.Nonempty
  · obtain ⟨hn5, hL5⟩ := lp_mono (b := u + 5) (by omega) hn (by push_cast at hL ⊢; linarith)
    rw [sum_Wt_self κ A1 A2 hA2, sum_WtG κ j A1 A2 hA2]
    have h1 := time_bound (G := G) e hn0 κ A1 A2 hA1 hA2 hn5 (by push_cast at hL5 ⊢; linarith)
    have h2 := ghost_bound (G := G) e hn0 κ j hκ hκj A1 A2 hA1 hA2 hn5 (by push_cast at hL5 ⊢; linarith)
    rw [← hu] at h1 h2
    have hp : (0 : ℝ) < (n : ℝ) ^ u := by positivity
    have e1 : (2 : ℝ) ^ (u + 1) * ((n : ℝ) ^ (1 + 1) / (n : ℝ) ^ u)
        ≤ 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hnR (by omega)) hp.le
    have e2 : (2 : ℝ) ^ (u + 4) * ((n : ℝ) ^ (1 + 2) / (n : ℝ) ^ u)
        ≤ 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) le_rfl (by positivity) (by positivity)
    have e3 : (2 : ℝ) ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) + 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u)
        = 2 ^ (u + 6) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by ring
    linarith
  · have hA2e : A2 = ∅ := not_nonempty_iff_eq_empty.mp hA2
    subst hA2e
    rw [sum_Wt_self_empty κ A1, sum_WtG_empty κ j A1]
    have hu1 : (A1 ∪ {κ}).card = u + 1 := by
      rw [hu, union_empty]
      have hκ1 : κ ∉ A1 := by intro h; have := hA1 h; unfold before at this; simp at this
      rw [card_union_of_disjoint (disjoint_singleton_right.mpr hκ1), card_singleton]
    obtain ⟨hn6, hL6⟩ := lp_mono (b := u + 1 + 5) (by omega) hn (by push_cast at hL ⊢; linarith)
    rw [← hu1] at hn6 hL6
    have h1 := time_bound (G := G) e hn0 κ A1 {κ} hA1 (singleton_nonempty κ) hn6 (by push_cast at hL6 ⊢; linarith)
    have h2 := ghost_bound (G := G) e hn0 κ j hκ hκj A1 {κ} hA1 (singleton_nonempty κ) hn6
      (by push_cast at hL6 ⊢; linarith)
    rw [hu1] at h1 h2
    have hp : (0 : ℝ) < (n : ℝ) ^ u := by positivity
    have hn0R : (0 : ℝ) < n := by linarith
    have hc : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
    rw [mul_div_assoc, mul_div_assoc]
    have k1 : (n : ℝ) * ((2 : ℝ) ^ (u + 1 + 1) * ((n : ℝ) ^ (1 + 1) / (n : ℝ) ^ (u + 1)))
        ≤ 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by
      rw [pow_succ (n : ℝ) u]
      have : (n : ℝ) * ((2 : ℝ) ^ (u + 1 + 1) * ((n : ℝ) ^ (1 + 1) / ((n : ℝ) ^ u * n)))
          = 2 ^ (u + 2) * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) := by
        field_simp
      rw [this]
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) _ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hnR (by omega)) hp.le
    have k2 : (n : ℝ) * ((2 : ℝ) ^ (u + 1 + 4) * ((n : ℝ) ^ (1 + 2) / (n : ℝ) ^ (u + 1)))
        ≤ 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by
      rw [pow_succ (n : ℝ) u]
      have : (n : ℝ) * ((2 : ℝ) ^ (u + 1 + 4) * ((n : ℝ) ^ (1 + 2) / ((n : ℝ) ^ u * n)))
          = 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by
        field_simp
      rw [this]
    have m1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n by linarith)
    have m2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n by linarith)
    have e3 : (2 : ℝ) ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) + 2 ^ (u + 5) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u)
        = 2 ^ (u + 6) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u) := by ring
    linarith

theorem fact_mul_ge (p r : ℕ) : ((p + r).factorial : ℝ) ≤ 2 ^ (p + r) * (p.factorial * r.factorial) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial p r
  have hc : (p + r).choose r ≤ 2 ^ (p + r) := Nat.choose_le_two_pow _ _
  have : (p + r).factorial ≤ 2 ^ (p + r) * (p.factorial * r.factorial) := by
    rw [← h, mul_assoc]; exact Nat.mul_le_mul_right _ hc
  exact_mod_cast this

/-- Numerics of one overlap class. -/
theorem term_le (hn0 : 0 < n) (κ p q m : ℕ) (hκ : κ ≤ n) (hmq : m ≤ q) (hmp : m ≤ p) :
    ((κ.choose p * (p.choose m * n.choose (q - m)) : ℕ) : ℝ) * Bfun n (p + q - m)
      ≤ 64 * (n : ℝ) ^ 3 * (8 ^ (p + q - m) / ((p + q - m).factorial : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set u := p + q - m with hu
  have hur : u = p + (q - m) := by omega
  have h1 : (κ.choose p : ℝ) ≤ (n : ℝ) ^ p / p.factorial :=
    (Nat.choose_le_pow_div p κ).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hκ) _) (by positivity))
  have h2 : (p.choose m : ℝ) ≤ 2 ^ p := by exact_mod_cast Nat.choose_le_two_pow p m
  have h3 : (n.choose (q - m) : ℝ) ≤ (n : ℝ) ^ (q - m) / (q - m).factorial := Nat.choose_le_pow_div _ _
  have hf := fact_mul_ge p (q - m)
  rw [← hur] at hf
  have hpf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hqf : (0 : ℝ) < (q - m).factorial := by exact_mod_cast Nat.factorial_pos _
  have huf : (0 : ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
  push_cast
  unfold Bfun
  calc (κ.choose p : ℝ) * ((p.choose m : ℝ) * (n.choose (q - m) : ℝ)) * (2 ^ (u + 6) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u))
      ≤ ((n : ℝ) ^ p / p.factorial) * (2 ^ p * ((n : ℝ) ^ (q - m) / (q - m).factorial))
          * (2 ^ (u + 6) * ((n : ℝ) ^ 3 / (n : ℝ) ^ u)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = 2 ^ p * 2 ^ (u + 6) * (n : ℝ) ^ 3 / (p.factorial * (q - m).factorial) := by
        have : (n : ℝ) ^ p * (n : ℝ) ^ (q - m) = (n : ℝ) ^ u := by rw [← pow_add, hur]
        field_simp
        rw [← this]
    _ ≤ 2 ^ p * 2 ^ (u + 6) * (n : ℝ) ^ 3 / (u.factorial / 2 ^ u) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [div_le_iff₀ (by positivity)]; linarith
    _ ≤ 2 ^ u * 2 ^ (u + 6) * (n : ℝ) ^ 3 / (u.factorial / 2 ^ u) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = 64 * (n : ℝ) ^ 3 * (8 ^ u / u.factorial) := by
        rw [show (8 : ℝ) ^ u = 2 ^ u * 2 ^ u * 2 ^ u by rw [← mul_pow, ← mul_pow]; norm_num]
        field_simp
        ring

theorem eight_pow_div_fact_anti (u0 : ℕ) (h7 : 7 ≤ u0) :
    ∀ u, u0 ≤ u → (8 : ℝ) ^ u / u.factorial ≤ 8 ^ u0 / u0.factorial := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hu ih =>
    refine le_trans ?_ ih
    rw [pow_succ, Nat.factorial_succ]
    have hf : (0 : ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
    push_cast
    rw [div_le_div_iff₀ (by positivity) hf]
    have h7u : (7 : ℝ) ≤ u := by exact_mod_cast (h7.trans hu)
    have h8 : (8 : ℝ) ≤ (u : ℝ) + 1 := by linarith
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right h8 hf.le

/-- **Truncation remainder.** The Bonferroni remainder weights of order `a` (both orderings) are at most
`64 (a+1)² n³ 8^u₀ / u₀!`, `u₀ = (a+1)/2`. -/
theorem trunc_bound (e : Fin n ≃ G) (hn0 : 0 < n) {Lp : ℕ} (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j)
    (a : ℕ) (h7 : 7 ≤ (a + 1) / 2)
    (hn : 4 * ((a + 6) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 6) * Real.log (n + 1) ≤ Lp) :
    (∑ σ : Fin n ≃ G, (cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a
        + cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a))
        / Fintype.card (Fin n ≃ G)
      ≤ (a + 1) ^ 2 * (64 * (n : ℝ) ^ 3 * (8 ^ ((a + 1) / 2) / ((a + 1) / 2).factorial)) := by
  set u0 := (a + 1) / 2
  set Cst : ℝ := 64 * (n : ℝ) ^ 3 * (8 ^ u0 / u0.factorial) with hCst
  have hC0 : 0 ≤ Cst := by positivity
  have hexp : ∑ σ : Fin n ≃ G, (cfgSum (σ : Fin n → G) (σ : Fin n → G) κ a
        + cfgSum (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ a)
      = ∑ x ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard x.1,
          ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2,
            (∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
              + ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2) := by
    unfold cfgSum
    rw [sum_add_distrib]
    simp only [← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun A1 _ => ?_)
    rw [sum_comm]
  rw [hexp, sum_div]
  have hcfg : ∀ x ∈ antidiagonal a, ∀ A1 ∈ (before κ).powersetCard x.1,
      ∀ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2,
      (∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
        + ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2)
        / Fintype.card (Fin n ≃ G) ≤ Bfun n (A1 ∪ A2).card := by
    intro x hx A1 hA1 A2 hA2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [mem_powersetCard] at hA1 hA2
    have hu : (A1 ∪ A2).card ≤ a := by
      have := card_union_le A1 A2; omega
    obtain ⟨hn', hL'⟩ := lp_mono (b := (A1 ∪ A2).card + 6) (by omega) hn (by push_cast at hL ⊢; linarith)
    exact cfg_pair_le e hn0 κ j hκ hκj A1 A2 hA1.1 hn' (by push_cast at hL' ⊢; linarith)
  have hBf : ∀ u, 0 ≤ Bfun n u := fun u => by unfold Bfun; positivity
  have hκn : κ.val ≤ n := κ.isLt.le
  calc ∑ x ∈ antidiagonal a, ((∑ A1 ∈ (before κ).powersetCard x.1,
          ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2,
            (∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (σ : Fin n → G) κ A1 A2
              + ∑ σ : Fin n ≃ G, Wt (σ : Fin n → G) (((Equiv.swap κ j).trans σ : Fin n ≃ G) : Fin n → G) κ A1 A2))
            / Fintype.card (Fin n ≃ G))
      ≤ ∑ x ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard x.1,
          ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2, Bfun n (A1 ∪ A2).card := by
        refine sum_le_sum (fun x hx => ?_)
        rw [sum_div]
        refine sum_le_sum (fun A1 hA1 => ?_)
        rw [sum_div]
        exact sum_le_sum (fun A2 hA2 => hcfg x hx A1 hA1 A2 hA2)
    _ ≤ ∑ x ∈ antidiagonal a, ∑ A1 ∈ (before κ).powersetCard x.1,
          ∑ m ∈ range (x.2 + 1), ((x.1.choose m * n.choose (x.2 - m) : ℕ) : ℝ) * Bfun n (x.1 + x.2 - m) := by
        refine sum_le_sum (fun x _ => sum_le_sum (fun A1 hA1 => ?_))
        have := sum_A2_le A1 x.2 (Bfun n) hBf
        rwa [(mem_powersetCard.mp hA1).2] at this
    _ = ∑ x ∈ antidiagonal a, ∑ m ∈ range (x.2 + 1),
          ((κ.val.choose x.1 * (x.1.choose m * n.choose (x.2 - m)) : ℕ) : ℝ) * Bfun n (x.1 + x.2 - m) := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [sum_const, card_powersetCard, card_before, nsmul_eq_mul, mul_sum]
        refine sum_congr rfl (fun m _ => ?_)
        push_cast; ring
    _ ≤ ∑ x ∈ antidiagonal a, ∑ m ∈ range (x.2 + 1), Cst := by
        refine sum_le_sum (fun x hx => sum_le_sum (fun m hm => ?_))
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [mem_range] at hm
        by_cases hmp : m ≤ x.1
        · refine (term_le hn0 κ.val x.1 x.2 m hκn (by omega) hmp).trans ?_
          rw [hCst]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact eight_pow_div_fact_anti u0 h7 _ (by omega)
        · rw [Nat.choose_eq_zero_of_lt (by omega : x.1 < m)]; simp [hC0]
    _ ≤ ∑ _x ∈ antidiagonal a, ((a : ℝ) + 1) * Cst := by
        refine sum_le_sum (fun x hx => ?_)
        rw [sum_const, card_range, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hC0
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have : x.2 ≤ a := by omega
        exact_mod_cast (by omega : x.2 + 1 ≤ a + 1)
    _ = (a + 1) ^ 2 * Cst := by
        rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring

end CLT
end LevConjecture
