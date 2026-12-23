import LevConjecture.CLT.TwoTime.Classify

/-!
# Two-time estimate, part 20: total weight of the leftover configurations

`leftover_total`: `∑_{|U| ≤ R} 4^|U| Gleft(U) ≤ 2^20 e^8 (M² + 1) / n`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {n : ℕ}

theorem card_window (b M : ℕ) :
    (univ.filter (fun c : Fin n => b ≤ c.val ∧ c.val < b + M)).card ≤ M := by
  have hinj : Set.InjOn (fun c : Fin n => c.val - b) (univ.filter (fun c : Fin n => b ≤ c.val ∧ c.val < b + M)) := by
    intro x hx y hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy h
    exact Fin.ext (by omega)
  have := card_le_card_of_injOn _ (fun c hc => by
    have h := (mem_filter.mp hc).2
    show c.val - b ∈ range M
    rw [mem_range]; omega) hinj
  simpa using this

theorem card_of_window (S : Finset (Fin n)) (b M : ℕ) (h : ∀ c ∈ S, b ≤ c.val ∧ c.val < b + M) :
    S.card ≤ M :=
  (card_le_card (fun c hc => mem_filter.mpr ⟨mem_univ _, h c hc⟩)).trans (card_window b M)

theorem card_R2 (κ j : Fin n) (M : ℕ) : (R2set κ j M).card ≤ 2 * M := by
  have : R2set κ j M ⊆ univ.filter (fun c : Fin n => κ.val ≤ c.val ∧ c.val < κ.val + M)
      ∪ univ.filter (fun c : Fin n => j.val ≤ c.val ∧ c.val < j.val + M) := by
    intro c hc
    simp only [R2set, mem_filter, mem_univ, true_and, Fin.le_def] at hc
    rcases hc with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h1 := card_window (n := n) κ.val M
  have h2 := card_window (n := n) j.val M
  have := (card_le_card this).trans (card_union_le _ _)
  omega

theorem card_Rtop (M : ℕ) : (Rtop (n := n) M).card ≤ M :=
  card_of_window _ (n - M) M (fun c hc => by
    simp only [Rtop, mem_filter, mem_univ, true_and] at hc; have := c.isLt; omega)

theorem card_Rbot (M : ℕ) : (Rbot (n := n) M).card ≤ M :=
  card_of_window _ 0 M (fun c hc => by simp only [Rbot, mem_filter, mem_univ, true_and] at hc; omega)

theorem card_R1 (κ : Fin n) (M : ℕ) : (R1set κ M).card ≤ M + 1 :=
  card_of_window _ (κ.val - (M + 1)) (M + 1) (fun c hc => by
    simp only [R1set, mem_filter, mem_univ, true_and, Fin.lt_def] at hc; omega)

theorem card_close (M : ℕ) (c : Fin n) : (univ.filter (fun s : Fin n => Close M s c)).card ≤ 2 * M :=
  card_of_window _ (c.val + 1 - M) (2 * M) (fun s hs => by
    have h := (mem_filter.mp hs).2; unfold Close at h; omega)

theorem card_close_prod (M : ℕ) (B : Finset (Fin n)) :
    ((univ ×ˢ B).filter (fun p : Fin n × Fin n => Close M p.1 p.2)).card ≤ 2 * M * B.card := by
  have : (univ ×ˢ B).filter (fun p : Fin n × Fin n => Close M p.1 p.2)
      = B.biUnion (fun c => (univ.filter (fun s : Fin n => Close M s c)).map
          ⟨fun s => (s, c), fun x y h => by simpa using h⟩) := by
    ext ⟨s, c⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_biUnion, mem_map, Function.Embedding.coeFn_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hc, hcl⟩; exact ⟨c, hc, s, hcl, rfl⟩
    · rintro ⟨c', hc', s', hcl, rfl, rfl⟩; exact ⟨hc', hcl⟩
  rw [this]
  refine (card_biUnion_le).trans ?_
  calc ∑ c ∈ B, ((univ.filter (fun s : Fin n => Close M s c)).map
          ⟨fun s => (s, c), fun x y h => by simpa using h⟩).card
      ≤ ∑ _c ∈ B, 2 * M := sum_le_sum (fun c _ => by rw [card_map]; exact card_close M c)
    _ = 2 * M * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem card_Ta (κ j : Fin n) (M : ℕ) : (Ta κ j M).card ≤ 4 * M := by
  unfold Ta
  refine card_image_le.trans ((card_union_le _ _).trans ?_)
  have := card_union_le (R2set κ j M) (Rtop (n := n) M)
  have := card_R2 κ j M; have := card_Rtop (n := n) M; have := card_Rbot (n := n) M; omega

theorem card_Te (M : ℕ) : (Te (n := n) M).card ≤ M := by
  unfold Te; exact card_image_le.trans (card_Rbot M)

theorem card_Tb (κ j : Fin n) (M : ℕ) : (Tb κ j M).card ≤ 8 * M * M + 2 * M := by
  unfold Tb
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  have h1 : (((R1set κ M ×ˢ R2set κ j M).image pairS) ∪ ((Rbot M ×ˢ Rtop M).image pairS)).card
      ≤ (M + 1) * (2 * M) + M * M := by
    refine (card_union_le _ _).trans ?_
    refine add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)
    · rw [card_product]; exact Nat.mul_le_mul (card_R1 κ M) (card_R2 κ j M)
    · rw [card_product]; exact Nat.mul_le_mul (card_Rbot M) (card_Rtop M)
  have h2 : ((((univ ×ˢ R2set κ j M).filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ Close M p.1 p.2))).image
      pairS).card ≤ 2 * M * (2 * M) := by
    refine card_image_le.trans ?_
    refine (card_le_card (fun p hp => ?_)).trans ((card_close_prod M _).trans
      (Nat.mul_le_mul_left _ (card_R2 κ j M)))
    rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
  nlinarith

theorem card_Tc (κ j : Fin n) (M : ℕ) : (Tc κ j M).card ≤ 4 * M * M * n := by
  unfold Tc
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  have hsub : (univ ×ˢ (univ ×ˢ R2set κ j M)).filter (fun p : Fin n × (Fin n × Fin n) => Close M p.1 p.2.1)
      ⊆ ((univ ×ˢ univ).filter (fun p : Fin n × Fin n => Close M p.1 p.2)).biUnion
          (fun p => (R2set κ j M).map ⟨fun r => (p.1, (p.2, r)), fun x y h => by simpa using h⟩) := by
    intro ⟨s, c, r⟩ h
    simp only [mem_filter, mem_product, mem_univ, true_and] at h
    simp only [mem_biUnion, mem_filter, mem_product, mem_univ, true_and, mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨(s, c), h.2, r, h.1, rfl⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hc := card_close_prod M (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at hc
  calc ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin n × Fin n => Close M p.1 p.2),
        ((R2set κ j M).map ⟨fun r => (p.1, (p.2, r)), fun x y h => by simpa using h⟩).card
      ≤ ∑ _p ∈ (univ ×ˢ univ).filter (fun p : Fin n × Fin n => Close M p.1 p.2), 2 * M :=
        sum_le_sum (fun p _ => by rw [card_map]; exact card_R2 κ j M)
    _ = ((univ ×ˢ univ).filter (fun p : Fin n × Fin n => Close M p.1 p.2)).card * (2 * M) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ 2 * M * n * (2 * M) := Nat.mul_le_mul_right _ hc
    _ = 4 * M * M * n := by ring

theorem card_Td (β j' j : Fin n) : (Td β j' j).card ≤ 1 := by
  unfold Td; exact (card_filter_le _ _).trans (by simp)

set_option maxHeartbeats 1600000 in
/-- **Total weight of the leftover configurations.** -/
theorem leftover_total (hn0 : 0 < n) (β κ j' j : Fin n) (M R : ℕ) :
    ∑ U ∈ (univ : Finset (Fin n)).powerset,
      (if U.card ≤ R then (4 : ℝ) ^ U.card * Gleft β κ j' j M U else 0)
      ≤ 2 ^ 20 * Real.exp 8 * ((M : ℝ) ^ 2 + 1) / n
        + (if n < j.val + M + 1 then 2 ^ 10 * Real.exp 8 * M else 0) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set eI : ℝ := if n < j.val + M + 1 then (1 : ℝ) else 0 with heI
  have heI0 : 0 ≤ eI := by rw [heI]; split_ifs <;> norm_num
  set F : Finset (Finset (Fin n)) → ℕ → Finset (Fin n) → ℝ := fun T e U =>
    (if U.card ≤ R then (4 : ℝ) ^ U.card * ((2 : ℝ) ^ U.card * ((n : ℝ) ^ e / (n : ℝ) ^ U.card)
      * (if ∃ t ∈ T, t ⊆ U then 1 else 0)) else 0) with hF
  have hsplit : ∀ U, (if U.card ≤ R then (4 : ℝ) ^ U.card * Gleft β κ j' j M U else 0)
      = 64 * F (Ta κ j M) 0 U + 64 * F (Tb κ j M) 1 U + 64 * F (Tc κ j M) 1 U + 32 * F (Td β j' j) 2 U
        + 64 * eI * F (Te M) 1 U := by
    intro U
    simp only [hF, heI]
    unfold Gleft indP
    split_ifs <;> ring
  rw [sum_congr rfl (fun U _ => hsplit U)]
  simp only [sum_add_distrib, ← mul_sum]
  have ha : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Ta κ j M) 0 U ≤ _ := sum_U_pattern hn0 (Ta κ j M) 1 (fun t ht => by
    unfold Ta at ht; obtain ⟨r, _, rfl⟩ := mem_image.mp ht; simp) R 0 2 (by norm_num)
  have hb : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Tb κ j M) 1 U ≤ _ := sum_U_pattern hn0 (Tb κ j M) 2 (fun t ht => (mem_filter.mp ht).2) R 1 2 (by norm_num)
  have hc : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Tc κ j M) 1 U ≤ _ := sum_U_pattern hn0 (Tc κ j M) 3 (fun t ht => (mem_filter.mp ht).2) R 1 2 (by norm_num)
  have hd : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Td β j' j) 2 U ≤ _ := sum_U_pattern hn0 (Td β j' j) 3 (fun t ht => (mem_filter.mp ht).2) R 2 2 (by norm_num)
  have he : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U ≤ _ := sum_U_pattern hn0 (Te (n := n) M) 1 (fun t ht => by
    unfold Te at ht; obtain ⟨r, _, rfl⟩ := mem_image.mp ht; simp) R 1 2 (by norm_num)
  have cE : ((Te (n := n) M).card : ℝ) ≤ M := by exact_mod_cast card_Te (n := n) M
  have cA : ((Ta κ j M).card : ℝ) ≤ 4 * M := by exact_mod_cast card_Ta κ j M
  have cB : ((Tb κ j M).card : ℝ) ≤ 8 * M * M + 2 * M := by exact_mod_cast card_Tb κ j M
  have cC : ((Tc κ j M).card : ℝ) ≤ 4 * M * M * n := by exact_mod_cast card_Tc κ j M
  have cD : ((Td β j' j).card : ℝ) ≤ 1 := by exact_mod_cast card_Td β j' j
  set E := Real.exp (4 * 2) with hE
  have hE8 : E = Real.exp 8 := by rw [hE]; norm_num
  have hE0 : 0 < E := Real.exp_pos _
  have hMR : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- simplify the four bounds
  have ea : ((n : ℝ) ^ 0 / (n : ℝ) ^ 1 * ((4 * 2) ^ 1 * E)) = 8 * E / n := by field_simp; ring
  have eb : ((n : ℝ) ^ 1 / (n : ℝ) ^ 2 * ((4 * 2) ^ 2 * E)) = 64 * E / n := by field_simp; ring
  have ec : ((n : ℝ) ^ 1 / (n : ℝ) ^ 3 * ((4 * 2) ^ 3 * E)) = 512 * E / n / n := by field_simp; ring
  have ed : ((n : ℝ) ^ 2 / (n : ℝ) ^ 3 * ((4 * 2) ^ 3 * E)) = 512 * E / n := by field_simp; ring
  have ee : ((n : ℝ) ^ 1 / (n : ℝ) ^ 1 * ((4 * 2) ^ 1 * E)) = 8 * E := by field_simp; ring
  rw [ea] at ha; rw [eb] at hb; rw [ec] at hc; rw [ed] at hd; rw [ee] at he
  have hEn : 0 ≤ E / n := by positivity
  have he' : ((Te (n := n) M).card : ℝ) * (8 * E) ≤ 8 * M * E := by
    have := mul_le_mul_of_nonneg_right cE (show (0 : ℝ) ≤ 8 * E by positivity)
    linarith
  have ha' : ((Ta κ j M).card : ℝ) * (8 * E / n) ≤ 32 * M * (E / n) := by
    have : ((Ta κ j M).card : ℝ) * (8 * E / n) = ((Ta κ j M).card : ℝ) * (8 * (E / n)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right cA (show (0 : ℝ) ≤ 8 * (E / n) by positivity)
    linarith
  have hb' : ((Tb κ j M).card : ℝ) * (64 * E / n) ≤ (512 * M * M + 128 * M) * (E / n) := by
    have : ((Tb κ j M).card : ℝ) * (64 * E / n) = ((Tb κ j M).card : ℝ) * (64 * (E / n)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right cB (show (0 : ℝ) ≤ 64 * (E / n) by positivity)
    linarith
  have hc' : ((Tc κ j M).card : ℝ) * (512 * E / n / n) ≤ 2048 * M * M * (E / n) := by
    have : ((Tc κ j M).card : ℝ) * (512 * E / n / n) = ((Tc κ j M).card : ℝ) / n * 512 * (E / n) := by ring
    rw [this]
    have h4 : ((Tc κ j M).card : ℝ) / n ≤ 4 * M * M := by rw [div_le_iff₀ hnR]; linarith
    have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 512 * (E / n) by positivity)
    linarith
  have hd' : ((Td β j' j).card : ℝ) * (512 * E / n) ≤ 512 * (E / n) := by
    have : ((Td β j' j).card : ℝ) * (512 * E / n) = ((Td β j' j).card : ℝ) * (512 * (E / n)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right cD (show (0 : ℝ) ≤ 512 * (E / n) by positivity)
    linarith
  have hsum : 64 * (32 * M * (E / n)) + 64 * ((512 * M * M + 128 * M) * (E / n))
      + 64 * (2048 * M * M * (E / n)) + 32 * (512 * (E / n)) ≤ 2 ^ 20 * E * ((M : ℝ) ^ 2 + 1) / n := by
    have : 2 ^ 20 * E * ((M : ℝ) ^ 2 + 1) / n = 2 ^ 20 * ((M : ℝ) ^ 2 + 1) * (E / n) := by ring
    rw [this]
    have hMM : (M : ℝ) ≤ (M : ℝ) ^ 2 + 1 := by nlinarith
    have e2 : (M : ℝ) * M = (M : ℝ) ^ 2 := by ring
    have hk : 64 * (32 * M * (E / n)) + 64 * ((512 * M * M + 128 * M) * (E / n))
      + 64 * (2048 * M * M * (E / n)) + 32 * (512 * (E / n))
        = (10240 * (M : ℝ) + 163840 * ((M : ℝ) ^ 2) + 16384) * (E / n) := by ring
    rw [hk]
    apply mul_le_mul_of_nonneg_right _ hEn
    nlinarith
  have hsE : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U ≤ 8 * M * E := he.trans he'
  have hlast : 64 * eI * ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U
      ≤ (if n < j.val + M + 1 then 2 ^ 10 * E * M else 0) := by
    rw [heI]; split_ifs
    · have h1 := mul_le_mul_of_nonneg_left hsE (show (0 : ℝ) ≤ 64 * 1 by norm_num)
      have h2 : (0 : ℝ) ≤ M * E := by positivity
      have h3 : (64 : ℝ) * 1 * (8 * M * E) ≤ 2 ^ 10 * E * M := by nlinarith
      linarith
    · simp
  rw [← hE8]
  have hmul : ∑ U ∈ (univ : Finset (Fin n)).powerset, 64 * eI * F (Te M) 1 U
      = 64 * eI * ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U := by rw [mul_sum]
  have hm2 : 64 * (eI * ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U)
      = 64 * eI * ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Te M) 1 U := by ring
  have t1 : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Ta κ j M) 0 U ≤ 32 * M * (E / n) := ha.trans ha'
  have t2 : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Tb κ j M) 1 U ≤ (512 * M * M + 128 * M) * (E / n) :=
    hb.trans hb'
  have t3 : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Tc κ j M) 1 U ≤ 2048 * M * M * (E / n) := hc.trans hc'
  have t4 : ∑ U ∈ (univ : Finset (Fin n)).powerset, F (Td β j' j) 2 U ≤ 512 * (E / n) := hd.trans hd'
  have h64 : (0 : ℝ) ≤ 64 := by norm_num
  have h32 : (0 : ℝ) ≤ 32 := by norm_num
  have := add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 h64)
    (mul_le_mul_of_nonneg_left t2 h64)) (mul_le_mul_of_nonneg_left t3 h64)) (mul_le_mul_of_nonneg_left t4 h32)) hlast
  exact this.trans (add_le_add hsum le_rfl)

/-- Reindexing configuration sums by sizes into sums over all pairs. -/
theorem sum_sizes_eq (X : Finset (Fin n)) (R : ℕ) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ a ∈ range (R + 1), ∑ x ∈ antidiagonal a, ∑ A1 ∈ X.powersetCard x.1,
      ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2, f A1 A2
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
          (if A1.card + A2.card ≤ R then f A1 A2 else 0) := by
  have h1 : ∀ x : ℕ × ℕ, ∑ A1 ∈ X.powersetCard x.1, ∑ A2 ∈ (univ : Finset (Fin n)).powersetCard x.2, f A1 A2
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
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
  have hswap : ∀ (T : Finset (ℕ × ℕ)), ∑ x ∈ T, ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset,
      (if (A1.card, A2.card) = x then f A1 A2 else 0)
      = ∑ A1 ∈ X.powerset, ∑ A2 ∈ (univ : Finset (Fin n)).powerset, ∑ x ∈ T,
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

end CLT
end LevConjecture
