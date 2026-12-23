import LevConjecture.Lemma1Full

/-!
# Prefix, part 1: the first `m` partial sums

For an ordering `σ : Fin n → G` and `m ≤ n`, `NdistP σ m` is the number of distinct values among the
first `m` partial sums `psum σ 0, …, psum σ (m-1)` (that is, `S_1, …, S_m`).

* Bonferroni for `NdistP` (`pointwise_bonferroniP'`, `bonferroni_paperP`).
* `C_r^{(m)}` as a sum over `r`-sets of the first `m` times (`CrP_eq_sum_ratio`).
* The number of size-2 gaps among `(k+2)`-subsets of the first `m` times (`sum_gap_twoP`).
* The per-`r` second-order estimate (`CrP_second`), reusing the per-set bound `per_K_bound`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace Prefix

/-- The first `m` times. -/
def Tm (n m : ℕ) : Finset (Fin n) := univ.filter (fun q : Fin n => q.val < m)

theorem mem_Tm {n m : ℕ} (q : Fin n) : q ∈ Tm n m ↔ q.val < m := by simp [Tm]

theorem card_Tm {n m : ℕ} (hm : m ≤ n) : (Tm n m).card = m := by
  have : Tm n m = (univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
    ext q
    simp only [mem_Tm, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨q.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Hits of `g` among the first `m` partial sums. -/
def HcountP (σ : Fin n → G) (m : ℕ) (g : G) : ℕ := ((Tm n m).filter (fun k => psum σ k = g)).card

/-- `r`-sets of the first `m` times with constant partial sums. -/
def AcountP (σ : Fin n → G) (m r : ℕ) : ℕ :=
  (((Tm n m).powersetCard r).filter (fun K => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)).card

/-- Number of distinct values among the first `m` partial sums. -/
def NdistP (σ : Fin n → G) (m : ℕ) : ℕ := ((Tm n m).image (psum σ)).card

theorem NdistP_full (σ : Fin n → G) : NdistP σ n = Ndist σ := by
  unfold NdistP Ndist
  congr 1
  have : Tm n n = univ := by ext q; simp [mem_Tm, q.isLt]
  rw [this]

theorem sum_choose_HP (σ : Fin n → G) (m r : ℕ) (hr : 1 ≤ r) :
    ∑ g, (HcountP σ m g).choose r = AcountP σ m r := by
  have hset : ((Tm n m).powersetCard r).filter (fun K => ∀ a ∈ K, ∀ b ∈ K, psum σ a = psum σ b)
      = (univ : Finset G).biUnion (fun g => ((Tm n m).filter (fun k => psum σ k = g)).powersetCard r) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hsub, hc⟩, hK⟩
      obtain ⟨a, ha⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨psum σ a, ?_, hc⟩
      intro b hb
      exact Finset.mem_filter.mpr ⟨hsub hb, hK b hb a ha⟩
    · rintro ⟨g, hsub, hc⟩
      refine ⟨⟨fun x hx => (Finset.mem_filter.mp (hsub hx)).1, hc⟩, fun a ha b hb => ?_⟩
      have h1 := (Finset.mem_filter.mp (hsub ha)).2
      have h2 := (Finset.mem_filter.mp (hsub hb)).2
      rw [h1, h2]
  have hdisj : Set.PairwiseDisjoint (univ : Finset G)
      (fun g => ((Tm n m).filter (fun k => psum σ k = g)).powersetCard r) := by
    intro g _ g' _ hgg'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK hK'
    rw [Finset.mem_powersetCard] at hK hK'
    obtain ⟨a, ha⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := (Finset.mem_filter.mp (hK.1 ha)).2
    have h2 := (Finset.mem_filter.mp (hK'.1 ha)).2
    exact hgg' (h1.symm.trans h2)
  rw [AcountP, hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.card_powersetCard]
  rfl

theorem NdistP_eq (σ : Fin n → G) (m : ℕ) :
    NdistP σ m = (univ.filter (fun g => 1 ≤ HcountP σ m g)).card := by
  rw [NdistP]
  congr 1
  ext g
  constructor
  · intro h
    obtain ⟨k, hk, hkg⟩ := Finset.mem_image.mp h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show 0 < ((Tm n m).filter (fun k => psum σ k = g)).card
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hkg⟩⟩
  · intro h
    have h1 : 0 < ((Tm n m).filter (fun k => psum σ k = g)).card := (Finset.mem_filter.mp h).2
    obtain ⟨k, hk⟩ := Finset.card_pos.mp h1
    exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩

/-- **Pointwise Bonferroni for the first `m` steps.** -/
theorem pointwise_bonferroniP' (σ : Fin n → G) (m R : ℕ) (hR : 1 ≤ R) :
    |(NdistP σ m : ℝ) - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (AcountP σ m r : ℝ)| ≤ AcountP σ m (R + 1) := by
  have hA : ∀ r ∈ Icc 1 R, (AcountP σ m r : ℝ) = ∑ g, ((HcountP σ m g).choose r : ℝ) := by
    intro r hr
    rw [← sum_choose_HP σ m r (Finset.mem_Icc.mp hr).1]
    push_cast; rfl
  rw [Finset.sum_congr rfl (fun r hr => by rw [hA r hr]), NdistP_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper : ∀ g, ((if 1 ≤ HcountP σ m g then 1 else 0 : ℝ)
      - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((HcountP σ m g).choose r : ℝ))
      = (-1 : ℝ) ^ R * (((HcountP σ m g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ HcountP σ m g then 1 else 0) := by
    intro g
    by_cases hH : 1 ≤ HcountP σ m g
    · have hb := bonferroni_identity (HcountP σ m g) R hH
      have hbR : (∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * ((HcountP σ m g).choose r : ℝ))
          = 1 - (-1 : ℝ) ^ R * (((HcountP σ m g - 1).choose R : ℕ) : ℝ) := by
        exact_mod_cast hb
      rw [if_pos hH, hbR]; ring
    · have h0 : HcountP σ m g = 0 := by omega
      rw [if_neg hH, h0]
      simp only [mul_zero, sub_zero]
      rw [Finset.sum_eq_zero]
      · simp
      · intro r hr
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hr).1; omega)]
        simp
  have hcard : ((univ.filter (fun g => 1 ≤ HcountP σ m g)).card : ℝ)
      = ∑ g, (if 1 ≤ HcountP σ m g then 1 else 0 : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun g _ => hper g)]
  calc |∑ g, (-1 : ℝ) ^ R * (((HcountP σ m g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ HcountP σ m g then 1 else 0)|
      ≤ ∑ g, |(-1 : ℝ) ^ R * (((HcountP σ m g - 1).choose R : ℕ) : ℝ) * (if 1 ≤ HcountP σ m g then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, ((HcountP σ m g).choose (R + 1) : ℝ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        split_ifs with hH
        · have hmono : (HcountP σ m g - 1).choose R ≤ (HcountP σ m g).choose (R + 1) := by
            obtain ⟨H, hH'⟩ : ∃ H, HcountP σ m g = H + 1 := ⟨HcountP σ m g - 1, by omega⟩
            rw [hH', Nat.add_sub_cancel, Nat.choose_succ_succ]
            omega
          simp; exact_mod_cast hmono
        · simp
    _ = AcountP σ m (R + 1) := by rw [← sum_choose_HP σ m (R + 1) (by omega)]; push_cast; rfl

/-- Expected number of distinct values among the first `m` partial sums. -/
noncomputable def ENP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ)) / Fintype.card (Fin n ≃ G)

/-- `C_r^{(m)}`. -/
noncomputable def CrP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m r : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (AcountP (σ : Fin n → G) m r : ℝ)) / Fintype.card (Fin n ≃ G)

/-- **Bonferroni for the first `m` steps.** -/
theorem bonferroni_paperP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) (hR : 1 ≤ R) :
    |ENP G n m - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * CrP G n m r| ≤ CrP G n m (R + 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : ENP G n m - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * CrP G n m r
      = (∑ σ : Fin n ≃ G, ((NdistP (σ : Fin n → G) m : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (AcountP (σ : Fin n → G) m r : ℝ)))
        / Fintype.card (Fin n ≃ G) := by
    simp only [ENP, CrP, Finset.sum_sub_distrib, sub_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hsplit, abs_div, abs_of_pos hpos, CrP, div_le_div_iff_of_pos_right hpos]
  calc _ ≤ ∑ σ : Fin n ≃ G, |(NdistP (σ : Fin n → G) m : ℝ)
          - ∑ r ∈ Icc 1 R, (-1 : ℝ) ^ (r - 1) * (AcountP (σ : Fin n → G) m r : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun σ _ => pointwise_bonferroniP' (σ : Fin n → G) m R hR)

theorem CrP_eq_sum (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m r : ℕ) :
    CrP G n m r = ∑ K ∈ (Tm n m).powersetCard r,
      ((univ.filter (fun σ : Fin n ≃ G => ∀ a ∈ K, ∀ b ∈ K,
          psum (σ : Fin n → G) a = psum (σ : Fin n → G) b)).card : ℝ)
        / Fintype.card (Fin n ≃ G) := by
  rw [CrP, ← Finset.sum_div]
  congr 1
  simp only [AcountP, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]

theorem CrP_one (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) (hm : m ≤ n)
    (hne : Nonempty (Fin n ≃ G)) : CrP G n m 1 = m := by
  have hA : ∀ σ : Fin n → G, AcountP σ m 1 = m := by
    intro σ
    rw [AcountP, Finset.filter_true_of_mem]
    · rw [Finset.card_powersetCard, card_Tm hm, Nat.choose_one_right]
    · intro K hK a ha b hb
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hK).2
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb]
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [CrP]
  simp_rw [hA]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem CrP_eq_sum_ratio (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (m k : ℕ) :
    CrP G n m (k + 2) = ∑ K ∈ (Tm n m).powersetCard (k + 2), ratioK e k K := by
  rw [CrP_eq_sum G n m (k + 2)]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  exact collision_prob (k := k + 1) e K (Finset.mem_powersetCard.mp hK).2

/-! ### Size-2 gaps among subsets of the first `m` times -/

theorem card_with_gap_two_atP {n m k : ℕ} (hm : m ≤ n) (a : Fin n) (ha : a.val + 2 < m) :
    (((Tm n m).powersetCard (k + 2)).filter (fun K => a ∈ s2set K)).card = (m - 3).choose k := by
  classical
  set a1 : Fin n := ⟨a.val + 1, by omega⟩
  set a2 : Fin n := ⟨a.val + 2, by omega⟩
  have h01 : a ≠ a1 := by intro h; rw [Fin.ext_iff] at h; simp [a1] at h
  have h02 : a ≠ a2 := by intro h; rw [Fin.ext_iff] at h; simp [a2] at h
  have h12 : a1 ≠ a2 := by intro h; rw [Fin.ext_iff] at h; simp [a1, a2] at h
  have haT : a ∈ Tm n m := (mem_Tm a).mpr (by omega)
  have ha1T : a1 ∈ Tm n m := (mem_Tm a1).mpr (by simp [a1]; omega)
  have ha2T : a2 ∈ Tm n m := (mem_Tm a2).mpr (by simp [a2]; omega)
  set U : Finset (Fin n) := Tm n m \ {a, a1, a2} with hU
  have hUcard : U.card = m - 3 := by
    have hsub : ({a, a1, a2} : Finset (Fin n)) ⊆ Tm n m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [hU, Finset.card_sdiff_of_subset hsub, card_Tm hm]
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
    have hKT := (Finset.mem_powersetCard.mp hKP).1
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      rw [hU, Finset.mem_sdiff]
      refine ⟨hKT hx.2.2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hx.2.1, fun h => ha1K (h ▸ hx.2.2), hx.1⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h02, ha2K⟩), Finset.card_erase_of_mem haK,
        (Finset.mem_powersetCard.mp hKP).2]
      omega
  · intro K' hK'
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hK'
    have hnot : ∀ x ∈ K', x ∈ Tm n m ∧ x ≠ a ∧ x ≠ a1 ∧ x ≠ a2 := by
      intro x hx
      have := hK'.1 hx
      rw [hU, Finset.mem_sdiff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact ⟨this.1, this.2⟩
    have ha2n : a2 ∉ K' := fun h => (hnot a2 h).2.2.2 rfl
    have han : a ∉ insert a2 K' := by
      rw [Finset.mem_insert]; rintro (h | h)
      · exact h02 h
      · exact (hnot a h).2.1 rfl
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, (hmem _).mpr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact haT
      · exact ha2T
      · exact (hnot x hx).1
    · rw [Finset.card_insert_of_notMem han, Finset.card_insert_of_notMem ha2n, hK'.2]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm h01, h12, fun h => (hnot a1 h).2.2.1 rfl⟩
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

/-- **Total number of size-2 gaps among `(k+2)`-subsets of the first `m` times.** -/
theorem sum_gap_twoP {n m k : ℕ} (hm : m ≤ n) (hm2 : 2 ≤ m) :
    ∑ K ∈ (Tm n m).powersetCard (k + 2),
      (univ.filter (fun i : Fin (k + 2) => i ≠ 0 ∧ typeOf (Llab (k := k + 1) K) i = 2)).card
      = (m - 2) * (m - 3).choose k := by
  classical
  rw [Finset.sum_congr rfl (fun K hK => card_gap_two K (Finset.mem_powersetCard.mp hK).2)]
  have h1 : ∀ K : Finset (Fin n), (s2set K).card = ∑ a : Fin n, if a ∈ s2set K then 1 else 0 := by
    intro K
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : Fin n, (∑ K ∈ (Tm n m).powersetCard (k + 2), if a ∈ s2set K then 1 else 0)
      = if a.val + 2 < m then (m - 3).choose k else 0 := by
    intro a
    rw [← Finset.card_filter]
    split_ifs with ha
    · exact card_with_gap_two_atP hm a ha
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro K hK hs
      obtain ⟨_, ⟨b, hb, hab⟩, _⟩ := Finset.mem_filter.mp hs
      have := (mem_Tm b).mp ((Finset.mem_powersetCard.mp hK).1 hb)
      omega
  simp_rw [h2]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (univ.filter (fun a : Fin n => a.val + 2 < m)) = Tm n (m - 2) := by
    ext a; simp [mem_Tm]; omega
  rw [this, card_Tm (by omega)]

/-! ### The per-`r` second-order estimate -/

theorem bndK_nonneg {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : 0 ≤ bndK k L K := by
  unfold bndK; split_ifs <;> positivity

/-- **Prefix version of `Cr_second`.** With `τ = (t-1)/(n-1)`,
`|C_{k+2}^{(m)} - C(m,k+2)/n^{k+1} + τ (m-2) C(m-3,k)/n^{k+1}| ≤ 1/n + c_k L²/(k! n)`. -/
theorem CrP_second (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m k L : ℕ)
    (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m)
    (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (Fintype.card G + 1) ≤ L)
    (H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ Fintype.card G) :
    |CrP G (Fintype.card G) m (k + 2)
        - (m.choose (k + 2) : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) / ((Fintype.card G : ℝ) - 1)
          * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (Fintype.card G : ℝ) ^ (k + 1)|
      ≤ 1 / Fintype.card G + (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 4) * (L : ℝ) ^ 2
          / ((k.factorial : ℝ) * Fintype.card G) := by
  classical
  set n := Fintype.card G with hndef
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  have hn2 : 2 ≤ n := le_trans hm2 hm
  have hn1 : 1 ≤ n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogpos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hL1 : (1 : ℝ) ≤ L := by
    have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                        linarith)
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  set P := (Tm n m).powersetCard (k + 2) with hPdef
  set Pall := (univ : Finset (Fin n)).powersetCard (k + 2) with hPall
  have hPsub : P ⊆ Pall := by
    intro K hK
    rw [Finset.mem_powersetCard] at hK ⊢
    exact ⟨Finset.subset_univ _, hK.2⟩
  have hP : (P.card : ℝ) = m.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, card_Tm hm]
  set δ2 := deltaj e 2 with hδ2
  have hterm : ∀ K ∈ P, |ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1)|
      ≤ bndK k L K := by
    intro K hK
    have := per_K_bound e k L H1 H2 K (Finset.mem_powersetCard.mp hK).2
    unfold ratioK gK bndK typeC
    exact this
  have hD : |∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))|
      ≤ ∑ K ∈ Pall, bndK k L K :=
    le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm))
      (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun K _ _ => bndK_nonneg k L K))
  have hgsum : ∑ K ∈ P, gK k K = ((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ) := by
    have := sum_gap_twoP (n := n) (k := k) hm hm2
    unfold gK
    exact_mod_cast this
  have hsumeq : ∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1))
      = CrP G n m (k + 2) - (m.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
        - δ2 * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, CrP_eq_sum_ratio G e m k, Finset.sum_const,
      nsmul_eq_mul, hP, ← Finset.sum_div, ← Finset.mul_sum, hgsum]
    ring
  have hδ : δ2 = -(((tcount G : ℝ) - 1) / ((n : ℝ) - 1)) := by rw [hδ2, delta_two e hn2]; ring
  have hident : CrP G n m (k + 2) - (m.choose (k + 2) : ℝ) / (n : ℝ) ^ (k + 1)
      + ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1)
      = ∑ K ∈ P, (ratioK e k K - 1 / (n : ℝ) ^ (k + 1) - δ2 * gK k K / (n : ℝ) ^ (k + 1)) := by
    rw [hsumeq, hδ]; ring
  rw [hident]
  exact le_trans hD (sum_bndK_le k L hn1 hL1)

end Prefix
end LevConjecture
