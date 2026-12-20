import LevConjecture.Lemma1Full

open Finset Complex

namespace LevConjecture

noncomputable def EZZ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, ((Zfree (σ : Fin n → G) : ℝ) * ((Zfree (σ : Fin n → G) : ℝ) - 1)))
    / Fintype.card (Fin n ≃ G)

noncomputable def EF (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n a b : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (Fab (σ : Fin n → G) a b : ℝ)) / Fintype.card (Fin n ≃ G)

/-- The variance of the number of distinct partial sums. -/
noncomputable def VarN (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) - EN G n ^ 2

theorem var_identity (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    VarN G (Fintype.card G) = EZZ G (Fintype.card G) + ((Fintype.card G : ℝ) - EN G (Fintype.card G))
      - ((Fintype.card G : ℝ) - EN G (Fintype.card G)) ^ 2 := by
  set n := Fintype.card G
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    have : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
    exact_mod_cast Fintype.card_pos
  have hZ : ∀ σ : Fin n ≃ G, (Zfree (σ : Fin n → G) : ℝ) = n - Ndist (σ : Fin n → G) := by
    intro σ
    have := Zfree_add_Ndist (σ : Fin n → G)
    have h : (Zfree (σ : Fin n → G) : ℝ) + Ndist (σ : Fin n → G) = n := by exact_mod_cast this
    linarith
  unfold VarN EZZ EN
  simp_rw [hZ]
  set M := (Fintype.card (Fin n ≃ G) : ℝ)
  have hsum : ∀ f : (Fin n ≃ G) → ℝ, ∑ σ, ((n : ℝ) - f σ) * ((n : ℝ) - f σ - 1)
      = M * ((n : ℝ) ^ 2 - n) - (2 * n - 1) * ∑ σ, f σ + ∑ σ, f σ ^ 2 := by
    intro f
    have : ∀ σ, ((n : ℝ) - f σ) * ((n : ℝ) - f σ - 1) = ((n : ℝ) ^ 2 - n) - (2 * n - 1) * f σ + f σ ^ 2 := by
      intro σ; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  field_simp
  ring

theorem averaged_pair_bonferroni (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) :
    |EZZ G n - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * EF G n a b|
      ≤ 2 * ((Fintype.card G : ℝ) - 1) * Cr G n (R + 1) + EF G n (R + 1) (R + 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : EZZ G n - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * EF G n a b
      = (∑ σ : Fin n ≃ G, (((Zfree (σ : Fin n → G) : ℝ) * ((Zfree (σ : Fin n → G) : ℝ) - 1))
          - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (Fab (σ : Fin n → G) a b : ℝ)))
        / Fintype.card (Fin n ≃ G) := by
    rw [Finset.sum_sub_distrib, sub_div]
    congr 1
    simp only [EF, Finset.mul_sum, Finset.sum_div]
    calc ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ σ : Fin n ≃ G,
          (-1 : ℝ) ^ (a + b) * ((Fab (σ : Fin n → G) a b : ℝ) / Fintype.card (Fin n ≃ G))
        = ∑ a ∈ range (R + 1), ∑ σ : Fin n ≃ G, ∑ b ∈ range (R + 1),
          (-1 : ℝ) ^ (a + b) * ((Fab (σ : Fin n → G) a b : ℝ) / Fintype.card (Fin n ≃ G)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ σ : Fin n ≃ G, ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1),
          (-1 : ℝ) ^ (a + b) * ((Fab (σ : Fin n → G) a b : ℝ) / Fintype.card (Fin n ≃ G)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ =>
            Finset.sum_congr rfl (fun b _ => ?_)))
          ring
  rw [hsplit, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc _ ≤ ∑ σ : Fin n ≃ G, |((Zfree (σ : Fin n → G) : ℝ) * ((Zfree (σ : Fin n → G) : ℝ) - 1))
          - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (Fab (σ : Fin n → G) a b : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Fin n ≃ G, (2 * ((Fintype.card G : ℝ) - 1) * (Acount (σ : Fin n → G) (R + 1) : ℝ)
          + (Fab (σ : Fin n → G) (R + 1) (R + 1) : ℝ)) :=
        Finset.sum_le_sum (fun σ _ => pointwise_pair_bonferroni (σ : Fin n → G) R)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Cr, EF]
        field_simp

theorem Fab_zero_left {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (b : ℕ) (hb : 1 ≤ b) :
    (Fab σ 0 b : ℝ) = ((Fintype.card G : ℝ) - 1) * Acount σ b := by
  rw [← sum_choose_H σ b hb]
  unfold Fab
  push_cast
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g' _ => ?_)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g')]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun g hg => if_pos (Finset.ne_of_mem_erase hg)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem Fab_zero_right {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (a : ℕ) (ha : 1 ≤ a) :
    (Fab σ a 0 : ℝ) = ((Fintype.card G : ℝ) - 1) * Acount σ a := by
  rw [← sum_choose_H σ a ha]
  unfold Fab
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun g' hg' => if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  try ring

theorem Fab_zero_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) : (Fab σ 0 0 : ℝ) = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
  unfold Fab
  push_cast
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  have : ∀ g : G, ∑ g' : G, (if g ≠ g' then (1 : ℝ) else 0) = (Fintype.card G : ℝ) - 1 := by
    intro g
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
    simp only [ne_eq, not_true_eq_false, if_false, add_zero]
    rw [Finset.sum_congr rfl (fun g' hg' => if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_one]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

#print axioms var_identity
#print axioms averaged_pair_bonferroni
#print axioms Fab_zero_zero

/-! ## Pairs of time sets -/

/-- Partial sums constant on `A`, constant on `B`, with different values. -/
def TwoVal {G : Type*} [AddCommGroup G] {n : ℕ} (σ : Fin n → G) (A B : Finset (Fin n)) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, psum σ x = psum σ y) ∧ (∀ x ∈ B, ∀ y ∈ B, psum σ x = psum σ y) ∧
    (∀ x ∈ A, ∀ y ∈ B, psum σ x ≠ psum σ y)

instance {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) (A B : Finset (Fin n)) :
    Decidable (TwoVal σ A B) := by unfold TwoVal; infer_instance

theorem Fab_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fab σ a b = ((((univ : Finset (Fin n)).powersetCard a) ×ˢ ((univ : Finset (Fin n)).powersetCard b)).filter
      (fun AB : Finset (Fin n) × Finset (Fin n) => TwoVal σ AB.1 AB.2)).card := by
  classical
  set fib : G → Finset (Fin n) := fun g => univ.filter (fun k => psum σ k = g) with hfib
  have hset : (((univ : Finset (Fin n)).powersetCard a) ×ˢ ((univ : Finset (Fin n)).powersetCard b)).filter
      (fun AB : Finset (Fin n) × Finset (Fin n) => TwoVal σ AB.1 AB.2)
      = Finset.biUnion (((univ : Finset G) ×ˢ (univ : Finset G)).filter (fun gg : G × G => gg.1 ≠ gg.2))
          (fun gg : G × G => ((fib gg.1).powersetCard a) ×ˢ ((fib gg.2).powersetCard b)) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_biUnion, Finset.mem_univ, Prod.exists, hfib]
    constructor
    · rintro ⟨⟨hA, hB⟩, h1, h2, h3⟩
      obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨psum σ x, psum σ y, h3 x hx y hy, ⟨?_, hA⟩, ⟨?_, hB⟩⟩
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 z hz x hx
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h2 z hz y hy
    · rintro ⟨g, g', hgg, ⟨hAs, hA⟩, ⟨hBs, hB⟩⟩
      have hAv : ∀ z ∈ A, psum σ z = g := fun z hz => by
        have := hAs hz; simpa using this
      have hBv : ∀ z ∈ B, psum σ z = g' := fun z hz => by
        have := hBs hz; simpa using this
      refine ⟨⟨hA, hB⟩, fun x hx y hy => by rw [hAv x hx, hAv y hy],
        fun x hx y hy => by rw [hBv x hx, hBv y hy], fun x hx y hy => by rw [hAv x hx, hBv y hy]; exact hgg⟩
  have hdisj : Set.PairwiseDisjoint (((univ : Finset G) ×ˢ (univ : Finset G)).filter (fun gg : G × G => gg.1 ≠ gg.2) : Set (G × G))
      (fun gg : G × G => ((fib gg.1).powersetCard a) ×ˢ ((fib gg.2).powersetCard b)) := by
    intro gg _ hh _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨A, B⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have e1 := h1.1.1 hx; have e2 := h2.1.1 hx
    have e3 := h1.2.1 hy; have e4 := h2.2.1 hy
    simp only [hfib, Finset.mem_filter, Finset.mem_univ, true_and] at e1 e2 e3 e4
    exact hne (Prod.ext (e1.symm.trans e2) (e3.symm.trans e4))
  rw [hset, Finset.card_biUnion hdisj, Fab]
  rw [← Finset.sum_product' (f := fun g g' => if g ≠ g' then (Hcount σ g).choose a * (Hcount σ g').choose b else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun gg _ => ?_)
  split_ifs
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]; rfl
  · rfl

#print axioms Fab_eq_card

/-- Partial sums on `K` equal `c + φ`, written as block conditions between consecutive times. -/
theorem shift_iff_blocks {G : Type*} [AddCommGroup G] {n : ℕ} (σ : Fin n → G) (K : Finset (Fin n))
    (φ : Fin n → G) (hK : K.Nonempty) :
    (∃ c, ∀ k ∈ K, psum σ k = c + φ k) ↔
      (∀ k ∈ K, ∀ k' ∈ K, cntBelow K k' = cntBelow K k + 1 →
        ∑ q ∈ univ.filter (fun q => cntBelow K q = cntBelow K k'), σ q = φ k' - φ k) := by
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
  · rintro ⟨c, hc⟩ k hk k' hk' hkk'
    have h1 := hc k hk
    have h2 := hc k' hk'
    rw [hpsum k hk] at h1; rw [hpsum k' hk', hkk', hstep] at h2
    rw [hkk']
    rw [h1] at h2
    calc ∑ q ∈ univ.filter (fun q => cntBelow K q = cntBelow K k + 1), σ q
        = (c + φ k + ∑ q ∈ univ.filter (fun q => cntBelow K q = cntBelow K k + 1), σ q) - (c + φ k) := by abel
      _ = (c + φ k') - (c + φ k) := by rw [h2]
      _ = φ k' - φ k := by abel
  · intro H
    obtain ⟨k0, hk0, hk00⟩ := cntBelow_surj K 0 (Finset.card_pos.mpr hK)
    refine ⟨psum σ k0 - φ k0, ?_⟩
    have hind : ∀ j, ∀ k ∈ K, cntBelow K k = j → psum σ k = psum σ k0 - φ k0 + φ k := by
      intro j
      induction j with
      | zero =>
        intro k hk hk0'
        have : k = k0 := by
          rcases lt_trichotomy k k0 with h | h | h
          · have := cntBelow_strictMono K hk hk0 h; omega
          · exact h
          · have := cntBelow_strictMono K hk0 hk h; omega
        rw [this]; abel
      | succ j ih =>
        intro k hk hkj
        obtain ⟨kp, hkp, hkpj⟩ := cntBelow_surj K j (by have := cntBelow_lt K hk; omega)
        have hb := H kp hkp k hk (by omega)
        have hF2 : psum σ k = psum σ kp + ∑ q ∈ univ.filter (fun q => cntBelow K q = cntBelow K k), σ q := by
          rw [hpsum k hk, hpsum kp hkp, hkj, hkpj, hstep]
        rw [hF2, ih kp hkp hkpj, hb]; abel
    intro k hk
    exact hind _ k hk rfl

/-- The element of `K` of rank `j`. -/
noncomputable def rankElt {n : ℕ} (K : Finset (Fin n)) (j : ℕ) (hj : j < K.card) : Fin n :=
  (cntBelow_surj K j hj).choose

theorem rankElt_mem {n : ℕ} (K : Finset (Fin n)) (j : ℕ) (hj : j < K.card) : rankElt K j hj ∈ K :=
  (cntBelow_surj K j hj).choose_spec.1

theorem rankElt_cnt {n : ℕ} (K : Finset (Fin n)) (j : ℕ) (hj : j < K.card) :
    cntBelow K (rankElt K j hj) = j :=
  (cntBelow_surj K j hj).choose_spec.2

theorem rank_unique {n : ℕ} (K : Finset (Fin n)) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K)
    (h : cntBelow K x = cntBelow K y) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · have := cntBelow_strictMono K hx hy hl; omega
  · exact he
  · have := cntBelow_strictMono K hy hx hg; omega

/-- Block targets for the shift `φ`. -/
noncomputable def shiftTarget {G : Type*} [AddCommGroup G] {n k : ℕ} (K : Finset (Fin n))
    (hK : K.card = k + 1) (φ : Fin n → G) (i : Fin k) : G :=
  φ (rankElt K (i.val + 1) (by rw [hK]; omega)) - φ (rankElt K i.val (by rw [hK]; omega))

theorem shift_iff_labeling {G : Type*} [AddCommGroup G] {n k : ℕ} (e : Fin n ≃ G)
    (K : Finset (Fin n)) (hK : K.card = k + 1) (φ : Fin n → G) (σ : Fin n ≃ G) :
    (∃ c, ∀ x ∈ K, psum σ x = c + φ x) ↔
      ∀ i : Fin k, blockSum e (posLabel e (Llab (k := k) K) σ) i.succ = shiftTarget K hK φ i := by
  have hne : K.Nonempty := Finset.card_pos.mp (by omega)
  rw [shift_iff_blocks _ K φ hne]
  simp_rw [blockSum_posLabel]
  have hcls : ∀ i : Fin k, ∑ q ∈ univ.filter (fun q => Llab (k := k) K q = i.succ), σ q
      = ∑ q ∈ univ.filter (fun q => cntBelow K q = i.val + 1), σ q :=
    fun i => Finset.sum_congr (Finset.filter_congr (fun q _ => Llab_eq_succ_iff K hK q i)) (fun _ _ => rfl)
  simp_rw [hcls]
  constructor
  · intro H i
    have h1 := rankElt_cnt K i.val (by rw [hK]; omega)
    have h2 := rankElt_cnt K (i.val + 1) (by rw [hK]; omega)
    have := H _ (rankElt_mem K i.val (by rw [hK]; omega)) _ (rankElt_mem K (i.val + 1) (by rw [hK]; omega))
      (by rw [h1, h2])
    rw [h2] at this
    exact this
  · intro H k1 hk1 k2 hk2 hk12
    have hlt : cntBelow K k1 < k := by have := cntBelow_lt K hk2; omega
    have := H ⟨cntBelow K k1, hlt⟩
    simp only [shiftTarget] at this
    have e1 : rankElt K (cntBelow K k1) (by rw [hK]; omega) = k1 :=
      rank_unique K (rankElt_mem _ _ _) hk1 (rankElt_cnt _ _ _)
    have e2 : rankElt K (cntBelow K k1 + 1) (by rw [hK]; omega) = k2 :=
      rank_unique K (rankElt_mem _ _ _) hk2 (by rw [rankElt_cnt, hk12])
    rw [e1, e2] at this
    rw [hk12]; exact this

/-- **Shift probability in labeling form.** -/
theorem shift_prob {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (K : Finset (Fin n)) (hK : K.card = k + 1) (φ : Fin n → G) :
    ((univ.filter (fun σ : Fin n ≃ G => ∃ c, ∀ x ∈ K, psum σ x = c + φ x)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
      = (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf (Llab (k := k) K))).filter
          (fun c => ∀ i : Fin k, blockSum e c i.succ = shiftTarget K hK φ i)).card : ℝ)
        / cnt n (k + 1) (typeOf (Llab (k := k) K)) := by
  classical
  have hbr := ordering_to_labeling e (Llab (k := k) K)
    (fun c => ∀ i : Fin k, blockSum e c i.succ = shiftTarget K hK φ i)
  have hfilt : univ.filter (fun σ : Fin n ≃ G => ∃ c, ∀ x ∈ K, psum σ x = c + φ x)
      = univ.filter (fun σ : Fin n ≃ G =>
          ∀ i : Fin k, blockSum e (posLabel e (Llab (k := k) K) σ) i.succ = shiftTarget K hK φ i) :=
    Finset.filter_congr (fun σ _ => shift_iff_labeling e K hK φ σ)
  rw [hfilt]
  have hcnt : 0 < cnt n (k + 1) (typeOf (Llab (k := k) K)) := by
    apply Finset.card_pos.mpr
    exact ⟨Llab K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hord : 0 < Fintype.card (Fin n ≃ G) := Fintype.card_pos_iff.mpr ⟨e⟩
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast hbr

#print axioms shift_prob

/-! ## Targets: general versions of the Theorem 2 tools -/

theorem event_iff_free_t {G : Type*} [AddCommGroup G] {n k : ℕ} (g : Fin n → G)
    (c : Fin n → Fin (k + 1)) (p : Fin (k + 1)) (ht : Fin k → G) :
    (∀ i : Fin k, blockSum g c i.succ = ht i) ↔
      (∀ i, i ≠ p → blockSum g c i = (Fin.cons (∑ x, g x - ∑ i, ht i) ht : Fin (k + 1) → G) i) := by
  have htot := sum_blockSum g c
  rw [Fin.sum_univ_succ] at htot
  constructor
  · intro h i hip
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero]
      simp only [h] at htot
      rw [← htot]; abel
    · simp only [Fin.cons_succ]; exact h i'
  · intro h i
    by_cases hip : i.succ = p
    · have h0 : blockSum g c 0 = ∑ x, g x - ∑ i, ht i := by
        have := h 0 (by rw [← hip]; exact (Fin.succ_ne_zero i).symm)
        simpa using this
      rw [h0] at htot
      have hs : ∑ i' : Fin k, blockSum g c i'.succ = ∑ i' : Fin k, ht i' := by
        rw [← sub_eq_zero]
        have : ∑ x, g x - ∑ i, ht i + ∑ i' : Fin k, blockSum g c i'.succ - ∑ x, g x = 0 := by rw [htot]; abel
        rw [← this]; abel
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
      have hrest : ∑ b ∈ univ.erase i, blockSum g c b.succ = ∑ b ∈ univ.erase i, ht b := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        have hb' := Finset.ne_of_mem_erase hb
        have := h b.succ (by rw [← hip]; exact fun hh => hb' (Fin.succ_injective _ hh))
        simpa using this
      rw [hrest] at hs
      exact add_right_cancel hs
    · have := h i.succ hip
      simpa using this

/-- `p_j(s)`: the probability that a uniformly random `j`-subset sums to `s`. -/
noncomputable def pjt {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (j : ℕ) (s : G) : ℝ := (Zc e j s : ℝ) / (n.choose j : ℝ)

theorem single_small_t {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 2) → ℕ) (hw : ∑ i, w i = n) (i : Fin (k + 2)) (hi : i ≠ 0)
    (M : ℕ) (hM : ∀ l, l ≠ i → M ≤ w l) (hs : w i ≤ n - w i) (hm0 : 0 < n - w i)
    (ht : Fin (k + 1) → G) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w)).filter
        (fun c => ∀ a : Fin (k + 1), blockSum e c a.succ = ht a)).card : ℝ) / cnt n (k + 2) w
        - pjt e (w i) (ht (i.pred hi)) / (n : ℝ) ^ k|
      ≤ pjt e (w i) (ht (i.pred hi)) * (((n - w i : ℕ) : ℝ) + 1) ^ (k + 1) *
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
  set h : Fin (k + 2) → G := Fin.cons (∑ x, e x - ∑ a, ht a) ht with hh
  have CE := cond_exact e w S 0 hp eL heL0 M hMS m' hm' hm0 hs' h
  have hevent : ((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w)).filter
        (fun c => ∀ a : Fin (k + 1), blockSum e c a.succ = ht a))
      = univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = w ∧
          ∀ l, l ≠ 0 → blockSum e c l = h l) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free_t e c 0 ht))
  rw [hevent]
  -- the merged count is the subset count
  set w' := mergedType S 0 w m' with hw'
  have hTcount : ((univ.filter (fun d : Fin n → Fin (k + 2) => typeOf d = w')).filter
      (fun d => ∀ l ∈ S, blockSum e d l = h l)).card = Zc e (w i) (ht (i.pred hi)) := by
    have hhi : h i = ht (i.pred hi) := by
      conv_lhs => rw [← Fin.succ_pred i hi]
      rw [hh, Fin.cons_succ]
    have := two_class_count w' i 0 hi (w i) hwi (by simp [hw', mergedType, hSdef])
      (by simp [hw', mergedType, hSdef, Ne.symm hi, hm'def])
      (by intro l h1 h2; simp [hw', mergedType, hSdef, h1, h2])
      (fun D => ∑ x ∈ D, e x = ht (i.pred hi))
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
  have hdiv : ∀ A : ℝ, A / ((n.choose (w i) : ℝ) * X) - pjt e (w i) (ht (i.pred hi)) / (n : ℝ) ^ k
      = (A - (Zc e (w i) (ht (i.pred hi)) : ℝ) * (X / (n : ℝ) ^ k)) / ((n.choose (w i) : ℝ) * X) := by
    intro A; rw [pjt]; field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hCpos hXpos), div_le_iff₀ (mul_pos hCpos hXpos)]
  calc _ ≤ (Zc e (w i) (ht (i.pred hi)) : ℝ) * (X * Bv) := CE
    _ = pjt e (w i) (ht (i.pred hi)) * Bv * ((n.choose (w i) : ℝ) * X) := by rw [pjt]; field_simp
    _ = _ := by rw [hBv]; ring

#print axioms single_small_t

theorem lemma4_t {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n) (hpos : ∀ i, 0 < w i)
    (hn : 3 * ((k + 1) * ((k + 1) * (L + 1))) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ L)
    (ht : Fin k → G) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = ht i)).card : ℝ)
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
    (Fin.cons (∑ x, e x - ∑ i, ht i) ht)
  have hcard_eq : ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = ht i))
      = univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧
          ∀ i, i ≠ p → blockSum e c i = (Fin.cons (∑ x, e x - ∑ i, ht i) ht : Fin (k + 1) → G) i) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free_t e c p ht))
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

#print axioms lemma4_t

/-- The shift function for a colouring: `0` on `A`, `u` elsewhere. -/
def phiA {G : Type*} [AddCommGroup G] {n : ℕ} (A : Finset (Fin n)) (u : G) : Fin n → G :=
  fun x => if x ∈ A then 0 else u

theorem twoVal_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (A B : Finset (Fin n)) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    (univ.filter (fun σ : Fin n ≃ G => TwoVal (σ : Fin n → G) A B)).card
      = ∑ u ∈ (univ : Finset G).erase 0,
          (univ.filter (fun σ : Fin n ≃ G => ∃ c, ∀ x ∈ A ∪ B, psum σ x = c + phiA A u x)).card := by
  classical
  obtain ⟨x0, hx0⟩ := hA
  obtain ⟨y0, hy0⟩ := hB
  have hy0A : y0 ∉ A := Finset.disjoint_right.mp hAB hy0
  have key : ∀ (σ : Fin n ≃ G) (u : G), u ≠ 0 →
      ((∃ c, ∀ x ∈ A ∪ B, psum σ x = c + phiA A u x) ↔
        (TwoVal (σ : Fin n → G) A B ∧ u = psum σ y0 - psum σ x0)) := by
    intro σ u hu
    constructor
    · rintro ⟨c, hc⟩
      have hAv : ∀ x ∈ A, psum σ x = c := fun x hx => by
        have := hc x (Finset.mem_union_left _ hx); rwa [phiA, if_pos hx, add_zero] at this
      have hBv : ∀ y ∈ B, psum σ y = c + u := fun y hy => by
        have := hc y (Finset.mem_union_right _ hy)
        rwa [phiA, if_neg (Finset.disjoint_right.mp hAB hy)] at this
      refine ⟨⟨fun x hx y hy => by rw [hAv x hx, hAv y hy], fun x hx y hy => by rw [hBv x hx, hBv y hy],
        fun x hx y hy => ?_⟩, ?_⟩
      · rw [hAv x hx, hBv y hy]
        intro h; apply hu
        have := congrArg (fun v => v - c) h
        simp only [sub_self, add_sub_cancel_left] at this
        exact this.symm
      · rw [hAv x0 hx0, hBv y0 hy0]; abel
    · rintro ⟨⟨h1, h2, _⟩, hu0⟩
      refine ⟨psum σ x0, fun x hx => ?_⟩
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rw [phiA, if_pos hxA, add_zero]; exact h1 x hxA x0 hx0
      · rw [phiA, if_neg (Finset.disjoint_right.mp hAB hxB), h2 x hxB y0 hy0, hu0]; abel
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hT : TwoVal (σ : Fin n → G) A B
  · rw [if_pos hT]
    have hu0 : psum σ y0 - psum σ x0 ≠ 0 := by
      intro h; exact hT.2.2 x0 hx0 y0 hy0 (sub_eq_zero.mp h).symm
    rw [Finset.sum_congr rfl (fun u hu => if_congr (key σ u (Finset.ne_of_mem_erase hu)) rfl rfl)]
    simp only [hT, true_and]
    rw [Finset.sum_ite_eq' ((univ : Finset G).erase 0) (psum σ y0 - psum σ x0) (fun _ => (1 : ℕ))]
    rw [if_pos (Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩)]
  · rw [if_neg hT]
    symm
    apply Finset.sum_eq_zero
    intro u hu
    rw [if_neg]
    intro h
    exact hT ((key σ u (Finset.ne_of_mem_erase hu)).mp h).1

/-- Collision probability of a coloured set, summed over the shift `u ≠ 0`. -/
noncomputable def Qshift {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (K A : Finset (Fin n)) : ℝ :=
  ∑ u ∈ (univ : Finset G).erase 0,
    ((univ.filter (fun σ : Fin n ≃ G => ∃ c, ∀ x ∈ K, psum σ x = c + phiA A u x)).card : ℝ)
      / Fintype.card (Fin n ≃ G)

/-- **`E F_{a,b}` as a sum over coloured sets of times.** -/
theorem EF_eq_sum (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    EF G n a b = ∑ K ∈ (univ : Finset (Fin n)).powersetCard (a + b),
      ∑ A ∈ K.powersetCard a, Qshift (G := G) n K A := by
  classical
  set PAB := ((univ : Finset (Fin n)).powersetCard a) ×ˢ ((univ : Finset (Fin n)).powersetCard b) with hPAB
  have hswap : ∑ σ : Fin n ≃ G, Fab (σ : Fin n → G) a b
      = ∑ AB ∈ PAB, (univ.filter (fun σ : Fin n ≃ G => TwoVal (σ : Fin n → G) AB.1 AB.2)).card := by
    simp_rw [Fab_eq_card _ a b ha hb]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  unfold EF
  rw [show (∑ σ : Fin n ≃ G, (Fab (σ : Fin n → G) a b : ℝ)) = ((∑ σ : Fin n ≃ G, Fab (σ : Fin n → G) a b : ℕ) : ℝ)
    by push_cast; rfl, hswap]
  push_cast
  rw [Finset.sum_div]
  have hpair : ∀ AB ∈ PAB,
      ((univ.filter (fun σ : Fin n ≃ G => TwoVal (σ : Fin n → G) AB.1 AB.2)).card : ℝ) / Fintype.card (Fin n ≃ G)
        = if Disjoint AB.1 AB.2 then Qshift (G := G) n (AB.1 ∪ AB.2) AB.1 else 0 := by
    intro AB hAB
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    rw [Finset.mem_powersetCard] at hA hB
    have hAn : AB.1.Nonempty := Finset.card_pos.mp (by omega)
    have hBn : AB.2.Nonempty := Finset.card_pos.mp (by omega)
    split_ifs with hd
    · rw [twoVal_card AB.1 AB.2 hAn hBn hd, Qshift]
      push_cast
      rw [Finset.sum_div]
    · rw [Finset.card_eq_zero.mpr]
      · simp
      · rw [Finset.filter_eq_empty_iff]
        intro σ _ ht
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨x, hxA, hxB⟩ := hd
        exact ht.2.2 x hxA x hxB rfl
  rw [Finset.sum_congr rfl hpair, ← Finset.sum_filter]
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun AB => (⟨AB.1 ∪ AB.2, AB.1⟩ : Σ _ : Finset (Fin n), Finset (Fin n)))
    (fun KA => (KA.2, KA.1 \ KA.2))
  · intro AB hAB
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hAB
    obtain ⟨⟨⟨_, hA⟩, ⟨_, hB⟩⟩, hd⟩ := hAB
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hd, hA, hB]⟩,
      Finset.subset_union_left, hA⟩
  · intro KA hKA
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hKA
    obtain ⟨⟨_, hK⟩, hsub, hA⟩ := hKA
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.subset_univ _, hA⟩, ⟨Finset.subset_univ _, ?_⟩⟩, Finset.disjoint_sdiff⟩
    rw [Finset.card_sdiff_of_subset hsub, hK, hA]; omega
  · intro AB hAB
    rw [Finset.mem_filter] at hAB
    exact Prod.ext rfl (Finset.union_sdiff_cancel_left hAB.2)
  · intro KA hKA
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hKA
    exact Sigma.ext (Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hKA.2).1) HEq.rfl
  · intro AB _; rfl

#print axioms EF_eq_sum

theorem collision_large_t {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k L : ℕ}
    (hn : 0 < n) (hcard : Fintype.card G = n) (e : Fin n ≃ G) (K : Finset (Fin n))
    (hK : K.card = k + 2) (hL : ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i) (ht : Fin (k + 1) → G) :
    |(((univ.filter (fun c : Fin n → Fin (k + 2) => typeOf c = typeOf (Llab (k := k + 1) K))).filter
        (fun c => ∀ i : Fin (k + 1), blockSum e c i.succ = ht i)).card : ℝ)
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
    hL (by rw [hcomp]; positivity) ht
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


theorem sum_Zc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) :
    ∑ s : G, Zc e j s = n.choose j := by
  unfold Zc
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun A => ∑ x ∈ A, e x) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem sum_pjt_ne {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (j : ℕ) (hj : j ≤ n) : ∑ u ∈ (univ : Finset G).erase 0, pjt e j u = 1 - pjt e j 0 := by
  have hC : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h := sum_Zc e j
  have hR : ∑ s : G, (Zc e j s : ℝ) = (n.choose j : ℝ) := by exact_mod_cast h
  unfold pjt
  rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, Finset.sum_erase_add _ _ (Finset.mem_univ 0), hR,
    div_self hC.ne']

theorem sum_pjt_neg_ne {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G)
    (j : ℕ) (hj : j ≤ n) : ∑ u ∈ (univ : Finset G).erase 0, pjt e j (-u) = 1 - pjt e j 0 := by
  rw [← sum_pjt_ne e j hj]
  apply Finset.sum_nbij' (fun u => -u) (fun u => -u)
  · intro u hu; simp only [Finset.mem_erase, ne_eq, neg_eq_zero, Finset.mem_univ, and_true] at hu ⊢; exact hu
  · intro u hu; simp only [Finset.mem_erase, ne_eq, neg_eq_zero, Finset.mem_univ, and_true] at hu ⊢; exact hu
  · intro u _; simp
  · intro u _; simp
  · intro u _; rfl

/-- Labeling form of `Qshift`. -/
noncomputable def ratioT {G : Type*} [AddCommGroup G] [DecidableEq G] {n k : ℕ} (e : Fin n ≃ G)
    (K : Finset (Fin n)) (ht : Fin k → G) : ℝ :=
  (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf (Llab (k := k) K))).filter
      (fun c => ∀ i : Fin k, blockSum e c i.succ = ht i)).card : ℝ)
    / cnt n (k + 1) (typeOf (Llab (k := k) K))

theorem Qshift_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n k : ℕ}
    (e : Fin n ≃ G) (K A : Finset (Fin n)) (hK : K.card = k + 1) :
    Qshift (G := G) n K A = ∑ u ∈ (univ : Finset G).erase 0, ratioT e K (shiftTarget K hK (phiA A u)) := by
  unfold Qshift ratioT
  exact Finset.sum_congr rfl (fun u _ => shift_prob e K hK (phiA A u))

/-- The block targets of a coloured set: `0` between equal colours, `±u` otherwise. -/
theorem shiftTarget_phiA {G : Type*} [AddCommGroup G] {n k : ℕ} (K A : Finset (Fin n))
    (hK : K.card = k + 1) (u : G) (i : Fin k) :
    shiftTarget K hK (phiA A u) i =
      if (rankElt K i.val (by rw [hK]; omega) ∈ A ↔ rankElt K (i.val + 1) (by rw [hK]; omega) ∈ A) then 0
      else if rankElt K i.val (by rw [hK]; omega) ∈ A then u else -u := by
  unfold shiftTarget phiA
  by_cases h1 : rankElt K i.val (by rw [hK]; omega) ∈ A <;>
    by_cases h2 : rankElt K (i.val + 1) (by rw [hK]; omega) ∈ A <;> simp [h1, h2]


/-! ## Per coloured set estimate -/

theorem setup_facts {n k L : ℕ} (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (n + 1) ≤ L)
    (H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ n) : 1 ≤ n ∧ 3 ≤ L ∧ 12 * (L + 1) ≤ n := by
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (k + 2) * ((k + 2) * (L + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
                                      linarith)
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  refine ⟨hn1, hL3, ?_⟩
  have h4 : 4 ≤ (k + 2) * (k + 2) := by nlinarith
  have : 4 * (L + 1) ≤ (k + 2) * ((k + 2) * (L + 1)) := by
    calc 4 * (L + 1) ≤ ((k + 2) * (k + 2)) * (L + 1) := Nat.mul_le_mul_right _ h4
      _ = (k + 2) * ((k + 2) * (L + 1)) := by ring
  omega

theorem large_exp_bound (n k L : ℕ) (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (n + 1) ≤ L) :
    ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2) ≤ 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexp : Real.exp (-(L : ℝ) / 2) ≤ 1 / ((n : ℝ) + 1) ^ (3 * k + 7) := by
    rw [← exp_neg_nat_mul_log (3 * k + 7) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by have : (0 : ℝ) ≤ n := by positivity
                                                                linarith)
    push_cast
    nlinarith
  calc ((n : ℝ) + 1) ^ (k + 2) * Real.exp (-(L : ℝ) / 2)
      ≤ ((n : ℝ) + 1) ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ (3 * k + 7)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by
        rw [show 3 * k + 7 = (k + 2) + (2 * k + 5) by ring, pow_add]
        field_simp
        ring

theorem small_exp_bound (n k L j : ℕ) (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (n + 1) ≤ L)
    (hj1 : 1 ≤ j) (hjn : 4 * j ≤ n) :
    (((n - j : ℕ) : ℝ) + 1) ^ (k + 1) *
        Real.exp (-((L : ℝ) / (n - j : ℕ) * (((n - j : ℕ) : ℝ) - ((n - (n - j) : ℕ) : ℝ))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ (k + 4) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub (by omega)]
  have e2 : ((n - (n - j) : ℕ) : ℝ) = j := by rw [show n - (n - j) = j by omega]
  rw [e1, e2]
  have hjR : (4 : ℝ) * j ≤ n := by exact_mod_cast hjn
  have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm' : (0 : ℝ) < (n : ℝ) - j := by linarith
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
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
  have hA : ((n : ℝ) - j + 1) ^ (k + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) :=
    pow_le_pow_left₀ (show (0 : ℝ) ≤ (n : ℝ) - j + 1 by linarith)
      (show (n : ℝ) - j + 1 ≤ (n : ℝ) + 1 by linarith) (k + 1)
  calc ((n : ℝ) - j + 1) ^ (k + 1) * Real.exp (-((L : ℝ) / ((n : ℝ) - j) * (((n : ℝ) - j) - j)) / 2)
      ≤ ((n : ℝ) + 1) ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (2 * k + 5)) :=
        mul_le_mul hA hexp (by positivity) (by positivity)
    _ = 1 / ((n : ℝ) + 1) ^ (k + 4) := by
        rw [show 2 * k + 5 = (k + 1) + (k + 4) by ring, pow_add]
        field_simp
        ring

theorem pjt_le_one {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) (s : G) :
    pjt e j s ≤ 1 := by
  unfold pjt
  by_cases h : (n.choose j : ℝ) = 0
  · rw [h, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem pjt_nonneg {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} (e : Fin n ≃ G) (j : ℕ) (s : G) :
    0 ≤ pjt e j s := by unfold pjt; positivity

theorem abs_delta_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (j : ℕ) (hj1 : 1 ≤ j) (hjn : 4 * j ≤ n) : |deltaj e j| ≤ 1 := by
  have hn : 0 < n := by omega
  rcases Nat.lt_or_ge j 3 with h | h
  · interval_cases j
    · rw [delta_one e hn]; simp
    · exact abs_delta_two_le e (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    refine le_trans (delta_bound e m hjn) ?_
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hN]
    have : ((4 * (m + 3) : ℕ) : ℝ) ≤ n := by exact_mod_cast hjn
    push_cast at this; linarith

#print axioms small_exp_bound
#print axioms abs_delta_le_one

/-- Consecutive times of ranks `i` and `i+1` have the same colour. -/
def sameCol {n k : ℕ} (K A : Finset (Fin n)) (hK : K.card = k + 2) (i : Fin (k + 1)) : Prop :=
  (rankElt K i.val (by rw [hK]; omega) ∈ A ↔ rankElt K (i.val + 1) (by rw [hK]; omega) ∈ A)

noncomputable instance {n k : ℕ} (K A : Finset (Fin n)) (hK : K.card = k + 2) (i : Fin (k + 1)) :
    Decidable (sameCol K A hK i) := by unfold sameCol; infer_instance

/-- Number of same-colour gaps of size 2. -/
noncomputable def gsame {n k : ℕ} (K A : Finset (Fin n)) (hK : K.card = k + 2) : ℝ :=
  ((univ.filter (fun i : Fin (k + 1) =>
      typeOf (Llab (k := k + 1) K) i.succ = 2 ∧ sameCol K A hK i)).card : ℝ)

noncomputable def bndQ {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : ℝ :=
  if ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i then (n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5)
  else if typeC k L K then ((k : ℝ) + 3) / (n : ℝ) ^ k
  else 5 * (L : ℝ) / (n : ℝ) ^ (k + 1) + (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4)

theorem card_erase_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (((univ : Finset G).erase 0).card : ℝ) = (Fintype.card G : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem per_KA_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (k L : ℕ)
    (H1 : (6 * ((k : ℝ) + 2) + 3) * Real.log (n + 1) ≤ L)
    (H2 : 3 * ((k + 2) * ((k + 2) * (L + 1))) ≤ n) (K A : Finset (Fin n)) (hK : K.card = k + 2) :
    |∑ u ∈ (univ : Finset G).erase 0, ratioT e K (shiftTarget K hK (phiA A u))
        - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
        - ((n : ℝ) - 1) * deltaj e 2 * gsame K A hK / (n : ℝ) ^ (k + 1)| ≤ bndQ k L K := by
  classical
  have hcard : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  obtain ⟨hn1, hL3, hnL⟩ := setup_facts H1 H2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : 2 ≤ n := by omega
  have hNk : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  have hNk' : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hcardU : (((univ : Finset G).erase 0).card : ℝ) = (n : ℝ) - 1 := by
    rw [card_erase_zero, hcard]
  set w := typeOf (Llab (k := k + 1) K) with hwdef
  have hwe : ∀ x, w x = typeOf (Llab (k := k + 1) K) x := fun x => rfl
  have hwsum : ∑ i, w i = n := typeOf_sum _
  have hwpos : ∀ i, 0 < w i := Llab_classes_nonempty K hK
  set gs := gsame K A hK with hgs
  have hgs0 : 0 ≤ gs := by rw [hgs, gsame]; positivity
  have hgsk : gs ≤ (k : ℝ) + 1 := by
    rw [hgs, gsame]
    have : (univ.filter (fun i : Fin (k + 1) => w i.succ = 2 ∧ sameCol K A hK i)).card ≤ k + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hδ2 := abs_delta_two_le e hn2
  set r : G → ℝ := fun u => ratioT e K (shiftTarget K hK (phiA A u)) with hr
  have hr0 : ∀ u, 0 ≤ r u := fun u => by
    simp only [hr, ratioT]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmain : ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1) = ∑ u ∈ (univ : Finset G).erase 0, 1 / (n : ℝ) ^ (k + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardU]; ring
  unfold bndQ
  split_ifs with hA hC
  · -- all classes large
    have hg0 : gs = 0 := by
      rw [hgs, gsame]; norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi; have := hA i.succ; omega
    rw [hg0, mul_zero, zero_div, sub_zero, hmain, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ (univ : Finset G).erase 0, (r u - 1 / (n : ℝ) ^ (k + 1))|
        ≤ ∑ u ∈ (univ : Finset G).erase 0, |r u - 1 / (n : ℝ) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ (univ : Finset G).erase 0, 1 / ((n : ℝ) + 1) ^ (2 * k + 5) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          exact le_trans (collision_large_t hn1 hcard e K hK hA _) (large_exp_bound n k L H1)
      _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) ^ (2 * k + 5) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardU]; ring
      _ ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  · -- class 0 small or two small gaps
    have hr2 : ∀ u, r u ≤ 2 / (n : ℝ) ^ (k + 1) := by
      intro u
      have hL4 := lemma4_t (k := k + 1) (L := L) e w hwsum hwpos H2 (by push_cast; nlinarith [Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ) + 1 by linarith)])
        (shiftTarget K hK (phiA A u))
      have hc : (0 : ℝ) < cnt n (k + 2) w := by exact_mod_cast cnt_pos n (k + 2) hn1 w hwsum
      simp only [hr, ratioT]
      rw [div_le_iff₀ hc]; linarith [hL4]
    have hQ0 : 0 ≤ ∑ u ∈ (univ : Finset G).erase 0, r u := Finset.sum_nonneg (fun u _ => hr0 u)
    have hQ2 : ∑ u ∈ (univ : Finset G).erase 0, r u ≤ 2 / (n : ℝ) ^ k := by
      calc ∑ u ∈ (univ : Finset G).erase 0, r u ≤ ∑ _u ∈ (univ : Finset G).erase 0, 2 / (n : ℝ) ^ (k + 1) :=
            Finset.sum_le_sum (fun u _ => hr2 u)
        _ = ((n : ℝ) - 1) * (2 / (n : ℝ) ^ (k + 1)) := by rw [Finset.sum_const, nsmul_eq_mul, hcardU]
        _ ≤ 2 / (n : ℝ) ^ k := by
            rw [pow_succ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hNk']
            nlinarith [pow_pos hN k]
    have hm1 : ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1) ≤ 1 / (n : ℝ) ^ k := by
      rw [pow_succ, div_le_div_iff₀ (by positivity) hNk']; nlinarith [pow_pos hN k]
    have hm0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1) := div_nonneg (by linarith) hNk.le
    have hdt : |((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1)| ≤ ((k : ℝ) + 1) / (n : ℝ) ^ k := by
      rw [abs_div, abs_of_pos hNk, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1),
        abs_of_nonneg hgs0]
      calc ((n : ℝ) - 1) * |deltaj e 2| * gs / (n : ℝ) ^ (k + 1)
          ≤ ((n : ℝ) - 1) * 1 * ((k : ℝ) + 1) / (n : ℝ) ^ (k + 1) := by
            apply div_le_div_of_nonneg_right _ hNk.le
            apply mul_le_mul (mul_le_mul_of_nonneg_left hδ2 (by linarith)) hgsk hgs0 (by linarith)
        _ = ((k : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)) := by ring
        _ ≤ ((k : ℝ) + 1) * (1 / (n : ℝ) ^ k) := mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = ((k : ℝ) + 1) / (n : ℝ) ^ k := by ring
    have h1 : |∑ u ∈ (univ : Finset G).erase 0, r u - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)| ≤ 2 / (n : ℝ) ^ k := by
      rw [abs_le]; constructor
      · have : 1 / (n : ℝ) ^ k ≤ 2 / (n : ℝ) ^ k := div_le_div_of_nonneg_right (by norm_num) hNk'.le
        linarith
      · linarith
    calc _ ≤ |∑ u ∈ (univ : Finset G).erase 0, r u - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)|
          + |((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1)| := abs_sub _ _
      _ ≤ 2 / (n : ℝ) ^ k + ((k : ℝ) + 1) / (n : ℝ) ^ k := add_le_add h1 hdt
      _ = ((k : ℝ) + 3) / (n : ℝ) ^ k := by ring
  · -- exactly one small gap
    push Not at hA
    obtain ⟨i0, hi0L⟩ := hA
    unfold typeC at hC
    have hw0 : L ≤ w 0 := by
      by_contra h; push Not at h; exact hC (Or.inl h)
    have hi00 : i0 ≠ 0 := by intro h; rw [h] at hi0L; omega
    have huniq : ∀ l, l ≠ i0 → L ≤ w l := by
      intro l hl
      by_contra h; push Not at h
      by_cases hl0 : l = 0
      · rw [hl0] at h; omega
      · exact hC (Or.inr ⟨i0, l, Ne.symm hl, hi00, hl0, hi0L, h⟩)
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hi00
    set j := w i.succ with hj
    have hj1 : 1 ≤ j := hwpos _
    have hjn : 4 * j ≤ n := by have := hwe i.succ; have := hwe 0; omega
    have hs : j ≤ n - j := by omega
    have hm0' : 0 < n - j := by omega
    have hB := small_exp_bound n k L j H1 hj1 hjn
    -- per u
    have hper : ∀ u, |r u - pjt e j (shiftTarget K hK (phiA A u) i) / (n : ℝ) ^ k| ≤ 1 / ((n : ℝ) + 1) ^ (k + 4) := by
      intro u
      have hSS := single_small_t (k := k) e w hwsum i.succ (Fin.succ_ne_zero i) L huniq hs hm0'
        (shiftTarget K hK (phiA A u))
      rw [Fin.pred_succ] at hSS
      refine le_trans hSS ?_
      have hp1 := pjt_le_one e j (shiftTarget K hK (phiA A u) i)
      have hp0 := pjt_nonneg e j (shiftTarget K hK (phiA A u) i)
      calc pjt e j (shiftTarget K hK (phiA A u) i) * (((n - j : ℕ) : ℝ) + 1) ^ (k + 1) *
            Real.exp (-((L : ℝ) / (n - j : ℕ) * (((n - j : ℕ) : ℝ) - ((n - (n - j) : ℕ) : ℝ))) / 2)
          = pjt e j (shiftTarget K hK (phiA A u) i) * ((((n - j : ℕ) : ℝ) + 1) ^ (k + 1) *
            Real.exp (-((L : ℝ) / (n - j : ℕ) * (((n - j : ℕ) : ℝ) - ((n - (n - j) : ℕ) : ℝ))) / 2)) := by ring
        _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ (k + 4)) := mul_le_mul hp1 hB (by positivity) (by norm_num)
        _ = _ := one_mul _
    set S := ∑ u ∈ (univ : Finset G).erase 0, pjt e j (shiftTarget K hK (phiA A u) i) with hS
    have hQS : |∑ u ∈ (univ : Finset G).erase 0, r u - S / (n : ℝ) ^ k| ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4) := by
      rw [hS, Finset.sum_div, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ u ∈ (univ : Finset G).erase 0, |r u - pjt e j (shiftTarget K hK (phiA A u) i) / (n : ℝ) ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ (univ : Finset G).erase 0, 1 / ((n : ℝ) + 1) ^ (k + 4) := Finset.sum_le_sum (fun u _ => hper u)
        _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) ^ (k + 4) := by rw [Finset.sum_const, nsmul_eq_mul, hcardU]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    -- the colour of the small gap
    have hpj : pjt e j 0 = pj e j := rfl
    have hδj : deltaj e j = (n : ℝ) * pjt e j 0 - 1 := by rw [hpj, deltaj]
    have hδj1 := abs_delta_le_one e j hj1 hjn
    have hmainS : |S / (n : ℝ) ^ k - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
        - ((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1)| ≤ 5 * (L : ℝ) / (n : ℝ) ^ (k + 1) := by
      have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      have hnk : (n : ℝ) ^ (k + 1) = (n : ℝ) ^ k * n := by ring
      by_cases hsame : sameCol K A hK i
      · unfold sameCol at hsame
        have hS' : S = ((n : ℝ) - 1) * pjt e j 0 := by
          rw [hS, Finset.sum_congr rfl (fun u _ => by rw [shiftTarget_phiA, if_pos hsame]),
            Finset.sum_const, nsmul_eq_mul, hcardU]
        have hgsj : gs = if j = 2 then 1 else 0 := by
          rw [hgs, gsame]
          have : univ.filter (fun l : Fin (k + 1) => w l.succ = 2 ∧ sameCol K A hK l)
              = if j = 2 then {i} else ∅ := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hj2
            · rw [Finset.mem_singleton]
              constructor
              · rintro ⟨hl2, _⟩
                by_contra hli
                have := huniq l.succ (fun h => hli (Fin.succ_injective _ h)); omega
              · intro hli; rw [hli]; exact ⟨by rw [← hj]; exact hj2, hsame⟩
            · simp only [Finset.notMem_empty, iff_false, not_and]
              intro hl2 _
              by_cases hli : l = i
              · rw [hli, ← hj] at hl2; exact hj2 hl2
              · have := huniq l.succ (fun h => hli (Fin.succ_injective _ h)); omega
          rw [this]; split_ifs <;> simp
        have hexpr : S / (n : ℝ) ^ k - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
            - ((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1)
            = ((n : ℝ) - 1) * (deltaj e j - deltaj e 2 * gs) / (n : ℝ) ^ (k + 1) := by
          rw [hS', hδj, hnk]; field_simp
        rw [hexpr, abs_div, abs_of_pos hNk, div_le_div_iff_of_pos_right hNk, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]
        rcases Nat.lt_or_ge j 3 with hj3 | hj3
        · interval_cases j
          · rw [hgsj, if_neg (by norm_num), mul_zero, sub_zero, delta_one e (by omega), abs_zero, mul_zero]
            positivity
          · rw [hgsj, if_pos rfl, mul_one, sub_self, abs_zero, mul_zero]
            positivity
        · rw [hgsj, if_neg (by omega), mul_zero, sub_zero]
          obtain ⟨m, hm⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
          have hdb := delta_bound e m (by omega)
          rw [← hm] at hdb
          have hmL : (m : ℝ) + 2 ≤ L := by
            have : m + 2 ≤ L := by have := hwe i.succ; omega
            exact_mod_cast this
          have h4 : |deltaj e j| ≤ 4 * (L : ℝ) / n :=
            le_trans hdb (div_le_div_of_nonneg_right (by linarith) hN.le)
          calc ((n : ℝ) - 1) * |deltaj e j| ≤ (n : ℝ) * (4 * (L : ℝ) / n) :=
                mul_le_mul (by linarith) h4 (abs_nonneg _) hN.le
            _ = 4 * L := by field_simp
            _ ≤ 5 * L := by linarith
      · unfold sameCol at hsame
        have hS' : S = 1 - pjt e j 0 := by
          rw [hS]
          by_cases hxA : rankElt K i.val (by rw [hK]; omega) ∈ A
          · rw [Finset.sum_congr rfl (fun u _ => by rw [shiftTarget_phiA, if_neg hsame, if_pos hxA])]
            exact sum_pjt_ne e j (by omega)
          · rw [Finset.sum_congr rfl (fun u _ => by rw [shiftTarget_phiA, if_neg hsame, if_neg hxA])]
            exact sum_pjt_neg_ne e j (by omega)
        have hgs0' : gs = 0 := by
          rw [hgs, gsame]; norm_cast
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro l _ ⟨hl2, hls⟩
          by_cases hli : l = i
          · rw [hli] at hls; exact hsame hls
          · have := huniq l.succ (fun h => hli (Fin.succ_injective _ h)); have := hwe l.succ; have := hwe i.succ; omega
        have hexpr : S / (n : ℝ) ^ k - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
            - ((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1) = -deltaj e j / (n : ℝ) ^ (k + 1) := by
          rw [hS', hgs0', hδj, hnk]; field_simp; ring
        rw [hexpr, abs_div, abs_of_pos hNk, abs_neg]
        apply div_le_div_of_nonneg_right _ hNk.le
        linarith
    calc _ = |(∑ u ∈ (univ : Finset G).erase 0, r u - S / (n : ℝ) ^ k)
            + (S / (n : ℝ) ^ k - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
              - ((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1))| := by ring_nf
      _ ≤ |∑ u ∈ (univ : Finset G).erase 0, r u - S / (n : ℝ) ^ k|
            + |S / (n : ℝ) ^ k - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
              - ((n : ℝ) - 1) * deltaj e 2 * gs / (n : ℝ) ^ (k + 1)| := abs_add_le _ _
      _ ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4) + 5 * (L : ℝ) / (n : ℝ) ^ (k + 1) := add_le_add hQS hmainS
      _ = _ := by ring

#print axioms per_KA_bound

/-! ### Summing the per-colouring estimate -/

theorem card_one_side {n : ℕ} (K : Finset (Fin n)) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) (a : ℕ) :
    ((K.powersetCard (a + 1)).filter (fun A => x ∈ A ∧ y ∉ A)).card = (K.card - 2).choose a := by
  classical
  have hK' : ((K.erase x).erase y).card = K.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_of_mem hx]; omega
  rw [← hK', ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun A => A.erase x) (fun B => insert x B) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    obtain ⟨⟨hAK, hAc⟩, hxA, hyA⟩ := hA
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      have hzx := Finset.ne_of_mem_erase hz
      have hzA := Finset.mem_of_mem_erase hz
      exact Finset.mem_erase.mpr ⟨fun h => hyA (h ▸ hzA), Finset.mem_erase.mpr ⟨hzx, hAK hzA⟩⟩
    · rw [Finset.card_erase_of_mem hxA, hAc]; rfl
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
    obtain ⟨hBK, hBc⟩ := hB
    have hxB : x ∉ B := fun h => by
      have := hBK h; simp at this
    have hyB : y ∉ B := fun h => by
      have := hBK h; simp at this
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]; exact hx
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBK h))
    · rw [Finset.card_insert_of_notMem hxB, hBc]
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hxy h.symm
      · exact hyB h
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter] at hA
    exact Finset.insert_erase hA.2.1
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => by
      have := hB.1 h; simp at this
    exact Finset.erase_insert hxB

theorem card_same_side {n : ℕ} (K : Finset (Fin n)) {x y : Fin n} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) (a : ℕ) :
    (((K.powersetCard (a + 1)).filter (fun A => (x ∈ A ↔ y ∈ A))).card : ℝ)
      = (K.card.choose (a + 1) : ℝ) - 2 * ((K.card - 2).choose a : ℝ) := by
  classical
  have h1 := card_one_side K hx hy hxy a
  have h2 := card_one_side K hy hx (Ne.symm hxy) a
  set P := K.powersetCard (a + 1)
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun A => (x ∈ A ↔ y ∈ A))
  have hnot : P.filter (fun A => ¬ (x ∈ A ↔ y ∈ A))
      = P.filter (fun A => x ∈ A ∧ y ∉ A) ∪ P.filter (fun A => y ∈ A ∧ x ∉ A) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint (P.filter (fun A => x ∈ A ∧ y ∉ A)) (P.filter (fun A => y ∈ A ∧ x ∉ A)) := by
    rw [Finset.disjoint_filter]; tauto
  rw [hnot, Finset.card_union_of_disjoint hdisj, h1, h2, Finset.card_powersetCard] at hsplit
  have : ((P.filter (fun A => (x ∈ A ↔ y ∈ A))).card : ℝ) + 2 * ((K.card - 2).choose a : ℝ)
      = (K.card.choose (a + 1) : ℝ) := by
    rw [← hsplit]; push_cast; ring
  linarith

theorem card_gap_two_succ {n k : ℕ} (K : Finset (Fin n)) :
    ((univ.filter (fun i : Fin (k + 1) => typeOf (Llab (k := k + 1) K) i.succ = 2)).card : ℝ)
      = gK k K := by
  classical
  unfold gK
  congr 1
  apply Finset.card_bij (fun i _ => i.succ)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨Fin.succ_ne_zero i, hi⟩
  · intro i _ j _ h; exact Fin.succ_injective _ h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hb.1
    exact ⟨i, by simpa using hb.2, rfl⟩

theorem rankElt_ne {n : ℕ} (K : Finset (Fin n)) (j : ℕ) (h1 : j < K.card) (h2 : j + 1 < K.card) :
    rankElt K j h1 ≠ rankElt K (j + 1) h2 := by
  intro h
  have a := rankElt_cnt K j h1
  have b := rankElt_cnt K (j + 1) h2
  rw [h] at a; omega

theorem sum_gsame {n k : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 2) (a : ℕ) :
    ∑ A ∈ K.powersetCard (a + 1), gsame K A hK
      = (((k + 2).choose (a + 1) : ℝ) - 2 * (k.choose a : ℝ)) * gK k K := by
  classical
  unfold gsame
  have hc : ∀ A : Finset (Fin n), ((univ.filter (fun i : Fin (k + 1) =>
      typeOf (Llab (k := k + 1) K) i.succ = 2 ∧ sameCol K A hK i)).card : ℝ)
      = ∑ i : Fin (k + 1), (if typeOf (Llab (k := k + 1) K) i.succ = 2 then
          (if sameCol K A hK i then (1 : ℝ) else 0) else 0) := by
    intro A
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : typeOf (Llab (k := k + 1) K) i.succ = 2 <;>
      by_cases h2 : sameCol K A hK i <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun A _ => hc A), Finset.sum_comm, ← card_gap_two_succ K,
    Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h1 : typeOf (Llab (k := k + 1) K) i.succ = 2
  · simp only [h1, if_true, mul_one]
    rw [Finset.sum_boole]
    unfold sameCol
    rw [card_same_side K (rankElt_mem K _ _) (rankElt_mem K _ _) (rankElt_ne K _ _ _) a, hK]
    simp
  · simp [h1]

theorem bndQ_le {n : ℕ} (k L : ℕ) (hn : 1 ≤ n) (K : Finset (Fin n)) :
    bndQ k L K ≤ 5 / 4 * ((n : ℝ) * bndK k L K) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold bndQ bndK
  split_ifs
  · rw [mul_one_div]
    have : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5) := by positivity
    linarith
  · have : ((k : ℝ) + 3) / (n : ℝ) ^ k = (n : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; field_simp
    rw [this]
    have : (0 : ℝ) ≤ (n : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ (k + 1)) := by positivity
    linarith
  · have h1 : (n : ℝ) * (4 * (L : ℝ) / (n : ℝ) ^ (k + 2)) = 4 * (L : ℝ) / (n : ℝ) ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]; field_simp
    have h2 : (n : ℝ) * (1 / ((n : ℝ) + 1) ^ (k + 4)) = (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4) := by ring
    rw [mul_add, h1, h2]
    have : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4) := by positivity
    have : (0 : ℝ) ≤ (L : ℝ) / (n : ℝ) ^ (k + 1) := by positivity
    have e : 5 * (L : ℝ) / (n : ℝ) ^ (k + 1) = 5 * ((L : ℝ) / (n : ℝ) ^ (k + 1)) := by ring
    have e' : 4 * (L : ℝ) / (n : ℝ) ^ (k + 1) = 4 * ((L : ℝ) / (n : ℝ) ^ (k + 1)) := by ring
    rw [e, e']; linarith

theorem choose_pow_le_fact (n j : ℕ) :
    (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n

theorem sum_bndQ_le {n : ℕ} (k L : ℕ) (hn1 : 1 ≤ n) (hL1 : (1 : ℝ) ≤ L) :
    ∑ K ∈ (univ : Finset (Fin n)).powersetCard (k + 2), bndQ k L K
      ≤ (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ) := by
  classical
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  set PA := P.filter (fun K => ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i) with hPA
  set PC := (P.filter (fun K => ¬ ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i)).filter
    (fun K => typeC k L K) with hPC
  set PB := (P.filter (fun K => ¬ ∀ i, L ≤ typeOf (Llab (k := k + 1) K) i)).filter
    (fun K => ¬ typeC k L K) with hPB
  have hsum : ∑ K ∈ P, bndQ k L K = PA.card * ((n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5))
      + (PC.card * (((k : ℝ) + 3) / (n : ℝ) ^ k)
      + PB.card * (5 * (L : ℝ) / (n : ℝ) ^ (k + 1) + (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4))) := by
    unfold bndQ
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
  -- numeric pieces
  have hch2 := choose_pow_le_fact n (k + 2)
  have hf2 : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hexp1 : (n.choose (k + 2) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1) ^ (k + 4)) ≤ 1 / (k.factorial : ℝ) := by
    have hp : (n : ℝ) ^ (k + 2) * (n : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 4) := by
      calc (n : ℝ) ^ (k + 2) * (n : ℝ) = (n : ℝ) ^ (k + 3) := by ring
        _ ≤ ((n : ℝ) + 1) ^ (k + 3) := pow_le_pow_left₀ hN.le (by linarith) _
        _ ≤ ((n : ℝ) + 1) ^ (k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
    calc (n.choose (k + 2) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1) ^ (k + 4))
        ≤ (n : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * ((n : ℝ) / ((n : ℝ) + 1) ^ (k + 4)) :=
          mul_le_mul_of_nonneg_right hch2 (by positivity)
      _ = ((n : ℝ) ^ (k + 2) * (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4)) / ((k + 2).factorial : ℝ) := by ring
      _ ≤ 1 / ((k + 2).factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_one (by positivity)]; exact hp
      _ ≤ 1 / (k.factorial : ℝ) := one_div_le_one_div_of_le hf hf2
  have hexp2 : (n.choose (k + 2) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5)) ≤ 1 / (k.factorial : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hexp1
    apply div_le_div_of_nonneg_left hN.le (by positivity)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hT2 : (((k * (k + 1) + 1) * L * L * n.choose k : ℕ) : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ k)
      ≤ ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / (k.factorial : ℝ) := by
    have hc := choose_div_pow_le_inv_fact n k hn1
    have hNk' : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hrw : (((k * (k + 1) + 1) * L * L * n.choose k : ℕ) : ℝ) * (((k : ℝ) + 3) / (n : ℝ) ^ k)
        = ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 * ((n.choose k : ℝ) / (n : ℝ) ^ k) := by
      push_cast; field_simp
    rw [hrw]
    calc ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 * ((n.choose k : ℝ) / (n : ℝ) ^ k)
        ≤ ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 * (1 / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hT3 : (((k + 1) * L * n.choose (k + 1) : ℕ) : ℝ) * (5 * (L : ℝ) / (n : ℝ) ^ (k + 1))
      ≤ 5 * (L : ℝ) ^ 2 / (k.factorial : ℝ) := by
    have hc := choose_div_pow_le_inv_fact n (k + 1) hn1
    rw [Nat.factorial_succ] at hc
    have hrw : (((k + 1) * L * n.choose (k + 1) : ℕ) : ℝ) * (5 * (L : ℝ) / (n : ℝ) ^ (k + 1))
        = 5 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 * ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1)) := by
      push_cast; field_simp
    rw [hrw]
    push_cast at hc
    calc 5 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 * ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1))
        ≤ 5 * ((k : ℝ) + 1) * (L : ℝ) ^ 2 * (1 / (((k : ℝ) + 1) * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by field_simp
  rw [hsum]
  have hc1 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (2 * k + 5) := by positivity
  have hc2 : 0 ≤ ((k : ℝ) + 3) / (n : ℝ) ^ k := by positivity
  have hc3a : 0 ≤ 5 * (L : ℝ) / (n : ℝ) ^ (k + 1) := by positivity
  have hc3b : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) ^ (k + 4) := by positivity
  have e1 := le_trans (mul_le_mul_of_nonneg_right hPAc hc1) hexp2
  have e2 := le_trans (mul_le_mul_of_nonneg_right hPCc hc2) hT2
  have e3 := le_trans (mul_le_mul_of_nonneg_right hPBc hc3a) hT3
  have e4 := le_trans (mul_le_mul_of_nonneg_right hPBc' hc3b) hexp1
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have h2 : 2 / (k.factorial : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hf.le
  have hsplit : (((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ)
      = ((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) * (L : ℝ) ^ 2 / (k.factorial : ℝ)
        + 5 * (L : ℝ) ^ 2 / (k.factorial : ℝ) + 2 * (L : ℝ) ^ 2 / (k.factorial : ℝ) := by ring
  have h11 : 1 / (k.factorial : ℝ) + 1 / (k.factorial : ℝ) = 2 / (k.factorial : ℝ) := by ring
  rw [hsplit, mul_add (PB.card : ℝ)]
  linarith

/-- **Theorem 3, per-(a,b) estimate.** The Lean arguments `a b` stand for the paper's `a+1, b+1`;
    put `k = a+b`. Under the same hypotheses as Theorem 2,
    `E F_{a+1,b+1} = C(n,k+2) C(k+2,a+1) (n-1)/n^{k+1}
       - (t-1)(C(k+2,a+1) - 2 C(k,a)) (n-2) C(n-3,k)/n^{k+1} + E`,
    with `|E| ≤ C(k+2,a+1) c_k L²/k!` and `c_k = (k²+k+1)(k+3)+7`. -/
theorem EF_second (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (a b L : ℕ)
    (H1 : (6 * (((a + b : ℕ) : ℝ) + 2) + 3) * Real.log (Fintype.card G + 1) ≤ L)
    (H2 : 3 * ((a + b + 2) * ((a + b + 2) * (L + 1))) ≤ Fintype.card G) :
    |EF G (Fintype.card G) (a + 1) (b + 1)
        - ((Fintype.card G).choose (a + b + 2) : ℝ) * ((a + b + 2).choose (a + 1) : ℝ)
            * ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) ^ (a + b + 1)
        + ((tcount G : ℝ) - 1) * (((a + b + 2).choose (a + 1) : ℝ) - 2 * ((a + b).choose a : ℝ))
            * (((Fintype.card G - 2 : ℕ) : ℝ) * ((Fintype.card G - 3).choose (a + b) : ℝ))
            / (Fintype.card G : ℝ) ^ (a + b + 1)|
      ≤ ((a + b + 2).choose (a + 1) : ℝ) *
          (((((a + b : ℕ) : ℝ) ^ 2 + ((a + b : ℕ) : ℝ) + 1) * (((a + b : ℕ) : ℝ) + 3) + 7) * (L : ℝ) ^ 2
            / ((a + b).factorial : ℝ)) := by
  classical
  set n := Fintype.card G with hndef
  set k := a + b with hk
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  obtain ⟨hn1, hL3, hnL⟩ := setup_facts H1 H2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : 2 ≤ n := by omega
  have hNk : (0 : ℝ) < (n : ℝ) ^ (k + 1) := by positivity
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  set P := (univ : Finset (Fin n)).powersetCard (k + 2) with hPdef
  have hP : (P.card : ℝ) = n.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  set c := ((k + 2).choose (a + 1) : ℝ) with hc
  set d := ((k + 2).choose (a + 1) : ℝ) - 2 * (k.choose a : ℝ) with hd
  have hab : a + 1 + (b + 1) = k + 2 := by omega
  -- per K
  have hKterm : ∀ K ∈ P, |∑ A ∈ K.powersetCard (a + 1), Qshift (G := G) n K A
      - c * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1))
      - ((n : ℝ) - 1) * deltaj e 2 * (d * gK k K) / (n : ℝ) ^ (k + 1)| ≤ c * bndQ k L K := by
    intro K hKP
    have hK : K.card = k + 2 := (Finset.mem_powersetCard.mp hKP).2
    have hcardA : ((K.powersetCard (a + 1)).card : ℝ) = c := by
      rw [Finset.card_powersetCard, hK]
    have heq : ∑ A ∈ K.powersetCard (a + 1), Qshift (G := G) n K A
        - c * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1))
        - ((n : ℝ) - 1) * deltaj e 2 * (d * gK k K) / (n : ℝ) ^ (k + 1)
        = ∑ A ∈ K.powersetCard (a + 1),
          (∑ u ∈ (univ : Finset G).erase 0, ratioT e K (shiftTarget K hK (phiA A u))
            - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
            - ((n : ℝ) - 1) * deltaj e 2 * gsame K A hK / (n : ℝ) ^ (k + 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardA,
        ← Finset.sum_div, ← Finset.mul_sum, sum_gsame K hK a,
        Finset.sum_congr rfl (fun A _ => Qshift_eq (k := k + 1) e K A hK)]
    rw [heq]
    calc _ ≤ ∑ A ∈ K.powersetCard (a + 1),
          |∑ u ∈ (univ : Finset G).erase 0, ratioT e K (shiftTarget K hK (phiA A u))
            - ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
            - ((n : ℝ) - 1) * deltaj e 2 * gsame K A hK / (n : ℝ) ^ (k + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ K.powersetCard (a + 1), bndQ k L K :=
          Finset.sum_le_sum (fun A _ => per_KA_bound e k L (by rw [hk]; exact_mod_cast H1)
            (by rw [hk]; exact H2) K A hK)
      _ = c * bndQ k L K := by rw [Finset.sum_const, nsmul_eq_mul, hcardA]
  have hsumeq : ∑ K ∈ P, (∑ A ∈ K.powersetCard (a + 1), Qshift (G := G) n K A
      - c * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1))
      - ((n : ℝ) - 1) * deltaj e 2 * (d * gK k K) / (n : ℝ) ^ (k + 1))
      = EF G n (a + 1) (b + 1) - (n.choose (k + 2) : ℝ) * c * ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) * d * (((n - 2 : ℕ) : ℝ) * ((n - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1) := by
    rw [EF_eq_sum G n (a + 1) (b + 1) (by omega) (by omega), hab,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hP,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, sum_gK k hn2, delta_two e hn2]
    field_simp
    ring
  have hbq : ∑ K ∈ P, c * bndQ k L K ≤ c *
      ((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ)) := by
    rw [← Finset.mul_sum]
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    exact mul_le_mul_of_nonneg_left (sum_bndQ_le k L hn1 hL1) hc0
  rw [← hsumeq]
  calc _ ≤ ∑ K ∈ P, |∑ A ∈ K.powersetCard (a + 1), Qshift (G := G) n K A
      - c * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1))
      - ((n : ℝ) - 1) * deltaj e 2 * (d * gK k K) / (n : ℝ) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ P, c * bndQ k L K := Finset.sum_le_sum hKterm
    _ ≤ _ := by push_cast; exact hbq

#print axioms EF_second

end LevConjecture
