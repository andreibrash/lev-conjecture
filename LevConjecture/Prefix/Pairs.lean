import LevConjecture.Variance
import LevConjecture.Prefix.Second

/-!
# Prefix, part 3: the pair moments for the first `m` steps

Two-variable Bonferroni for `Z_m = #{g : g ∉ {S_1, …, S_m}}` and the second-order estimate of
`E F_{a,b}^{(m)}` (`EFP_second`), reusing the per-coloured-set bound `per_KA_bound`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace Prefix

variable {m : ℕ}

theorem bndQ_nonneg {n : ℕ} (k L : ℕ) (K : Finset (Fin n)) : 0 ≤ bndQ k L K := by
  unfold bndQ; split_ifs <;> positivity

/-- Number of group elements never hit by a partial sum. -/
def ZfreeP {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (σ : Fin n → G) (m : ℕ) : ℕ :=
  (univ.filter (fun g => HcountP σ m g = 0)).card

theorem ZfreeP_add_NdistP {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) : ZfreeP σ m + NdistP σ m = Fintype.card G := by
  rw [ZfreeP, NdistP_eq, ← Finset.card_univ]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext g
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  · rw [Finset.disjoint_filter]; intro g _ h1 h2; omega

/-- The pair moment `F_{a,b}(σ) = Σ_{g ≠ g'} C(H_g, a) C(H_{g'}, b)`. -/
def FabP {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (σ : Fin n → G)
    (m a b : ℕ) : ℕ :=
  ∑ g, ∑ g', if g ≠ g' then (HcountP σ m g).choose a * (HcountP σ m g').choose b else 0



/-- **Two-variable Bonferroni (pointwise).**
    `|Z(Z-1) - Σ_{a,b ≤ R} (-1)^{a+b} F_{a,b}| ≤ 2(|G|-1) A_{R+1} + F_{R+1,R+1}`. -/
theorem pointwise_pair_bonferroniP {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (R : ℕ) :
    |((ZfreeP σ m : ℝ) * ((ZfreeP σ m : ℝ) - 1))
        - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (FabP σ m a b : ℝ)|
      ≤ 2 * ((Fintype.card G : ℝ) - 1) * (AcountP σ m (R + 1) : ℝ) + (FabP σ m (R + 1) (R + 1) : ℝ) := by
  classical
  set z : G → ℝ := fun g => if HcountP σ m g = 0 then 1 else 0 with hz
  set T : G → ℝ := fun g => Ttrunc R (HcountP σ m g) with hT
  set c : G → ℝ := fun g => ((HcountP σ m g).choose (R + 1) : ℝ) with hc
  have hZ : (ZfreeP σ m : ℝ) = ∑ g, z g := by
    rw [ZfreeP, Finset.card_filter]; push_cast; rfl
  -- Z(Z-1) as a sum over ordered pairs of distinct elements
  have hpair : (ZfreeP σ m : ℝ) * ((ZfreeP σ m : ℝ) - 1) = ∑ g, ∑ g', if g ≠ g' then z g * z g' else 0 := by
    have h1 : ∀ g, ∑ g', (if g ≠ g' then z g * z g' else 0) = z g * (∑ g', z g') - z g * z g := by
      intro g
      rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
      simp only [ne_eq, not_true_eq_false, if_false, add_zero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g), add_sub_cancel_right]
      refine Finset.sum_congr rfl (fun g' hg' => ?_)
      rw [if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZ]
    have hzz : ∀ g, z g * z g = z g := by intro g; simp only [hz]; split_ifs <;> norm_num
    simp_rw [hzz]; rw [← hZ]; ring
  -- the truncated double sum
  have hinner : ∀ g g', (if g ≠ g' then T g * T g' else 0)
      = ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) *
          (if g ≠ g' then ((HcountP σ m g).choose a : ℝ) * ((HcountP σ m g').choose b : ℝ) else 0) := by
    intro g g'
    split_ifs
    · simp only [hT, Ttrunc]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    · simp
  have hdouble : ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (FabP σ m a b : ℝ)
      = ∑ g, ∑ g', if g ≠ g' then T g * T g' else 0 := by
    set f : ℕ → ℕ → G → G → ℝ := fun a b g g' => (-1 : ℝ) ^ (a + b) *
      (if g ≠ g' then ((HcountP σ m g).choose a : ℝ) * ((HcountP σ m g').choose b : ℝ) else 0) with hf
    calc ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (FabP σ m a b : ℝ)
        = ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ g, ∑ g', f a b g g' := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          simp only [FabP, hf]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ a ∈ range (R + 1), ∑ g, ∑ b ∈ range (R + 1), ∑ g', f a b g g' :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ g, ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ g', f a b g g' := Finset.sum_comm
      _ = ∑ g, ∑ a ∈ range (R + 1), ∑ g', ∑ b ∈ range (R + 1), f a b g g' :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
      _ = ∑ g, ∑ g', ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), f a b g g' :=
          Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => (hinner g g').symm))
  have hFR : (FabP σ m (R + 1) (R + 1) : ℝ) = ∑ g, ∑ g', if g ≠ g' then c g * c g' else 0 := by
    simp only [FabP, hc]; push_cast
    refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => ?_))
    split_ifs <;> simp
  have hA : (AcountP σ m (R + 1) : ℝ) = ∑ g, c g := by
    rw [← sum_choose_HP σ m (R + 1) (by omega)]; push_cast; rfl
  rw [hpair, hdouble, ← Finset.sum_sub_distrib]
  have hterm : ∀ g g', |(if g ≠ g' then z g * z g' else 0) - (if g ≠ g' then T g * T g' else 0)|
      ≤ if g ≠ g' then c g + c g' + c g * c g' else 0 := by
    intro g g'
    split_ifs
    · have hz1 : ∀ g, |z g| ≤ 1 := fun g => by simp only [hz]; split_ifs <;> norm_num
      exact prod_close _ _ _ _ _ _ (hz1 g) (hz1 g') (Ttrunc_close R _) (Ttrunc_close R _)
    · simp
  calc |∑ g, ((∑ g', if g ≠ g' then z g * z g' else 0) - ∑ g', if g ≠ g' then T g * T g' else 0)|
      ≤ ∑ g, |(∑ g', if g ≠ g' then z g * z g' else 0) - ∑ g', if g ≠ g' then T g * T g' else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, ∑ g', (if g ≠ g' then c g + c g' + c g * c g' else 0) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun g' _ => hterm g g'))
    _ = ∑ g, ∑ g', (if g ≠ g' then c g else 0) + ∑ g, ∑ g', (if g ≠ g' then c g' else 0)
        + ∑ g, ∑ g', (if g ≠ g' then c g * c g' else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun g' _ => ?_)
        split_ifs <;> ring
    _ ≤ 2 * ((Fintype.card G : ℝ) - 1) * (AcountP σ m (R + 1) : ℝ) + (FabP σ m (R + 1) (R + 1) : ℝ) := by
        have hc0 : ∀ g, 0 ≤ c g := fun g => by simp only [hc]; positivity
        have e1 : ∑ g, ∑ g', (if g ≠ g' then c g else 0) = ((Fintype.card G : ℝ) - 1) * ∑ g, c g := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
          simp only [ne_eq, not_true_eq_false, if_false, add_zero]
          rw [Finset.sum_congr rfl (fun g' hg' => if_pos (Ne.symm (Finset.ne_of_mem_erase hg'))),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        have e2 : ∑ g, ∑ g', (if g ≠ g' then c g' else 0) = ((Fintype.card G : ℝ) - 1) * ∑ g, c g := by
          rw [Finset.sum_comm, ← e1]
          refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun g' _ => ?_))
          simp only [ne_comm]
        rw [e1, e2, ← hA, ← hFR]
        exact le_of_eq (by ring)

-- #print axioms pointwise_pair_bonferroni



noncomputable def EZZP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, ((ZfreeP (σ : Fin n → G) m : ℝ) * ((ZfreeP (σ : Fin n → G) m : ℝ) - 1)))
    / Fintype.card (Fin n ≃ G)

noncomputable def EFP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m a b : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (FabP (σ : Fin n → G) m a b : ℝ)) / Fintype.card (Fin n ≃ G)

/-- The variance of the number of distinct partial sums. -/
noncomputable def VarNP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ) : ℝ :=
  (∑ σ : Fin n ≃ G, (NdistP (σ : Fin n → G) m : ℝ) ^ 2) / Fintype.card (Fin n ≃ G) - ENP G n m ^ 2

theorem var_identityP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m : ℕ) :
    VarNP G (Fintype.card G) m = EZZP G (Fintype.card G) m + ((Fintype.card G : ℝ) - ENP G (Fintype.card G) m)
      - ((Fintype.card G : ℝ) - ENP G (Fintype.card G) m) ^ 2 := by
  set n := Fintype.card G
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    have : Nonempty (Fin n ≃ G) := ⟨(Fintype.equivFin G).symm⟩
    exact_mod_cast Fintype.card_pos
  have hZ : ∀ σ : Fin n ≃ G, (ZfreeP (σ : Fin n → G) m : ℝ) = n - NdistP (σ : Fin n → G) m := by
    intro σ
    have := ZfreeP_add_NdistP (m := m) (σ : Fin n → G)
    have h : (ZfreeP (σ : Fin n → G) m : ℝ) + NdistP (σ : Fin n → G) m = n := by exact_mod_cast this
    linarith
  unfold VarNP EZZP ENP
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

theorem averaged_pair_bonferroniP (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m : ℕ)
    (hne : Nonempty (Fin n ≃ G)) (R : ℕ) :
    |EZZP G n m - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * EFP G n m a b|
      ≤ 2 * ((Fintype.card G : ℝ) - 1) * CrP G n m (R + 1) + EFP G n m (R + 1) (R + 1) := by
  have hpos : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hsplit : EZZP G n m - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * EFP G n m a b
      = (∑ σ : Fin n ≃ G, (((ZfreeP (σ : Fin n → G) m : ℝ) * ((ZfreeP (σ : Fin n → G) m : ℝ) - 1))
          - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (FabP (σ : Fin n → G) m a b : ℝ)))
        / Fintype.card (Fin n ≃ G) := by
    rw [Finset.sum_sub_distrib, sub_div]
    congr 1
    simp only [EFP, Finset.mul_sum, Finset.sum_div]
    calc ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), ∑ σ : Fin n ≃ G,
          (-1 : ℝ) ^ (a + b) * ((FabP (σ : Fin n → G) m a b : ℝ) / Fintype.card (Fin n ≃ G))
        = ∑ a ∈ range (R + 1), ∑ σ : Fin n ≃ G, ∑ b ∈ range (R + 1),
          (-1 : ℝ) ^ (a + b) * ((FabP (σ : Fin n → G) m a b : ℝ) / Fintype.card (Fin n ≃ G)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ σ : Fin n ≃ G, ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1),
          (-1 : ℝ) ^ (a + b) * ((FabP (σ : Fin n → G) m a b : ℝ) / Fintype.card (Fin n ≃ G)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ =>
            Finset.sum_congr rfl (fun b _ => ?_)))
          ring
  rw [hsplit, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc _ ≤ ∑ σ : Fin n ≃ G, |((ZfreeP (σ : Fin n → G) m : ℝ) * ((ZfreeP (σ : Fin n → G) m : ℝ) - 1))
          - ∑ a ∈ range (R + 1), ∑ b ∈ range (R + 1), (-1 : ℝ) ^ (a + b) * (FabP (σ : Fin n → G) m a b : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Fin n ≃ G, (2 * ((Fintype.card G : ℝ) - 1) * (AcountP (σ : Fin n → G) m (R + 1) : ℝ)
          + (FabP (σ : Fin n → G) m (R + 1) (R + 1) : ℝ)) :=
        Finset.sum_le_sum (fun σ _ => pointwise_pair_bonferroniP (σ : Fin n → G) R)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, CrP, EFP]
        field_simp

theorem FabP_zero_left {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (b : ℕ) (hb : 1 ≤ b) :
    (FabP σ m 0 b : ℝ) = ((Fintype.card G : ℝ) - 1) * AcountP σ m b := by
  rw [← sum_choose_HP σ m b hb]
  unfold FabP
  push_cast
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g' _ => ?_)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g')]
  simp only [ne_eq, not_true_eq_false, if_false, add_zero]
  rw [Finset.sum_congr rfl (fun g hg => if_pos (Finset.ne_of_mem_erase hg)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem FabP_zero_right {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (a : ℕ) (ha : 1 ≤ a) :
    (FabP σ m a 0 : ℝ) = ((Fintype.card G : ℝ) - 1) * AcountP σ m a := by
  rw [← sum_choose_HP σ m a ha]
  unfold FabP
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

theorem FabP_zero_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) : (FabP σ m 0 0 : ℝ) = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) - 1) := by
  unfold FabP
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

-- #print axioms var_identity
-- #print axioms averaged_pair_bonferroni
-- #print axioms Fab_zero_zero

/-! ## Pairs of time sets -/


theorem FabP_eq_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    FabP σ m a b = ((((Tm n m).powersetCard a) ×ˢ ((Tm n m).powersetCard b)).filter
      (fun AB : Finset (Fin n) × Finset (Fin n) => TwoVal σ AB.1 AB.2)).card := by
  classical
  set fib : G → Finset (Fin n) := fun g => (Tm n m).filter (fun k => psum σ k = g) with hfib
  have hset : (((Tm n m).powersetCard a) ×ˢ ((Tm n m).powersetCard b)).filter
      (fun AB : Finset (Fin n) × Finset (Fin n) => TwoVal σ AB.1 AB.2)
      = Finset.biUnion (((univ : Finset G) ×ˢ (univ : Finset G)).filter (fun gg : G × G => gg.1 ≠ gg.2))
          (fun gg : G × G => ((fib gg.1).powersetCard a) ×ˢ ((fib gg.2).powersetCard b)) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists, hfib]
    constructor
    · rintro ⟨⟨⟨hAT, hA⟩, ⟨hBT, hB⟩⟩, h1, h2, h3⟩
      obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨psum σ x, psum σ y, h3 x hx y hy, ⟨?_, hA⟩, ⟨?_, hB⟩⟩
      · intro z hz; exact Finset.mem_filter.mpr ⟨hAT hz, h1 z hz x hx⟩
      · intro z hz; exact Finset.mem_filter.mpr ⟨hBT hz, h2 z hz y hy⟩
    · rintro ⟨g, g', hgg, ⟨hAs, hA⟩, ⟨hBs, hB⟩⟩
      have hAv : ∀ z ∈ A, psum σ z = g := fun z hz => (Finset.mem_filter.mp (hAs hz)).2
      have hBv : ∀ z ∈ B, psum σ z = g' := fun z hz => (Finset.mem_filter.mp (hBs hz)).2
      refine ⟨⟨⟨fun z hz => (Finset.mem_filter.mp (hAs hz)).1, hA⟩,
        ⟨fun z hz => (Finset.mem_filter.mp (hBs hz)).1, hB⟩⟩, fun x hx y hy => by rw [hAv x hx, hAv y hy],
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
    simp only [hfib, Finset.mem_filter] at e1 e2 e3 e4
    exact hne (Prod.ext (e1.2.symm.trans e2.2) (e3.2.symm.trans e4.2))
  rw [hset, Finset.card_biUnion hdisj, FabP]
  rw [← Finset.sum_product' (f := fun g g' => if g ≠ g' then (HcountP σ m g).choose a * (HcountP σ m g').choose b else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun gg _ => ?_)
  split_ifs
  · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]; rfl
  · rfl


/-- **`E F_{a,b}` as a sum over coloured sets of times.** -/
theorem EFP_eq_sum (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (n m a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    EFP G n m a b = ∑ K ∈ (Tm n m).powersetCard (a + b),
      ∑ A ∈ K.powersetCard a, Qshift (G := G) n K A := by
  classical
  set PAB := ((Tm n m).powersetCard a) ×ˢ ((Tm n m).powersetCard b) with hPAB
  have hswap : ∑ σ : Fin n ≃ G, FabP (σ : Fin n → G) m a b
      = ∑ AB ∈ PAB, (univ.filter (fun σ : Fin n ≃ G => TwoVal (σ : Fin n → G) AB.1 AB.2)).card := by
    simp_rw [FabP_eq_card _ m a b ha hb]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  unfold EFP
  rw [show (∑ σ : Fin n ≃ G, (FabP (σ : Fin n → G) m a b : ℝ)) = ((∑ σ : Fin n ≃ G, FabP (σ : Fin n → G) m a b : ℕ) : ℝ)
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
    obtain ⟨⟨⟨hAT, hA⟩, ⟨hBT, hB⟩⟩, hd⟩ := hAB
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨⟨Finset.union_subset hAT hBT, by rw [Finset.card_union_of_disjoint hd, hA, hB]⟩,
      Finset.subset_union_left, hA⟩
  · intro KA hKA
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hKA
    obtain ⟨⟨hKT, hK⟩, hsub, hA⟩ := hKA
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    refine ⟨⟨⟨hsub.trans hKT, hA⟩, ⟨Finset.sdiff_subset.trans hKT, ?_⟩⟩, Finset.disjoint_sdiff⟩
    rw [Finset.card_sdiff_of_subset hsub, hK, hA]; omega
  · intro AB hAB
    rw [Finset.mem_filter] at hAB
    exact Prod.ext rfl (Finset.union_sdiff_cancel_left hAB.2)
  · intro KA hKA
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hKA
    exact Sigma.ext (Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hKA.2).1) HEq.rfl
  · intro AB _; rfl


theorem EFP_second (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m a b L : ℕ)
    (hm : m ≤ Fintype.card G) (hm2 : 2 ≤ m)
    (H1 : (6 * (((a + b : ℕ) : ℝ) + 2) + 3) * Real.log (Fintype.card G + 1) ≤ L)
    (H2 : 3 * ((a + b + 2) * ((a + b + 2) * (L + 1))) ≤ Fintype.card G) :
    |EFP G (Fintype.card G) m (a + 1) (b + 1)
        - (m.choose (a + b + 2) : ℝ) * ((a + b + 2).choose (a + 1) : ℝ)
            * ((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ) ^ (a + b + 1)
        + ((tcount G : ℝ) - 1) * (((a + b + 2).choose (a + 1) : ℝ) - 2 * ((a + b).choose a : ℝ))
            * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose (a + b) : ℝ))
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
  set P := (Tm n m).powersetCard (k + 2) with hPdef
  have hP : (P.card : ℝ) = m.choose (k + 2) := by
    rw [hPdef, Finset.card_powersetCard, card_Tm hm]
  have hgsum : ∑ K ∈ P, gK k K = ((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ) := by
    have := sum_gap_twoP (n := n) (k := k) hm hm2
    unfold gK
    exact_mod_cast this
  set Pall := (univ : Finset (Fin n)).powersetCard (k + 2) with hPall
  have hPsub : P ⊆ Pall := by
    intro K hK
    rw [Finset.mem_powersetCard] at hK ⊢
    exact ⟨Finset.subset_univ _, hK.2⟩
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
      = EFP G n m (a + 1) (b + 1) - (m.choose (k + 2) : ℝ) * c * ((n : ℝ) - 1) / (n : ℝ) ^ (k + 1)
        + ((tcount G : ℝ) - 1) * d * (((m - 2 : ℕ) : ℝ) * ((m - 3).choose k : ℝ)) / (n : ℝ) ^ (k + 1) := by
    rw [EFP_eq_sum G n m (a + 1) (b + 1) (by omega) (by omega), hab,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hP,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, hgsum, delta_two e hn2]
    field_simp
    ring
  have hbq : ∑ K ∈ P, c * bndQ k L K ≤ c *
      ((((k : ℝ) ^ 2 + k + 1) * ((k : ℝ) + 3) + 7) * (L : ℝ) ^ 2 / (k.factorial : ℝ)) := by
    rw [← Finset.mul_sum]
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    exact mul_le_mul_of_nonneg_left (le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun K _ _ => bndQ_nonneg k L K))
      (sum_bndQ_le k L hn1 hL1)) hc0
  rw [← hsumeq]
  calc _ ≤ ∑ K ∈ P, |∑ A ∈ K.powersetCard (a + 1), Qshift (G := G) n K A
      - c * (((n : ℝ) - 1) / (n : ℝ) ^ (k + 1))
      - ((n : ℝ) - 1) * deltaj e 2 * (d * gK k K) / (n : ℝ) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ P, c * bndQ k L K := Finset.sum_le_sum hKterm
    _ ≤ _ := by push_cast; exact hbq


end Prefix
end LevConjecture
