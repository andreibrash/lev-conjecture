import LevConjecture.CLT.Avoidance

/-!
# CLT, part 6: the martingale part

* Part 1: the ghost points `S_{k-1} + σ j` (`j ≥ k-1`) and avoidance (`ghost_prob`).
* Part 2: the first two moments of `piK`, and `E (piK_k - q^{k-1})^2 → 0` uniformly.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-! ### Part 1: ghost points -/

theorem S_succ_eq_psum (σ : Fin n → G) (q : Fin n) : S σ (q.val + 1) = psum σ q := by
  unfold S psum
  congr 1

theorem mem_V_iff (σ : Fin n → G) (β : Fin n) (x : G) :
    x ∈ V σ (β.val + 1) ↔ ∃ q : Fin n, q ≤ β ∧ psum σ q = x := by
  unfold V
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · rw [Fin.le_def]; simp; omega
    · rw [← S_succ_eq_psum]
  · rintro ⟨q, hq, rfl⟩
    rw [Fin.le_def] at hq
    exact ⟨q.val, mem_range.mpr (by omega), S_succ_eq_psum σ q⟩

/-- The ghost of position `j` at time `β+2` is new. -/
def ghostNew (σ : Fin n → G) (β : Fin n) (j : Fin n) : Prop :=
  S σ (β.val + 1) + σ j ∉ V σ (β.val + 1)

instance (σ : Fin n → G) (β j : Fin n) : Decidable (ghostNew σ β j) := by
  unfold ghostNew; infer_instance

theorem allNew_iff (σ : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n) :
    (∀ d, ghostNew (σ : Fin n → G) β (J d)) ↔ (∀ d, σ (J d) ≠ 0) ∧ hitSet β J σ = ∅ := by
  unfold ghostNew
  simp_rw [mem_V_iff, S_succ_eq_psum]
  rw [hitSet, filter_eq_empty_iff]
  constructor
  · intro H
    refine ⟨fun d h0 => H d ⟨β, le_rfl, by rw [h0, add_zero]⟩, fun q _ hq => ?_⟩
    obtain ⟨hqβ, d, hd⟩ := hq
    exact H d ⟨q, hqβ.le, hd⟩
  · rintro ⟨h0, hT⟩ d ⟨q, hqβ, hq⟩
    rcases lt_or_eq_of_le hqβ with hlt | heq
    · exact hT (mem_univ q) ⟨hlt, d, hq⟩
    · subst heq
      exact h0 d (by simpa using hq)

/-- `#{σ : σ j = g}` does not depend on `g`. -/
theorem card_val_eq (j : Fin n) (g : G) :
    (univ.filter (fun σ : Fin n ≃ G => σ j = g)).card
      = (univ.filter (fun σ : Fin n ≃ G => σ j = 0)).card := by
  apply card_bij (fun σ _ => σ.trans (Equiv.addRight (-g)))
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ]
  · intro σ₁ _ σ₂ _ h
    ext i
    have := congrArg (fun τ : Fin n ≃ G => τ i) h
    simpa using this
  · intro τ hτ
    refine ⟨τ.trans (Equiv.addRight g), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      simp [hτ]
    · ext i; simp

theorem prob_val_zero (e : Fin n ≃ G) (j : Fin n) :
    ((univ.filter (fun σ : Fin n ≃ G => σ j = 0)).card : ℝ) / Fintype.card (Fin n ≃ G) = 1 / n := by
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  have hsum : ∑ g : G, (univ.filter (fun σ : Fin n ≃ G => σ j = g)).card
      = Fintype.card (Fin n ≃ G) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun σ : Fin n ≃ G => σ j) (t := univ)
      (fun _ _ => mem_univ _)]
  simp_rw [card_val_eq j] at hsum
  rw [sum_const, card_univ, hcardG, smul_eq_mul] at hsum
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by rw [← hcardG]; exact Fintype.card_pos_iff.mpr ⟨e (j)⟩
    exact_mod_cast this
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  rw [div_eq_div_iff hord.ne' hn.ne', ← hsum]
  push_cast; ring

/-- Ghost avoidance: `D` ghosts at time `β + 2` are all new with probability `(1-D/n)^(β+1)`. -/
theorem ghost_prob (e : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d) (R : ℕ)
    (hfree : Mpar R n + D + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + D) * Mpar R n) ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => ∀ d, ghostNew (σ : Fin n → G) β (J d))).card : ℝ)
        / Fintype.card (Fin n ≃ G) - (1 - (D : ℝ) / n) ^ (β.val + 1)|
      ≤ cA1 R D + cA2 R D * ((Mpar R n : ℝ) + 1) / n + 2 * D / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hav := avoid_explicit e β J hJ hJβ R hfree hsmall
  set A := univ.filter (fun σ : Fin n ≃ G => ∀ d, ghostNew (σ : Fin n → G) β (J d))
  set B := univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)
  have hAB : A ⊆ B := by
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, ((allNew_iff σ β J).mp (mem_filter.mp hσ).2).2⟩
  have hBA : B \ A ⊆ univ.biUnion (fun d : Fin D => univ.filter (fun σ : Fin n ≃ G => σ (J d) = 0)) := by
    intro σ hσ
    rw [mem_sdiff] at hσ
    rw [mem_biUnion]
    by_contra hno
    push Not at hno
    apply hσ.2
    refine mem_filter.mpr ⟨mem_univ _, (allNew_iff σ β J).mpr ⟨fun d h => ?_, (mem_filter.mp hσ.1).2⟩⟩
    exact hno d (mem_univ _) (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hdiff : ((B.card : ℝ) - A.card) / Fintype.card (Fin n ≃ G) ≤ D / n := by
    have h1 : (B.card : ℝ) - A.card = ((B \ A).card : ℝ) := by
      rw [card_sdiff_of_subset hAB, Nat.cast_sub (card_le_card hAB)]
    rw [h1]
    calc ((B \ A).card : ℝ) / Fintype.card (Fin n ≃ G)
        ≤ ((univ.biUnion (fun d : Fin D => univ.filter (fun σ : Fin n ≃ G => σ (J d) = 0))).card : ℝ)
            / Fintype.card (Fin n ≃ G) := by
          gcongr
      _ ≤ (∑ d : Fin D, ((univ.filter (fun σ : Fin n ≃ G => σ (J d) = 0)).card : ℝ))
            / Fintype.card (Fin n ≃ G) := by
          gcongr; exact_mod_cast card_biUnion_le
      _ = D / n := by
          rw [sum_div]; simp_rw [prob_val_zero e]; simp [div_eq_mul_inv]
  have hA_le : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hAB
  have hx1 : (D : ℝ) / n ≤ 1 := by rw [div_le_one hn]; exact_mod_cast (show D ≤ n by omega)
  have hx0 : 0 ≤ (D : ℝ) / n := by positivity
  have hpow : |(1 - (D : ℝ) / n) ^ β.val - (1 - (D : ℝ) / n) ^ (β.val + 1)| ≤ D / n := by
    rw [pow_succ, ← mul_one_sub, sub_sub_cancel, abs_of_nonneg (by
      apply mul_nonneg (pow_nonneg (by linarith) _) hx0)]
    calc (1 - (D : ℝ) / n) ^ β.val * (D / n) ≤ 1 * (D / n) := by
          gcongr; exact pow_le_one₀ (by linarith) (by linarith)
      _ = D / n := one_mul _
  have hBA' : (B.card : ℝ) / Fintype.card (Fin n ≃ G) - (A.card : ℝ) / Fintype.card (Fin n ≃ G) ≤ D / n := by
    rw [← sub_div]; exact hdiff
  have hAB' : (A.card : ℝ) / Fintype.card (Fin n ≃ G) ≤ (B.card : ℝ) / Fintype.card (Fin n ≃ G) := by
    gcongr
  have := abs_sub_le ((A.card : ℝ) / Fintype.card (Fin n ≃ G)) ((B.card : ℝ) / Fintype.card (Fin n ≃ G))
    ((1 - (D : ℝ) / n) ^ (β.val + 1))
  have h3 := abs_sub_le ((B.card : ℝ) / Fintype.card (Fin n ≃ G)) ((1 - (D : ℝ) / n) ^ β.val)
    ((1 - (D : ℝ) / n) ^ (β.val + 1))
  rw [abs_of_nonpos (by linarith : (A.card : ℝ) / Fintype.card (Fin n ≃ G)
    - (B.card : ℝ) / Fintype.card (Fin n ≃ G) ≤ 0)] at this
  have h4 : (2 : ℝ) * D / n = D / n + D / n := by ring
  linarith

/-! ### Part 2: moments of `piK` -/

/-- The positions after `β`. -/
def after (β : Fin n) : Finset (Fin n) := univ.filter (fun j : Fin n => β.val + 1 ≤ j.val)

theorem card_after (β : Fin n) : (after β).card = n - 1 - β.val := by
  have : after β = Finset.Ioi β := by
    ext j
    simp only [after, mem_filter, mem_univ, true_and, Finset.mem_Ioi]
    rw [Fin.lt_def]
    constructor <;> intro h <;> omega
  rw [this, Fin.card_Ioi]

theorem piK_eq_sum (σ : Fin n → G) (β : Fin n) :
    piK σ (β.val + 2) = (∑ j ∈ after β, if ghostNew σ β j then (1 : ℝ) else 0)
      / ((n : ℝ) - β.val - 1) := by
  unfold piK
  rw [show β.val + 2 - 1 = β.val + 1 by omega, sum_boole]
  have hf : univ.filter (fun j : Fin n => β.val + 1 ≤ j.val
        ∧ S σ (β.val + 1) + σ j ∉ V σ (β.val + 1))
      = (after β).filter (fun j => ghostNew σ β j) := by
    ext j
    rw [mem_filter, mem_filter, after, mem_filter]
    simp only [mem_univ, true_and]
    rfl
  rw [hf]
  congr 1
  push_cast; ring

/-- Error of the ghost estimate. -/
noncomputable def errG (R n D : ℕ) : ℝ := cA1 R D + cA2 R D * ((Mpar R n : ℝ) + 1) / n + 2 * D / n

theorem errG_nonneg (R n D : ℕ) : 0 ≤ errG R n D := by
  unfold errG cA1
  have := cA2_nonneg R D
  positivity

theorem ghost_prob1 (e : Fin n ≃ G) (β : Fin n) (j : Fin n) (hj : j ∈ after β) (R : ℕ)
    (hfree : Mpar R n + 2 + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j)).card : ℝ)
        / Fintype.card (Fin n ≃ G) - (1 - 1 / (n : ℝ)) ^ (β.val + 1)| ≤ errG R n 1 := by
  have hjβ : β < j := by rw [Fin.lt_def]; have := (mem_filter.mp hj).2; omega
  have hs : 4 * ((R + 1 + 1) * Mpar R n) ≤ n :=
    le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))) hsmall
  have := ghost_prob e β (fun _ : Fin 1 => j) (fun a b _ => Subsingleton.elim a b) (fun _ => hjβ) R
    (by omega) hs
  simp only [Nat.cast_one] at this
  have hf : univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j)
      = univ.filter (fun σ : Fin n ≃ G => ∀ d : Fin 1, ghostNew (σ : Fin n → G) β ((fun _ => j) d)) := by
    simp
  rw [hf]; exact this

theorem ghost_prob2 (e : Fin n ≃ G) (β : Fin n) (j j' : Fin n) (hj : j ∈ after β) (hj' : j' ∈ after β)
    (hne : j ≠ j') (R : ℕ)
    (hfree : Mpar R n + 2 + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j ∧ ghostNew (σ : Fin n → G) β j')).card : ℝ)
        / Fintype.card (Fin n ≃ G) - (1 - 2 / (n : ℝ)) ^ (β.val + 1)| ≤ errG R n 2 := by
  have hjβ : β < j := by rw [Fin.lt_def]; have := (mem_filter.mp hj).2; omega
  have hj'β : β < j' := by rw [Fin.lt_def]; have := (mem_filter.mp hj').2; omega
  set J : Fin 2 → Fin n := fun d => if d = 0 then j else j' with hJ
  have hinj : Function.Injective J := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [J, eq_comm]
  have hJβ : ∀ d, β < J d := by intro d; fin_cases d <;> simp [J, hjβ, hj'β]
  have := ghost_prob (D := 2) e β J hinj hJβ R hfree hsmall
  simp only [Nat.cast_ofNat] at this
  have hf : univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j ∧ ghostNew (σ : Fin n → G) β j')
      = univ.filter (fun σ : Fin n ≃ G => ∀ d : Fin 2, ghostNew (σ : Fin n → G) β (J d)) := by
    ext σ
    simp [Fin.forall_fin_two, J]
  rw [hf]; exact this

/-- **First moment of `piK`.** -/
theorem mean_piK (e : Fin n ≃ G) (β : Fin n) (R : ℕ)
    (hfree : Mpar R n + 2 + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    |(∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (β.val + 2)) / Fintype.card (Fin n ≃ G)
        - (1 - 1 / (n : ℝ)) ^ (β.val + 1)| ≤ errG R n 1 := by
  set r : ℝ := (n : ℝ) - β.val - 1 with hr
  have hrc : ((after β).card : ℝ) = r := by
    rw [card_after, hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hrpos : 0 < r := by rw [← hrc]; exact_mod_cast (show 0 < (after β).card by rw [card_after]; omega)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  simp_rw [piK_eq_sum, ← hr]
  rw [← sum_div, sum_comm]
  have hP : ∀ j ∈ after β, (∑ σ : Fin n ≃ G, if ghostNew (σ : Fin n → G) β j then (1 : ℝ) else 0)
      = ((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j)).card : ℝ) := by
    intro j _; rw [sum_boole]
  rw [sum_congr rfl hP]
  have : (∑ j ∈ after β, ((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j)).card : ℝ))
      / r / Fintype.card (Fin n ≃ G) - (1 - 1 / (n : ℝ)) ^ (β.val + 1)
      = (∑ j ∈ after β, (((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j)).card : ℝ)
          / Fintype.card (Fin n ≃ G) - (1 - 1 / (n : ℝ)) ^ (β.val + 1))) / r := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hrc, ← sum_div]
    field_simp
  rw [this, abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
  calc _ ≤ ∑ j ∈ after β, errG R n 1 :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => ghost_prob1 e β j hj R hfree hsmall))
    _ = errG R n 1 * r := by rw [sum_const, nsmul_eq_mul, hrc, mul_comm]

/-- **Second moment of `piK`.** -/
theorem mean_piK_sq (e : Fin n ≃ G) (β : Fin n) (R : ℕ)
    (hfree : Mpar R n + 2 + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    |(∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (β.val + 2) ^ 2) / Fintype.card (Fin n ≃ G)
        - ((1 - 1 / (n : ℝ)) ^ (β.val + 1) / ((n : ℝ) - β.val - 1)
          + (1 - 1 / ((n : ℝ) - β.val - 1)) * (1 - 2 / (n : ℝ)) ^ (β.val + 1))|
      ≤ errG R n 1 + errG R n 2 := by
  set r : ℝ := (n : ℝ) - β.val - 1 with hr
  set p1 := (1 - 1 / (n : ℝ)) ^ (β.val + 1)
  set p2 := (1 - 2 / (n : ℝ)) ^ (β.val + 1)
  have hrc : ((after β).card : ℝ) = r := by
    rw [card_after, hr, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hrpos : 0 < r := by rw [← hrc]; exact_mod_cast (show 0 < (after β).card by rw [card_after]; omega)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  set N := (Fintype.card (Fin n ≃ G) : ℝ)
  set I : (Fin n ≃ G) → Fin n → ℝ := fun σ j => if ghostNew (σ : Fin n → G) β j then (1 : ℝ) else 0
  have hsq : ∀ σ : Fin n ≃ G, piK (σ : Fin n → G) (β.val + 2) ^ 2
      = (∑ j ∈ after β, ∑ j' ∈ after β, I σ j * I σ j') / r ^ 2 := by
    intro σ
    rw [piK_eq_sum, ← hr, div_pow, sq, sum_mul_sum]
  simp_rw [hsq]
  rw [← sum_div]
  -- swap the sums
  have hswap : ∑ σ : Fin n ≃ G, ∑ j ∈ after β, ∑ j' ∈ after β, I σ j * I σ j'
      = ∑ j ∈ after β, ∑ j' ∈ after β,
          ((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j
            ∧ ghostNew (σ : Fin n → G) β j')).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun j' _ => ?_)
    rw [← sum_boole]
    refine sum_congr rfl (fun σ _ => ?_)
    simp only [I]
    split_ifs <;> simp_all
  rw [hswap]
  set T : Fin n → Fin n → ℝ := fun j j' => if j = j' then p1 else p2
  have hT : ∑ j ∈ after β, ∑ j' ∈ after β, T j j' = r * p1 + r * (r - 1) * p2 := by
    have : ∀ j ∈ after β, ∑ j' ∈ after β, T j j' = p1 + (r - 1) * p2 := by
      intro j hj
      rw [← add_sum_erase _ _ hj]
      simp only [T, if_pos rfl]
      rw [sum_congr rfl (fun j' hj' => if_neg (Ne.symm (ne_of_mem_erase hj'))), sum_const,
        card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (by rw [card_after]; omega), hrc]
      push_cast
      ring
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, hrc]; ring
  have hbound : ∀ j ∈ after β, ∀ j' ∈ after β,
      |((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j
          ∧ ghostNew (σ : Fin n → G) β j')).card : ℝ) / N - T j j'| ≤ errG R n 1 + errG R n 2 := by
    intro j hj j' hj'
    by_cases hjj : j = j'
    · subst hjj
      simp only [T, if_pos rfl, and_self]
      exact (ghost_prob1 e β j hj R hfree hsmall).trans (le_add_of_nonneg_right (errG_nonneg R n 2))
    · simp only [T, if_neg hjj]
      exact (ghost_prob2 e β j j' hj hj' hjj R hfree hsmall).trans
        (le_add_of_nonneg_left (errG_nonneg R n 1))
  have hr0 : r ≠ 0 := hrpos.ne'
  have htarget : p1 / r + (1 - 1 / r) * p2 = (r * p1 + r * (r - 1) * p2) / r ^ 2 := by
    field_simp
  rw [htarget, ← hT, div_div, mul_comm (r ^ 2) N, ← div_div]
  have : (∑ j ∈ after β, ∑ j' ∈ after β,
      ((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j
        ∧ ghostNew (σ : Fin n → G) β j')).card : ℝ)) / N / r ^ 2
      - (∑ j ∈ after β, ∑ j' ∈ after β, T j j') / r ^ 2
      = (∑ j ∈ after β, ∑ j' ∈ after β,
          (((univ.filter (fun σ : Fin n ≃ G => ghostNew (σ : Fin n → G) β j
            ∧ ghostNew (σ : Fin n → G) β j')).card : ℝ) / N - T j j')) / r ^ 2 := by
    rw [← sub_div, sum_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_div, ← sum_sub_distrib]
  rw [this, abs_div, abs_of_pos (pow_pos hrpos 2), div_le_iff₀ (pow_pos hrpos 2)]
  calc _ ≤ ∑ j ∈ after β, ∑ j' ∈ after β, (errG R n 1 + errG R n 2) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j' hj' => hbound j hj j' hj'))))
    _ = (errG R n 1 + errG R n 2) * r ^ 2 := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hrc]; ring

/-- **`piK` concentrates at `q^{k-1}`.** -/
theorem mean_piK_dev (e : Fin n ≃ G) (β : Fin n) (R : ℕ)
    (hfree : Mpar R n + 2 + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, (piK (σ : Fin n → G) (β.val + 2) - (1 - 1 / (n : ℝ)) ^ (β.val + 1)) ^ 2)
        / Fintype.card (Fin n ≃ G)
      ≤ 1 / ((n : ℝ) - β.val - 1) + 3 * errG R n 1 + errG R n 2 := by
  have h1 := mean_piK e β R hfree hsmall
  have h2 := mean_piK_sq e β R hfree hsmall
  set r : ℝ := (n : ℝ) - β.val - 1 with hr
  set p1 := (1 - 1 / (n : ℝ)) ^ (β.val + 1)
  set p2 := (1 - 2 / (n : ℝ)) ^ (β.val + 1)
  have hord : (0 : ℝ) < (Fintype.card (Fin n ≃ G) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  set N := (Fintype.card (Fin n ≃ G) : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by unfold Mpar at hfree; omega)
  have hrpos : 1 ≤ r := by
    rw [hr]; have : (β.val : ℝ) + 2 ≤ n := by exact_mod_cast (show β.val + 2 ≤ n by omega)
    linarith
  have hp1 : 0 ≤ p1 ∧ p1 ≤ 1 := ⟨pow_nonneg (by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith) _,
    pow_le_one₀ (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (by have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith)⟩
  have hp2 : 0 ≤ p2 := pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) _
  have hp21 : p2 ≤ p1 ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    apply pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    have : (0 : ℝ) ≤ (1 / n) ^ 2 := by positivity
    have h2n : (2 : ℝ) / n = 2 * (1 / n) := by ring
    rw [h2n]
    nlinarith
  have hexp : (∑ σ : Fin n ≃ G, (piK (σ : Fin n → G) (β.val + 2) - p1) ^ 2) / N
      = (∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (β.val + 2) ^ 2) / N
        - 2 * p1 * ((∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (β.val + 2)) / N) + p1 ^ 2 := by
    have : ∀ σ : Fin n ≃ G, (piK (σ : Fin n → G) (β.val + 2) - p1) ^ 2
        = piK (σ : Fin n → G) (β.val + 2) ^ 2 - 2 * p1 * piK (σ : Fin n → G) (β.val + 2) + p1 ^ 2 := by
      intro σ; ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [hexp]
  have e1 := errG_nonneg R n 1
  have e2 := errG_nonneg R n 2
  rw [abs_le] at h1 h2
  have hr1 : p1 / r ≤ 1 / r := by gcongr; exact hp1.2
  have hr2 : (1 - 1 / r) * p2 ≤ p2 := by
    have : 0 ≤ 1 / r * p2 := by positivity
    nlinarith
  nlinarith [h1.1, h1.2, h2.1, h2.2, hp1.1, hp1.2]

/-! ### Part 3: the quadratic variation and the conditional variance -/

theorem mean_abs_le_sqrt {ι : Type*} [Fintype ι] [Nonempty ι] (Y : ι → ℝ) :
    (∑ i, |Y i|) / Fintype.card ι ≤ Real.sqrt ((∑ i, Y i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |Y i|)
  simp only [sq_abs, card_univ] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  calc (∑ i, |Y i|) ^ 2 * (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) * ∑ i, Y i ^ 2) * Fintype.card ι := by
        gcongr
    _ = (∑ i, Y i ^ 2) * (Fintype.card ι : ℝ) ^ 2 := by ring

theorem piK_nonneg (σ : Fin n → G) (i : ℕ) (hi : i < n) : 0 ≤ piK σ (i + 1) := by
  unfold piK
  apply div_nonneg (by positivity)
  have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
  push_cast at this ⊢; linarith

theorem piK_le_one (σ : Fin n → G) (i : ℕ) (hi : i < n) : piK σ (i + 1) ≤ 1 := by
  unfold piK
  have hden : (0 : ℝ) < (n : ℝ) - ((i + 1 : ℕ) : ℝ) + 1 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    linarith
  rw [div_le_one hden]
  have hc : (univ.filter (fun j : Fin n => i + 1 - 1 ≤ j.val ∧ S σ (i + 1 - 1) + σ j ∉ V σ (i + 1 - 1))).card
      ≤ (univ.filter (fun j : Fin n => i ≤ j.val)).card := by
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and, Nat.add_sub_cancel] at hj ⊢
    exact hj.1
  have hc2 : (univ.filter (fun j : Fin n => i ≤ j.val)).card = n - i := by
    rw [show univ.filter (fun j : Fin n => i ≤ j.val) = Finset.Ici ⟨i, hi⟩ by
      ext j; simp [Fin.le_def], Fin.card_Ici]
  have : ((univ.filter (fun j : Fin n => i + 1 - 1 ≤ j.val ∧ S σ (i + 1 - 1) + σ j ∉ V σ (i + 1 - 1))).card : ℝ)
      ≤ ((n - i : ℕ) : ℝ) := by exact_mod_cast hc.trans hc2.le
  rw [Nat.cast_sub hi.le] at this
  push_cast at this ⊢
  linarith

/-- The increment `xi - piK` and the martingale difference `Z = (xi - piK)(1 - 2 piK)`. -/
noncomputable def inc (σ : Fin n → G) (i : ℕ) : ℝ := xi σ (i + 1) - piK σ (i + 1)

noncomputable def Zt (σ : Fin n → G) (i : ℕ) : ℝ := inc σ i * (1 - 2 * piK σ (i + 1))

theorem inc_sq_sub (σ : Fin n → G) (i : ℕ) :
    inc σ i ^ 2 - piK σ (i + 1) * (1 - piK σ (i + 1)) = Zt σ i := by
  unfold Zt inc
  have h := xi_sq σ (i + 1)
  nlinarith [h]

theorem abs_inc_le (σ : Fin n → G) (i : ℕ) (hi : i < n) : |inc σ i| ≤ 1 := by
  unfold inc
  have h0 := piK_nonneg σ i hi
  have h1 := piK_le_one σ i hi
  have hx : xi σ (i + 1) = 0 ∨ xi σ (i + 1) = 1 := by unfold xi; split_ifs <;> simp
  rw [abs_le]; rcases hx with h | h <;> rw [h] <;> constructor <;> linarith

theorem abs_Zt_le (σ : Fin n → G) (i : ℕ) (hi : i < n) : |Zt σ i| ≤ 1 := by
  unfold Zt
  rw [abs_mul]
  have h0 := piK_nonneg σ i hi
  have h1 := piK_le_one σ i hi
  have : |1 - 2 * piK σ (i + 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |inc σ i| * |1 - 2 * piK σ (i + 1)| ≤ 1 * 1 :=
        mul_le_mul (abs_inc_le σ i hi) this (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem Zt_orth (i j : ℕ) (hij : i < j) (hj : j < n) :
    ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j = 0 := by
  have h := martingale_orth' (G := G) j hj
    (fun σ => Zt (σ : Fin n → G) i * (1 - 2 * piK (σ : Fin n → G) (j + 1)))
    (fun σ b hb => by
      simp only [Zt, inc]
      rw [xi_swap_inv σ _ b (i + 1) (by simp; omega) (by omega),
        piK_swap_inv σ _ b i (by simp; omega) (by omega),
        piK_swap_inv σ _ b j (le_refl _) hb])
  rw [← h]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [Zt, inc]; ring

/-- The quadratic variation `Q = (1/n) ∑ w_k² (xi_k - piK_k)²`. -/
noncomputable def Qv (σ : Fin n → G) : ℝ := (∑ i ∈ range n, w n (i + 1) ^ 2 * inc σ i ^ 2) / n

/-- The conditional variance `V/n = (1/n) ∑ w_k² piK_k (1 - piK_k)`. -/
noncomputable def Vc (σ : Fin n → G) : ℝ :=
  (∑ i ∈ range n, w n (i + 1) ^ 2 * (piK σ (i + 1) * (1 - piK σ (i + 1)))) / n

theorem w_nonneg_le (n k : ℕ) : 0 ≤ w n k ∧ w n k ≤ 1 := by
  unfold w
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hpos)]; exact_mod_cast hpos
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

/-- **`Q` is close to `V/n`**: `E|Q - V/n| ≤ 1/√n`. -/
theorem mean_abs_Q_sub_V (e : Fin n ≃ G) :
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / n) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0; simp [Qv, Vc]
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdiff : ∀ σ : Fin n ≃ G, Qv (σ : Fin n → G) - Vc (σ : Fin n → G)
      = (∑ i ∈ range n, w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i) / n := by
    intro σ
    unfold Qv Vc
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [← inc_sq_sub]; ring
  have hsq : ∀ σ : Fin n ≃ G, (Qv (σ : Fin n → G) - Vc (σ : Fin n → G)) ^ 2
      = (∑ i ∈ range n, ∑ j ∈ range n,
          w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (j + 1) ^ 2 * Zt (σ : Fin n → G) j)) / ((n : ℝ) * n) := by
    intro σ
    rw [hdiff, div_pow, pow_two (∑ i ∈ range n, w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i), sum_mul_sum,
      pow_two (n : ℝ)]
  simp_rw [hsq]
  rw [← sum_div, sum_comm]
  -- the off-diagonal terms vanish
  have hoff : ∀ i ∈ range n, ∑ σ : Fin n ≃ G, ∑ j ∈ range n,
        w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (j + 1) ^ 2 * Zt (σ : Fin n → G) j)
      = ∑ σ : Fin n ≃ G, w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i) := by
    intro i hi
    rw [sum_comm]
    rw [← add_sum_erase _ _ hi]
    rw [sum_eq_zero (s := (range n).erase i) (fun j hj => ?_), add_zero]
    have hji := ne_of_mem_erase hj
    have hjn := mem_range.mp (mem_of_mem_erase hj)
    have hin := mem_range.mp hi
    have : ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j = 0 := by
      rcases lt_or_gt_of_ne hji with h | h
      · rw [sum_congr rfl (fun σ _ => mul_comm _ _)]; exact Zt_orth j i h hin
      · exact Zt_orth i j h hjn
    calc ∑ σ : Fin n ≃ G, w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (j + 1) ^ 2 * Zt (σ : Fin n → G) j)
        = (w n (i + 1) ^ 2 * w n (j + 1) ^ 2) * ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j := by
          rw [mul_sum]; refine sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  rw [sum_congr rfl hoff]
  have hdiag : ∀ i ∈ range n, ∑ σ : Fin n ≃ G,
      w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i)
        ≤ Fintype.card (Fin n ≃ G) := by
    intro i hi
    have hin := mem_range.mp hi
    calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := by
          refine sum_le_sum (fun σ _ => ?_)
          have hw := w_nonneg_le n (i + 1)
          have hz := abs_Zt_le (σ : Fin n → G) i hin
          have hw2 : w n (i + 1) ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
          have hz2 : Zt (σ : Fin n → G) i ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
          calc w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i)
              = (w n (i + 1) ^ 2) ^ 2 * Zt (σ : Fin n → G) i ^ 2 := by ring
            _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) hw2) hz2 (by positivity) zero_le_one
            _ = 1 := one_mul 1
      _ = Fintype.card (Fin n ≃ G) := by simp
  calc (∑ i ∈ range n, ∑ σ : Fin n ≃ G,
          w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i * (w n (i + 1) ^ 2 * Zt (σ : Fin n → G) i))
        / ((n : ℝ) * n) / Fintype.card (Fin n ≃ G)
      ≤ (∑ _i ∈ range n, (Fintype.card (Fin n ≃ G) : ℝ)) / ((n : ℝ) * n) / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right _ hord.le
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum hdiag
    _ = 1 / n := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-! ### Part 4: the limiting variance -/

/-- The deterministic approximation of `V/n`. -/
noncomputable def sig2n (n : ℕ) : ℝ :=
  (∑ i ∈ range n, w n (i + 1) ^ 2 * ((1 - 1 / (n : ℝ)) ^ i * (1 - (1 - 1 / (n : ℝ)) ^ i))) / n

/-- `σ² = e⁻¹ - 2e⁻²`. -/
noncomputable def sig2 : ℝ := Real.exp (-1) - 2 * Real.exp (-2)

theorem sig2_nonneg : 0 ≤ sig2 := by
  unfold sig2
  have h1 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [h1]
  nlinarith [Real.exp_pos (-2)]

theorem sig2n_eq (n : ℕ) (hn : 1 ≤ n) :
    sig2n n = (1 - 1 / (n : ℝ)) ^ (n - 1) * (1 - (1 - 1 / (n : ℝ)) ^ n)
      - ((1 - 1 / (n : ℝ)) ^ (n - 1)) ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set q := 1 - 1 / (n : ℝ) with hq
  have hq1 : q ≠ 1 := by rw [hq]; intro h; have : 1 / (n : ℝ) = 0 := by linarith
                         exact absurd this (by positivity)
  unfold sig2n w
  rw [← hq]
  have h1 : ∀ i ∈ range n, (q ^ (n - (i + 1))) ^ 2 * (q ^ i * (1 - q ^ i))
      = q ^ (n - 1) * q ^ (n - 1 - i) - q ^ (2 * (n - 1)) := by
    intro i hi
    have hi' := mem_range.mp hi
    have e1 : (q ^ (n - (i + 1))) ^ 2 * q ^ i = q ^ (n - 1) * q ^ (n - 1 - i) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have e2 : (q ^ (n - (i + 1))) ^ 2 * q ^ i * q ^ i = q ^ (2 * (n - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    calc (q ^ (n - (i + 1))) ^ 2 * (q ^ i * (1 - q ^ i))
        = (q ^ (n - (i + 1))) ^ 2 * q ^ i - (q ^ (n - (i + 1))) ^ 2 * q ^ i * q ^ i := by ring
      _ = _ := by rw [e2, e1]
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hrefl : ∑ i ∈ range n, q ^ (n - 1 - i) = ∑ i ∈ range n, q ^ i := sum_range_reflect (fun i => q ^ i) n
  rw [hrefl, geom_sum_eq hq1]
  have hq1' : q - 1 = -(1 / (n : ℝ)) := by rw [hq]; ring
  rw [hq1']
  field_simp
  ring

theorem tendsto_sig2n : Filter.Tendsto sig2n Filter.atTop (nhds sig2) := by
  have hqn : Filter.Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ n) Filter.atTop (nhds (Real.exp (-1))) := by
    have := Real.tendsto_one_add_div_pow_exp (-1)
    refine this.congr (fun n => ?_)
    congr 1; ring
  have hq : Filter.Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hqn1 : Filter.Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ (n - 1)) Filter.atTop
      (nhds (Real.exp (-1))) := by
    have := hqn.div hq one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hq0 : (1 - 1 / (n : ℝ)) ≠ 0 := by
      have : 1 / (n : ℝ) ≤ 1 / 2 := by gcongr
      linarith
    simp only [Pi.div_apply]
    rw [div_eq_iff hq0, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hlim := (hqn1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hqn)).sub (hqn1.pow 2)
  have hval : Real.exp (-1) * (1 - Real.exp (-1)) - Real.exp (-1) ^ 2 = sig2 := by
    unfold sig2
    have : Real.exp (-2) = Real.exp (-1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [sig2n_eq n hn]

/-! ### Part 5: `E|Q - σ²|` -/

theorem abs_var_sub_le (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x * (1 - x) - y * (1 - y)| ≤ |x - y| := by
  have : x * (1 - x) - y * (1 - y) = (x - y) * (1 - x - y) := by ring
  rw [this, abs_mul]
  have h : |1 - x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |x - y| * |1 - x - y| ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |x - y| := mul_one _

/-- Mean deviation of a single `piK` in the good range. -/
theorem mean_abs_piK_dev (e : Fin n ≃ G) (R i : ℕ) (hi1 : 1 ≤ i) (hiM : i + Mpar R n + 2 ≤ n)
    (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - (1 - 1 / (n : ℝ)) ^ i|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  set β : Fin n := ⟨i - 1, by omega⟩
  have hβ1 : β.val + 1 = i := by simp [β]; omega
  have hβ2 : β.val + 2 = i + 1 := by simp [β]; omega
  have hdev := mean_piK_dev e β R (by simp [β]; omega) hsmall
  rw [hβ2, hβ1] at hdev
  refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt (hdev.trans ?_))
  have hM : (0 : ℝ) < Mpar R n := by exact_mod_cast (show 0 < Mpar R n by unfold Mpar; omega)
  have hr : (Mpar R n : ℝ) ≤ (n : ℝ) - β.val - 1 := by
    have : Mpar R n + β.val + 1 ≤ n := by simp [β]; omega
    have : ((Mpar R n + β.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have : 1 / ((n : ℝ) - β.val - 1) ≤ 1 / (Mpar R n : ℝ) := one_div_le_one_div_of_le hM hr
  linarith

theorem card_bad_range (n M : ℕ) :
    ((range n).filter (fun i => ¬ (1 ≤ i ∧ i + M + 2 ≤ n))).card ≤ M + 3 := by
  have hsub : (range n).filter (fun i => ¬ (1 ≤ i ∧ i + M + 2 ≤ n)) ⊆ insert 0 (Ico (n - (M + 2)) n) := by
    intro i hi
    obtain ⟨hin, hb⟩ := mem_filter.mp hi
    rw [mem_range] at hin
    rw [mem_insert, mem_Ico]
    omega
  calc _ ≤ (insert 0 (Ico (n - (M + 2)) n)).card := card_le_card hsub
    _ ≤ (Ico (n - (M + 2)) n).card + 1 := card_insert_le _ _
    _ ≤ M + 3 := by rw [Nat.card_Ico]; omega

/-- **`V/n` is close to its deterministic approximation.** -/
theorem mean_abs_Vc (e : Fin n ≃ G) (R : ℕ) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ ((Mpar R n : ℝ) + 3) / n + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hnpos : 0 < n := by unfold Mpar at hsmall; nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  set s := Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set p : ℕ → ℝ := fun i => (1 - 1 / (n : ℝ)) ^ i
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hnpos
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  -- pointwise bound
  have hpt : ∀ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|
      ≤ (∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n := by
    intro σ
    unfold Vc sig2n
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
    have hin := mem_range.mp hi
    rw [← mul_sub, abs_mul]
    have hw := w_nonneg_le n (i + 1)
    have hw2 : |w n (i + 1) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hw.1 hw.2
    calc |w n (i + 1) ^ 2| * |piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) - p i * (1 - p i)|
        ≤ 1 * |piK (σ : Fin n → G) (i + 1) - p i| :=
          mul_le_mul hw2 (abs_var_sub_le _ _ (piK_nonneg _ i hin) (piK_le_one _ i hin) (hp i).1 (hp i).2)
            (abs_nonneg _) zero_le_one
      _ = |piK (σ : Fin n → G) (i + 1) - p i| := one_mul _
  -- per-index mean bound
  have hidx : ∀ i ∈ range n,
      (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|) / Fintype.card (Fin n ≃ G)
        ≤ if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then s else 1 := by
    intro i hi
    have hin := mem_range.mp hi
    split_ifs with hg
    · exact mean_abs_piK_dev e R i hg.1 hg.2 hsmall
    · rw [div_le_one hord]
      calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := sum_le_sum (fun σ _ => by
            have h0 := piK_nonneg (σ : Fin n → G) i hin
            have h1 := piK_le_one (σ : Fin n → G) i hin
            rw [abs_le]; constructor <;> linarith [(hp i).1, (hp i).2])
        _ = Fintype.card (Fin n ≃ G) := by simp
  calc (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, (∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n)
          / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ i ∈ range n, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n := by
        rw [← sum_div, sum_comm, sum_div, sum_div, sum_div]
        refine sum_congr rfl (fun i _ => by ring)
    _ ≤ (∑ i ∈ range n, if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then s else 1) / n :=
        div_le_div_of_nonneg_right (sum_le_sum hidx) hn.le
    _ ≤ (n * s + ((Mpar R n : ℝ) + 3)) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        rw [sum_ite]
        have h1 : ∑ _i ∈ (range n).filter (fun i => 1 ≤ i ∧ i + Mpar R n + 2 ≤ n), s ≤ n * s := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hs0
          have := card_le_card (filter_subset (fun i => 1 ≤ i ∧ i + Mpar R n + 2 ≤ n) (range n))
          rw [card_range] at this; exact_mod_cast this
        have h2 : ∑ _i ∈ (range n).filter (fun i => ¬ (1 ≤ i ∧ i + Mpar R n + 2 ≤ n)), (1 : ℝ)
            ≤ (Mpar R n : ℝ) + 3 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_bad_range n (Mpar R n)
        linarith
    _ = ((Mpar R n : ℝ) + 3) / n + s := by field_simp; ring

/-- **The quadratic variation converges in mean (finite-`n` bound).** -/
theorem mean_abs_Q (e : Fin n ≃ G) (R : ℕ) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) :
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / n) + (((Mpar R n : ℝ) + 3) / n
          + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)) + |sig2n n - sig2| := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have h1 := mean_abs_Q_sub_V e
  have h2 := mean_abs_Vc e R hsmall
  have hpt : ∀ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|
      ≤ |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Vc (σ : Fin n → G) - sig2n n| + |sig2n n - sig2| := by
    intro σ
    calc _ ≤ |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Vc (σ : Fin n → G) - sig2| := abs_sub_le _ _ _
      _ ≤ _ := by have := abs_sub_le (Vc (σ : Fin n → G)) (sig2n n) sig2; linarith
  calc _ ≤ (∑ σ : Fin n ≃ G, (|Qv (σ : Fin n → G) - Vc (σ : Fin n → G)|
          + |Vc (σ : Fin n → G) - sig2n n| + |sig2n n - sig2|)) / Fintype.card (Fin n ≃ G) :=
        div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - Vc (σ : Fin n → G)|) / Fintype.card (Fin n ≃ G)
        + (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2n n|) / Fintype.card (Fin n ≃ G)
        + |sig2n n - sig2| := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        field_simp
    _ ≤ _ := by linarith

/-! ### Part 6: limits -/

open Filter Topology

theorem tendsto_log_succ_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 := (h.comp hn1).const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ h2
  · have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    simp only [Function.comp, pow_one, one_mul, add_zero]
    rw [div_le_iff₀ (by linarith)]
    have : 2 * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * n
        = Real.log ((n : ℝ) + 1) * (2 * n / ((n : ℝ) + 1)) := by ring
    rw [this]
    have h2n : (1 : ℝ) ≤ 2 * n / ((n : ℝ) + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith

theorem tendsto_Mpar_div (R : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ((Mpar R n : ℝ) + c) / n) atTop (𝓝 0) := by
  have h1 := (tendsto_log_succ_div.const_mul (4 * (2 * (R : ℝ) + 5))).add
    ((tendsto_one_div_atTop_nhds_zero_nat).const_mul (c + 3))
  rw [mul_zero, mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM := Mpar_le R n
  calc ((Mpar R n : ℝ) + c) / n ≤ (4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1) + 3 + c) / n :=
        div_le_div_of_nonneg_right (by linarith) hN.le
    _ = 4 * (2 * (R : ℝ) + 5) * (Real.log ((n : ℝ) + 1) / n) + (c + 3) * (1 / n) := by
        field_simp; ring

theorem tendsto_Mpar (R : ℕ) : Tendsto (fun n : ℕ => (Mpar R n : ℝ)) atTop atTop := by
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlog := (Real.tendsto_log_atTop.comp hn1).const_mul_atTop (show (0 : ℝ) < 4 * (2 * (R : ℝ) + 5) by positivity)
  exact tendsto_atTop_mono (fun n => Mpar_ge R n) hlog

theorem tendsto_errG (R D : ℕ) : Tendsto (fun n : ℕ => errG R n D) atTop (𝓝 (cA1 R D)) := by
  unfold errG
  have h1 := (tendsto_Mpar_div R 1 zero_le_one).const_mul (cA2 R D)
  have h2 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 * (D : ℝ))
  rw [mul_zero] at h1 h2
  have := (tendsto_const_nhds (x := cA1 R D)).add (h1.add h2)
  rw [add_zero, add_zero] at this
  refine this.congr (fun n => ?_)
  ring

theorem tendsto_cA1 (D : ℕ) : Tendsto (fun R : ℕ => cA1 R D) atTop (𝓝 0) := by
  unfold cA1
  have h1 := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (D : ℝ))).comp (tendsto_add_atTop_nat 1)
  have h2 := (FloorSemiring.tendsto_pow_div_factorial_atTop (D : ℝ)).comp (tendsto_add_atTop_nat 1)
  have := (h1.const_mul (2 ^ D)).add h2
  rw [mul_zero, add_zero] at this
  refine this.congr (fun R => ?_)
  simp only [Function.comp]
  rw [add_div, mul_div_assoc]

/-- **Uniform convergence of the quadratic variation.** -/
theorem hQ_uniform : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G),
    (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G) < ε := by
  intro ε hε
  -- choose `R`
  have hcA := ((tendsto_cA1 1).const_mul 3).add (tendsto_cA1 2)
  rw [mul_zero, add_zero] at hcA
  obtain ⟨R, hR⟩ := (hcA.eventually (gt_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))).exists
  set L := 3 * cA1 R 1 + cA1 R 2 with hL
  have hL0 : 0 ≤ L := by unfold cA1 at hL; rw [hL]; positivity
  have hsL : Real.sqrt L < ε / 2 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hR
  -- the bound tends to `√L`
  have hB : Tendsto (fun n : ℕ => Real.sqrt (1 / n) + (((Mpar R n : ℝ) + 3) / n
      + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)) + |sig2n n - sig2|)
      atTop (𝓝 (Real.sqrt L)) := by
    have t1 : Tendsto (fun n : ℕ => Real.sqrt (1 / n)) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
      rwa [Real.sqrt_zero] at this
    have t2 := tendsto_Mpar_div R 3 (by norm_num)
    have t3 : Tendsto (fun n : ℕ => 1 / (Mpar R n : ℝ)) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp (tendsto_Mpar R)).congr (fun n => by simp [one_div])
    have t4 := ((t3.add ((tendsto_errG R 1).const_mul 3)).add (tendsto_errG R 2)).sqrt
    rw [zero_add, ← hL] at t4
    have t5 : Tendsto (fun n : ℕ => |sig2n n - sig2|) atTop (𝓝 0) := by
      have := (tendsto_sig2n.sub_const sig2).abs
      rwa [sub_self, abs_zero] at this
    have := (t1.add (t2.add t4)).add t5
    rwa [zero_add, zero_add, add_zero] at this
  have hev := hB.eventually (gt_mem_nhds (show Real.sqrt L < ε by linarith))
  have hsm : ∀ᶠ n : ℕ in atTop, 4 * ((R + 1 + 2) * Mpar R n) ≤ n := by
    have := (tendsto_Mpar_div R 0 le_rfl).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * ((R : ℝ) + 3)) by positivity))
    filter_upwards [this, eventually_ge_atTop 1] with n hn hn1
    have hN : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [add_zero, div_lt_div_iff₀ hN (by positivity)] at hn
    have : ((4 * ((R + 1 + 2) * Mpar R n) : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨N, hN⟩ := (hev.and hsm).exists_forall_of_atTop
  refine ⟨N, fun n hn G _ _ _ e => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  exact lt_of_le_of_lt (mean_abs_Q e R h2) h1

end CLT
end LevConjecture
