import LevConjecture.CLT.Prefix.ThetaP
import LevConjecture.CLT.MartingaleLimit

/-!
# Prefix CLT, part 3: decomposition and martingale part for the first `m` steps

* `decompositionP`: `N_m - n(1 - q^m) = M_m + B_m` with weights `q^{m-k}` (`Φ_k = n - U_k q^{m-k}`).
* `sum_MpartP_sq`: `E M_m² = Σ_{k ≤ m} q^{2(m-k)} E[π_k(1-π_k)]`.
* `sig2nP_eq`: the deterministic approximation of the conditional variance is
  `σ²_{n,m} = q^{m-1}(1-q^m) - (m/n) q^{2(m-1)}`, which tends to `σ_α² = e^{-α} - (1+α) e^{-2α}` when `m/n → α`.
* `martingale_part_cltP`: `M_m/√n → 𝒩(0, σ_α²)`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-! ### The decomposition -/

/-- `Φ_k = n - U_k q^{m-k}`. -/
noncomputable def PhiP (σ : Fin n → G) (m k : ℕ) : ℝ := (n : ℝ) - U σ k * (1 - 1 / (n : ℝ)) ^ (m - k)

theorem PhiP_step (σ : Fin n → G) (hn : 0 < n) (m i : ℕ) (hi : i < m) :
    PhiP σ m (i + 1) - PhiP σ m i = wP n m i * (xi σ (i + 1) - U σ i / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hexp : m - i = (m - (i + 1)) + 1 := by omega
  unfold PhiP wP
  rw [U_succ, hexp, pow_succ]
  field_simp
  ring

/-- The martingale part for the first `m` steps. -/
noncomputable def MpartP (σ : Fin n → G) (m : ℕ) : ℝ := ∑ i ∈ range m, wP n m i * inc σ i

/-- The bias part for the first `m` steps. -/
noncomputable def BpartP (σ : Fin n → G) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, wP n m i * (piK σ (i + 1) - U σ i / n)

/-- The centring constant `c_m = n(1 - q^m)`. -/
noncomputable def cP (n m : ℕ) : ℝ := n * (1 - (1 - 1 / (n : ℝ)) ^ m)

theorem NdistP_eq_card_V (σ : Fin n → G) (m : ℕ) (hm : m ≤ n) : Prefix.NdistP σ m = (V σ m).card := by
  unfold Prefix.NdistP; rw [image_Tm_eq_V σ m hm]

/-- **Decomposition for the first `m` steps.** -/
theorem decompositionP (σ : Fin n → G) (hn : 0 < n) (m : ℕ) (hm : m ≤ n) :
    (Prefix.NdistP σ m : ℝ) - cP n m = MpartP σ m + BpartP σ m := by
  have htel : PhiP σ m m - PhiP σ m 0 = ∑ i ∈ range m, (PhiP σ m (i + 1) - PhiP σ m i) :=
    (sum_range_sub (PhiP σ m) m).symm
  have hPn : PhiP σ m m = Prefix.NdistP σ m := by
    unfold PhiP U; rw [Nat.sub_self, pow_zero, mul_one, NdistP_eq_card_V σ m hm]; ring
  have hP0 : PhiP σ m 0 = cP n m := by
    unfold PhiP U cP; rw [V_zero, card_empty]; simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]; ring
  rw [← hPn, ← hP0, htel, MpartP, BpartP, ← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [PhiP_step σ hn m i (mem_range.mp hi)]
  unfold inc; ring

theorem sum_MpartP (m : ℕ) (hm : m ≤ n) : ∑ σ : Fin n ≃ G, MpartP (σ : Fin n → G) m = 0 := by
  unfold MpartP
  rw [sum_comm]
  refine sum_eq_zero (fun i hi => ?_)
  rw [← mul_sum, sum_inc_zero i (lt_of_lt_of_le (mem_range.mp hi) hm), mul_zero]

/-- **Variance of `M_m`.** -/
theorem sum_MpartP_sq (m : ℕ) (hm : m ≤ n) :
    ∑ σ : Fin n ≃ G, MpartP (σ : Fin n → G) m ^ 2
      = ∑ i ∈ range m, wP n m i ^ 2 *
          ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) := by
  unfold MpartP inc
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  have hcross : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j →
      ∑ σ : Fin n ≃ G, wP n m i * (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
        * (wP n m j * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1))) = 0 := by
    intro i hi j hj hne
    have e : ∀ σ : Fin n ≃ G,
        wP n m i * (xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
          * (wP n m j * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1)))
        = wP n m i * wP n m j * ((xi (σ : Fin n → G) (i + 1) - piK (σ : Fin n → G) (i + 1))
          * (xi (σ : Fin n → G) (j + 1) - piK (σ : Fin n → G) (j + 1))) := fun σ => by ring
    simp_rw [e, ← mul_sum]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [sum_inc_mul_inc i j h (lt_of_lt_of_le (mem_range.mp hj) hm), mul_zero]
    · have := sum_inc_mul_inc (G := G) j i h (lt_of_lt_of_le (mem_range.mp hi) hm)
      rw [← mul_zero (wP n m i * wP n m j), ← this]
      congr 1
      refine sum_congr rfl (fun σ _ => ?_)
      ring
  refine sum_congr rfl (fun i hi => ?_)
  rw [sum_comm]
  rw [sum_eq_single_of_mem i hi (fun j hj hne => hcross i hi j hj (Ne.symm hne))]
  rw [← sum_inc_sq i (lt_of_lt_of_le (mem_range.mp hi) hm), mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  ring

/-! ### Quadratic variation -/

noncomputable def QvP (σ : Fin n → G) (m : ℕ) : ℝ := (∑ i ∈ range m, wP n m i ^ 2 * inc σ i ^ 2) / n

noncomputable def VcP (σ : Fin n → G) (m : ℕ) : ℝ :=
  (∑ i ∈ range m, wP n m i ^ 2 * (piK σ (i + 1) * (1 - piK σ (i + 1)))) / n

theorem mean_abs_QP_sub_VP (e : Fin n ≃ G) (m : ℕ) (hm : m ≤ n) :
    (∑ σ : Fin n ≃ G, |QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt (1 / n) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have : m = 0 := by omega
    subst this; simp [QvP, VcP]
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdiff : ∀ σ : Fin n ≃ G, QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m
      = (∑ i ∈ range m, wP n m i ^ 2 * Zt (σ : Fin n → G) i) / n := by
    intro σ
    unfold QvP VcP
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [← inc_sq_sub]; ring
  have hsq : ∀ σ : Fin n ≃ G, (QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m) ^ 2
      = (∑ i ∈ range m, ∑ j ∈ range m,
          wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m j ^ 2 * Zt (σ : Fin n → G) j)) / ((n : ℝ) * n) := by
    intro σ
    rw [hdiff, div_pow, pow_two (∑ i ∈ range m, wP n m i ^ 2 * Zt (σ : Fin n → G) i), sum_mul_sum,
      pow_two (n : ℝ)]
  simp_rw [hsq]
  rw [← sum_div, sum_comm]
  have hoff : ∀ i ∈ range m, ∑ σ : Fin n ≃ G, ∑ j ∈ range m,
        wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m j ^ 2 * Zt (σ : Fin n → G) j)
      = ∑ σ : Fin n ≃ G, wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m i ^ 2 * Zt (σ : Fin n → G) i) := by
    intro i hi
    rw [sum_comm]
    rw [← add_sum_erase _ _ hi]
    rw [sum_eq_zero (s := (range m).erase i) (fun j hj => ?_), add_zero]
    have hji := ne_of_mem_erase hj
    have hjn := lt_of_lt_of_le (mem_range.mp (mem_of_mem_erase hj)) hm
    have hin := lt_of_lt_of_le (mem_range.mp hi) hm
    have : ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j = 0 := by
      rcases lt_or_gt_of_ne hji with h | h
      · rw [sum_congr rfl (fun σ _ => mul_comm _ _)]; exact Zt_orth j i h hin
      · exact Zt_orth i j h hjn
    calc ∑ σ : Fin n ≃ G, wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m j ^ 2 * Zt (σ : Fin n → G) j)
        = (wP n m i ^ 2 * wP n m j ^ 2) * ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j := by
          rw [mul_sum]; refine sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  rw [sum_congr rfl hoff]
  have hdiag : ∀ i ∈ range m, ∑ σ : Fin n ≃ G,
      wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m i ^ 2 * Zt (σ : Fin n → G) i)
        ≤ Fintype.card (Fin n ≃ G) := by
    intro i hi
    have hin := lt_of_lt_of_le (mem_range.mp hi) hm
    calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := by
          refine sum_le_sum (fun σ _ => ?_)
          have hw := wP_nonneg_le n m i
          have hz := abs_Zt_le (σ : Fin n → G) i hin
          have hw2 : wP n m i ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
          have hz2 : Zt (σ : Fin n → G) i ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
          calc wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m i ^ 2 * Zt (σ : Fin n → G) i)
              = (wP n m i ^ 2) ^ 2 * Zt (σ : Fin n → G) i ^ 2 := by ring
            _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) hw2) hz2 (by positivity) zero_le_one
            _ = 1 := one_mul 1
      _ = Fintype.card (Fin n ≃ G) := by simp
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  calc (∑ i ∈ range m, ∑ σ : Fin n ≃ G,
          wP n m i ^ 2 * Zt (σ : Fin n → G) i * (wP n m i ^ 2 * Zt (σ : Fin n → G) i))
        / ((n : ℝ) * n) / Fintype.card (Fin n ≃ G)
      ≤ (∑ _i ∈ range m, (Fintype.card (Fin n ≃ G) : ℝ)) / ((n : ℝ) * n) / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right _ hord.le
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum hdiag
    _ = (m : ℝ) / ((n : ℝ) * n) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ 1 / n := by
        rw [div_le_div_iff₀ (by positivity) hn]; nlinarith

/-- The deterministic approximation of `V_m/n`. -/
noncomputable def sig2nP (n m : ℕ) : ℝ :=
  (∑ i ∈ range m, wP n m i ^ 2 * ((1 - 1 / (n : ℝ)) ^ i * (1 - (1 - 1 / (n : ℝ)) ^ i))) / n

theorem mean_abs_VcP (e : Fin n ≃ G) (R : ℕ) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n) (m : ℕ) (hm : m ≤ n) :
    (∑ σ : Fin n ≃ G, |VcP (σ : Fin n → G) m - sig2nP n m|) / Fintype.card (Fin n ≃ G)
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
  have hpt : ∀ σ : Fin n ≃ G, |VcP (σ : Fin n → G) m - sig2nP n m|
      ≤ (∑ i ∈ range m, |piK (σ : Fin n → G) (i + 1) - p i|) / n := by
    intro σ
    unfold VcP sig2nP
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
    have hin := lt_of_lt_of_le (mem_range.mp hi) hm
    rw [← mul_sub, abs_mul]
    have hw := wP_nonneg_le n m i
    have hw2 : |wP n m i ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hw.1 hw.2
    calc |wP n m i ^ 2| * |piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1)) - p i * (1 - p i)|
        ≤ 1 * |piK (σ : Fin n → G) (i + 1) - p i| :=
          mul_le_mul hw2 (abs_var_sub_le _ _ (piK_nonneg _ i hin) (piK_le_one _ i hin) (hp i).1 (hp i).2)
            (abs_nonneg _) zero_le_one
      _ = |piK (σ : Fin n → G) (i + 1) - p i| := one_mul _
  have hidx : ∀ i ∈ range m,
      (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|) / Fintype.card (Fin n ≃ G)
        ≤ if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then s else 1 := by
    intro i hi
    have hin := lt_of_lt_of_le (mem_range.mp hi) hm
    split_ifs with hg
    · exact mean_abs_piK_dev e R i hg.1 hg.2 hsmall
    · rw [div_le_one hord]
      calc _ ≤ ∑ _σ : Fin n ≃ G, (1 : ℝ) := sum_le_sum (fun σ _ => by
            have h0 := piK_nonneg (σ : Fin n → G) i hin
            have h1 := piK_le_one (σ : Fin n → G) i hin
            rw [abs_le]; constructor <;> linarith [(hp i).1, (hp i).2])
        _ = Fintype.card (Fin n ≃ G) := by simp
  calc (∑ σ : Fin n ≃ G, |VcP (σ : Fin n → G) m - sig2nP n m|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, (∑ i ∈ range m, |piK (σ : Fin n → G) (i + 1) - p i|) / n)
          / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = (∑ i ∈ range m, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n := by
        rw [← sum_div, sum_comm, sum_div, sum_div, sum_div]
        refine sum_congr rfl (fun i _ => by ring)
    _ ≤ (∑ i ∈ range m, if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then s else 1) / n :=
        div_le_div_of_nonneg_right (sum_le_sum hidx) hn.le
    _ ≤ (n * s + ((Mpar R n : ℝ) + 3)) / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        rw [sum_ite]
        have h1 : ∑ _i ∈ (range m).filter (fun i => 1 ≤ i ∧ i + Mpar R n + 2 ≤ n), s ≤ n * s := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hs0
          have := card_le_card (filter_subset (fun i => 1 ≤ i ∧ i + Mpar R n + 2 ≤ n) (range m))
          rw [card_range] at this
          have : ((range m).filter (fun i => 1 ≤ i ∧ i + Mpar R n + 2 ≤ n)).card ≤ n := this.trans hm
          exact_mod_cast this
        have h2 : ∑ _i ∈ (range m).filter (fun i => ¬ (1 ≤ i ∧ i + Mpar R n + 2 ≤ n)), (1 : ℝ)
            ≤ (Mpar R n : ℝ) + 3 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          have hsub : (range m).filter (fun i => ¬ (1 ≤ i ∧ i + Mpar R n + 2 ≤ n))
              ⊆ (range n).filter (fun i => ¬ (1 ≤ i ∧ i + Mpar R n + 2 ≤ n)) :=
            filter_subset_filter _ (range_mono hm)
          have := (card_le_card hsub).trans (card_bad_range n (Mpar R n))
          exact_mod_cast this
        linarith
    _ = ((Mpar R n : ℝ) + 3) / n + s := by field_simp; ring

/-- **Uniform convergence of `E|Q_m - σ²_{n,m}|`.** -/
theorem hQ_uniformP : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G) (m : ℕ), m ≤ n →
    (∑ σ : Fin n ≃ G, |QvP (σ : Fin n → G) m - sig2nP n m|) / Fintype.card (Fin n ≃ G) < ε := by
  intro ε hε
  have hcA := ((tendsto_cA1 1).const_mul 3).add (tendsto_cA1 2)
  rw [mul_zero, add_zero] at hcA
  obtain ⟨R, hR⟩ := (hcA.eventually (gt_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))).exists
  set L := 3 * cA1 R 1 + cA1 R 2 with hL
  have hL0 : 0 ≤ L := by unfold cA1 at hL; rw [hL]; positivity
  have hsL : Real.sqrt L < ε / 2 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hR
  have hB : Tendsto (fun n : ℕ => Real.sqrt (1 / n) + (((Mpar R n : ℝ) + 3) / n
      + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)))
      atTop (𝓝 (Real.sqrt L)) := by
    have t1 : Tendsto (fun n : ℕ => Real.sqrt (1 / n)) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
      rwa [Real.sqrt_zero] at this
    have t2 := tendsto_Mpar_div R 3 (by norm_num)
    have t3 : Tendsto (fun n : ℕ => 1 / (Mpar R n : ℝ)) atTop (𝓝 0) := by
      exact (tendsto_inv_atTop_zero.comp (tendsto_Mpar R)).congr (fun n => by simp [one_div])
    have t4 := ((t3.add ((tendsto_errG R 1).const_mul 3)).add (tendsto_errG R 2)).sqrt
    rw [zero_add, ← hL] at t4
    have := t1.add (t2.add t4)
    rwa [zero_add, zero_add] at this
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
  refine ⟨N, fun n hn G _ _ _ e m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have q1 := mean_abs_QP_sub_VP e m hm
  have q2 := mean_abs_VcP e R h2 m hm
  have hpt : ∀ σ : Fin n ≃ G, |QvP (σ : Fin n → G) m - sig2nP n m|
      ≤ |QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m| + |VcP (σ : Fin n → G) m - sig2nP n m| :=
    fun σ => abs_sub_le _ _ _
  have : (∑ σ : Fin n ≃ G, |QvP (σ : Fin n → G) m - sig2nP n m|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, |QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m|) / Fintype.card (Fin n ≃ G)
        + (∑ σ : Fin n ≃ G, |VcP (σ : Fin n → G) m - sig2nP n m|) / Fintype.card (Fin n ≃ G) := by
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
  linarith

/-! ### The limiting variance -/

/-- `σ_α² = e^{-α} - (1+α) e^{-2α}`. -/
noncomputable def sig2P (α : ℝ) : ℝ := Real.exp (-α) - (1 + α) * Real.exp (-2 * α)

theorem sig2P_nonneg (α : ℝ) (hα : 0 ≤ α) : 0 ≤ sig2P α := by
  unfold sig2P
  have h1 : Real.exp (-α) = Real.exp (-2 * α) * Real.exp α := by rw [← Real.exp_add]; ring_nf
  have h2 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  rw [h1]
  nlinarith [Real.exp_pos (-2 * α)]

theorem sig2nP_eq (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    sig2nP n m = (1 - 1 / (n : ℝ)) ^ (m - 1) * (1 - (1 - 1 / (n : ℝ)) ^ m)
      - (m : ℝ) / n * ((1 - 1 / (n : ℝ)) ^ (m - 1)) ^ 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set q := 1 - 1 / (n : ℝ) with hq
  have hq1 : q ≠ 1 := by
    rw [hq]; intro h; have : 1 / (n : ℝ) = 0 := by linarith
    exact absurd this (by positivity)
  unfold sig2nP wP
  rw [← hq]
  have h1 : ∀ i ∈ range m, (q ^ (m - (i + 1))) ^ 2 * (q ^ i * (1 - q ^ i))
      = q ^ (m - 1) * q ^ (m - 1 - i) - q ^ (2 * (m - 1)) := by
    intro i hi
    have hi' := mem_range.mp hi
    have e1 : (q ^ (m - (i + 1))) ^ 2 * q ^ i = q ^ (m - 1) * q ^ (m - 1 - i) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have e2 : (q ^ (m - (i + 1))) ^ 2 * q ^ i * q ^ i = q ^ (2 * (m - 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    calc (q ^ (m - (i + 1))) ^ 2 * (q ^ i * (1 - q ^ i))
        = (q ^ (m - (i + 1))) ^ 2 * q ^ i - (q ^ (m - (i + 1))) ^ 2 * q ^ i * q ^ i := by ring
      _ = _ := by rw [e2, e1]
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hrefl : ∑ i ∈ range m, q ^ (m - 1 - i) = ∑ i ∈ range m, q ^ i := sum_range_reflect (fun i => q ^ i) m
  rw [hrefl, geom_sum_eq hq1]
  have hq1' : q - 1 = -(1 / (n : ℝ)) := by rw [hq]; ring
  rw [hq1', show (q ^ (m - 1)) ^ 2 = q ^ (2 * (m - 1)) by rw [← pow_mul, mul_comm]]
  field_simp
  ring

theorem tendsto_q_pow (ns ms : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (α : ℝ)
    (hα : Tendsto (fun j => (ms j : ℝ) / ns j) atTop (𝓝 α)) :
    Tendsto (fun j => (1 - 1 / (ns j : ℝ)) ^ (ms j)) atTop (𝓝 (Real.exp (-α))) := by
  have hqn : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
    have := Real.tendsto_one_add_div_pow_exp (-1)
    refine this.congr (fun n => ?_)
    congr 1; ring
  have h1 := hqn.comp hn
  have h2 := h1.rpow hα (Or.inl (Real.exp_pos _).ne')
  have hval : Real.exp (-1) ^ α = Real.exp (-α) := by rw [← Real.exp_mul]; ring_nf
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  have hN : (2 : ℝ) ≤ ns j := by exact_mod_cast hj
  have hx0 : (0 : ℝ) ≤ 1 - 1 / (ns j : ℝ) := by
    have : 1 / (ns j : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  simp only [Function.comp]
  rw [← Real.rpow_natCast (1 - 1 / (ns j : ℝ)) (ns j), ← Real.rpow_mul hx0,
    show ((ns j : ℕ) : ℝ) * ((ms j : ℝ) / ns j) = (ms j : ℝ) by field_simp, Real.rpow_natCast]

theorem tendsto_sig2nP (ns ms : ℕ → ℕ) (hn : Tendsto ns atTop atTop) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / ns j) atTop (𝓝 α)) :
    Tendsto (fun j => sig2nP (ns j) (ms j)) atTop (𝓝 (sig2P α)) := by
  have hqm := tendsto_q_pow ns ms hn α hα
  have hq : Tendsto (fun j => 1 - 1 / (ns j : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun j => 1 / (ns j : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hn
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hqm1 : Tendsto (fun j => (1 - 1 / (ns j : ℝ)) ^ (ms j) / (1 - 1 / (ns j : ℝ))) atTop
      (𝓝 (Real.exp (-α))) := by
    have := hqm.div hq one_ne_zero
    rwa [div_one] at this
  have hlim := (hqm1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hqm)).sub (hα.mul (hqm1.pow 2))
  have hval : Real.exp (-α) * (1 - Real.exp (-α)) - α * Real.exp (-α) ^ 2 = sig2P α := by
    unfold sig2P
    have : Real.exp (-2 * α) = Real.exp (-α) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ j in atTop, 0 < (ms j : ℝ) / ns j := hα.eventually (lt_mem_nhds hα0)
  filter_upwards [hn.eventually (eventually_ge_atTop 2), hpos] with j hj hp
  have hN : (2 : ℝ) ≤ ns j := by exact_mod_cast hj
  have hm1 : 1 ≤ ms j := by
    by_contra h
    have : ms j = 0 := by omega
    rw [this] at hp; simp at hp
  have hq0 : (1 - 1 / (ns j : ℝ)) ≠ 0 := by
    have : 1 / (ns j : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  rw [sig2nP_eq (ns j) (ms j) (by omega) hm1]
  have e : (1 - 1 / (ns j : ℝ)) ^ (ms j) / (1 - 1 / (ns j : ℝ)) = (1 - 1 / (ns j : ℝ)) ^ (ms j - 1) := by
    rw [div_eq_iff hq0, ← pow_succ, Nat.sub_add_cancel hm1]
  rw [e]

/-! ### The martingale CLT for `M_m` -/

/-- The normalized prefix martingale increments. -/
noncomputable def XmP (σ : Fin n ≃ G) (m k : ℕ) : ℝ := wP n m k * inc (σ : Fin n → G) k / Real.sqrt n

theorem sum_XmP (σ : Fin n ≃ G) (m : ℕ) :
    ∑ k ∈ range m, XmP σ m k = MpartP (σ : Fin n → G) m / Real.sqrt n := by
  unfold XmP MpartP
  rw [sum_div]

theorem sum_XmP_sq (σ : Fin n ≃ G) (m : ℕ) : ∑ k ∈ range m, XmP σ m k ^ 2 = QvP (σ : Fin n → G) m := by
  unfold XmP QvP
  rw [sum_div]
  refine sum_congr rfl (fun k _ => ?_)
  rw [div_pow, Real.sq_sqrt (n.cast_nonneg)]
  ring

theorem abs_XmP_le (σ : Fin n ≃ G) (m k : ℕ) (hk : k < n) : |XmP σ m k| ≤ 1 / Real.sqrt n := by
  unfold XmP
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hw := wP_nonneg_le n m k
  calc |wP n m k| * |inc (σ : Fin n → G) k| ≤ 1 * 1 :=
        mul_le_mul (by rw [abs_of_nonneg hw.1]; exact hw.2) (abs_inc_le _ k hk) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem QvP_le_one (σ : Fin n ≃ G) (m : ℕ) (hm : m ≤ n) : QvP (σ : Fin n → G) m ≤ 1 := by
  unfold QvP
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  rw [div_le_one hn]
  calc ∑ i ∈ range m, wP n m i ^ 2 * inc (σ : Fin n → G) i ^ 2 ≤ ∑ _i ∈ range m, (1 : ℝ) := by
        refine sum_le_sum (fun i hi => ?_)
        have hw := wP_nonneg_le n m i
        have h1 : wP n m i ^ 2 ≤ 1 := pow_le_one₀ hw.1 hw.2
        have h2 : inc (σ : Fin n → G) i ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (abs_inc_le _ i (lt_of_lt_of_le (mem_range.mp hi) hm))
        calc wP n m i ^ 2 * inc (σ : Fin n → G) i ^ 2 ≤ 1 * 1 :=
              mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := one_mul 1
    _ = m := by simp
    _ ≤ n := by exact_mod_cast hm

theorem XmP_mart (m k : ℕ) (hk : k < n) (φ : (Fin k → ℝ) → ℂ) :
    ∑ σ : Fin n ≃ G, φ (fun j => XmP σ m j) * (XmP σ m k : ℂ) = 0 := by
  have hinv : ∀ (σ : Fin n ≃ G) (b : Fin n), k ≤ b.val →
      (fun j : Fin k => XmP ((Equiv.swap ⟨k, hk⟩ b).trans σ) m j) = (fun j : Fin k => XmP σ m j) := by
    intro σ b hb
    funext j
    have hj := j.isLt
    unfold XmP inc
    rw [xi_swap_inv σ ⟨k, hk⟩ b (j.val + 1) j.isLt (by omega),
      piK_swap_inv σ ⟨k, hk⟩ b j.val j.isLt.le (by omega)]
  have hre := martingale_orth' (G := G) k hk (fun σ => (φ (fun j => XmP σ m j)).re)
    (fun σ b hb => by simp only [hinv σ b hb])
  have him := martingale_orth' (G := G) k hk (fun σ => (φ (fun j => XmP σ m j)).im)
    (fun σ b hb => by simp only [hinv σ b hb])
  have hX : ∀ σ : Fin n ≃ G, XmP σ m k
      = (wP n m k / Real.sqrt n) * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
    intro σ; unfold XmP inc; ring
  have hre' : ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).re * XmP σ m k = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).re
          * (wP n m k / Real.sqrt n * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)))
        = wP n m k / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).re
            * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [hre, mul_zero]
  have him' : ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).im * XmP σ m k = 0 := by
    simp_rw [hX]
    calc ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).im
          * (wP n m k / Real.sqrt n * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)))
        = wP n m k / Real.sqrt n * ∑ σ : Fin n ≃ G, (φ (fun j => XmP σ m j)).im
            * (xi (σ : Fin n → G) (k + 1) - piK (σ : Fin n → G) (k + 1)) := by
          rw [mul_sum]; exact sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [him, mul_zero]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.zero_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact hre'
  · rw [Complex.im_sum, Complex.zero_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact him'

/-- `σ_α²` as a nonnegative real. -/
noncomputable def sig2Pnn (α : ℝ) (hα : 0 ≤ α) : ℝ≥0 := ⟨sig2P α, sig2P_nonneg α hα⟩

/-- **The martingale part for the first `m` steps** satisfies `M_m/√n → 𝒩(0, σ_α²)` when `m/n → α > 0`. -/
theorem martingale_part_cltP (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (ms : ℕ → ℕ) (hms : ∀ j, ms j ≤ Fintype.card (Gs j)) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 α)) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        MpartP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms j) / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 (sig2Pnn α hα0.le)) := by
  have hcl : Tendsto (fun j => 1 / Real.sqrt (Fintype.card (Gs j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 / Real.sqrt m) atTop (𝓝 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr (fun m => ?_)
      rw [Real.sqrt_div' _ (m.cast_nonneg), Real.sqrt_one]
    exact h1.comp hG
  have hsig := tendsto_sig2nP (fun j => Fintype.card (Gs j)) ms hG α hα0 hα
  have hQ : Tendsto (fun j => (∑ σ : Fin (Fintype.card (Gs j)) ≃ Gs j,
      |∑ k ∈ range (ms j), XmP σ (ms j) k ^ 2 - ((sig2Pnn α hα0.le : ℝ≥0) : ℝ)|)
        / (Fintype.card (Fin (Fintype.card (Gs j)) ≃ Gs j) : ℝ)) atTop (𝓝 0) := by
    simp_rw [sum_XmP_sq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hQ_uniformP (ε / 2) (by positivity)
    obtain ⟨J1, hJ1⟩ := (tendsto_atTop.mp hG) N |>.exists_forall_of_atTop
    obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hsig) (ε / 2) (by positivity)
    refine ⟨max J1 J2, fun j hj => ?_⟩
    set n := Fintype.card (Gs j)
    haveI : Nonempty (Fin n ≃ Gs j) := ⟨(Fintype.equivFin (Gs j)).symm⟩
    have hord : (0 : ℝ) < Fintype.card (Fin n ≃ Gs j) := by exact_mod_cast Fintype.card_pos
    have h1 := hN n (hJ1 j (le_trans (le_max_left _ _) hj)) (Gs j) (Fintype.equivFin (Gs j)).symm (ms j) (hms j)
    have h2 := hJ2 j (le_trans (le_max_right _ _) hj)
    rw [Real.dist_eq] at h2
    have hval : ((sig2Pnn α hα0.le : ℝ≥0) : ℝ) = sig2P α := rfl
    rw [hval]
    have hpt : ∀ σ : Fin n ≃ Gs j, |QvP (σ : Fin n → Gs j) (ms j) - sig2P α|
        ≤ |QvP (σ : Fin n → Gs j) (ms j) - sig2nP n (ms j)| + |sig2nP n (ms j) - sig2P α| :=
      fun σ => abs_sub_le _ _ _
    have hle : (∑ σ : Fin n ≃ Gs j, |QvP (σ : Fin n → Gs j) (ms j) - sig2P α|) / Fintype.card (Fin n ≃ Gs j)
        ≤ (∑ σ : Fin n ≃ Gs j, |QvP (σ : Fin n → Gs j) (ms j) - sig2nP n (ms j)|) / Fintype.card (Fin n ≃ Gs j)
          + |sig2nP n (ms j) - sig2P α| := by
      calc _ ≤ (∑ σ : Fin n ≃ Gs j, (|QvP (σ : Fin n → Gs j) (ms j) - sig2nP n (ms j)|
              + |sig2nP n (ms j) - sig2P α|)) / Fintype.card (Fin n ≃ Gs j) :=
            div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
        _ = _ := by
            rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div]
            field_simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have key := MartingaleCLT.tendstoInDistribution_sum
    (Ω := fun j => Fin (Fintype.card (Gs j)) ≃ Gs j)
    (fun j k σ => XmP σ (ms j) k) ms
    (fun j k hk φ => XmP_mart (ms j) k (lt_of_lt_of_le hk (hms j)) φ)
    (fun j => 1 / Real.sqrt (Fintype.card (Gs j))) (fun j => by positivity)
    (fun j k hk σ => abs_XmP_le σ (ms j) k (lt_of_lt_of_le hk (hms j))) hcl 1
    (fun j σ => by rw [sum_XmP_sq]; exact QvP_le_one σ (ms j) (hms j)) (sig2Pnn α hα0.le) hQ
  simp_rw [sum_XmP] at key
  exact key

end CLT
end LevConjecture
