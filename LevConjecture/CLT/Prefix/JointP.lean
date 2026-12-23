import LevConjecture.CLT.Prefix.StatementP
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Prefix CLT, part 5: joint convergence at several times

**`clt_joint`.** Let `n_j = |G_j| → ∞` and, for `i < k`, `m_{i,j} ≤ n_j` with `m_{i,j}/n_j → α_i > 0`. Then the
vector `((N_{m_{i,j}} - c_{m_{i,j}})/√n_j)_{i<k}` converges in distribution to the centred Gaussian vector with
covariance `K(α_i, α_{i'})`, `K(α, β) = e^{-α∨β}(1 - e^{-α∧β}) - (α∧β) e^{-α-β} = e^{-α-β}(e^{α∧β} - 1 - α∧β)`.

By Cramér–Wold (via characteristic functions) it suffices to treat `Σ_i λ_i (N_{m_i} - c_{m_i})`. Its martingale
part has increments `W_t inc_t`, `W_t = Σ_i λ_i [t < m_i] q^{m_i - t - 1}`, and the quadratic variation tends to
`Σ λ_i λ_{i'} K(α_i, α_{i'})`; the bias is `Σ λ_i B_{m_i} = o(√n)` in `L²`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Complex
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} {k : ℕ}

/-! ### The combined weights -/

/-- `W_t = Σ_i λ_i [t < m_i] q^{m_i - t - 1}`. -/
noncomputable def WJ (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) : ℝ :=
  ∑ i, lam i * (if t < ms i then wP n (ms i) t else 0)

theorem abs_ite_wP_le (n m t : ℕ) : |(if t < m then wP n m t else 0)| ≤ 1 := by
  split_ifs
  · have hw := wP_nonneg_le n m t; rw [abs_of_nonneg hw.1]; exact hw.2
  · simp

theorem abs_WJ_le (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) :
    |WJ n lam ms t| ≤ ∑ i, |lam i| := by
  unfold WJ
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  calc |lam i| * |(if t < ms i then wP n (ms i) t else 0)| ≤ |lam i| * 1 :=
        mul_le_mul_of_nonneg_left (abs_ite_wP_le n (ms i) t) (abs_nonneg _)
    _ = |lam i| := mul_one _

theorem WJ_sq_le (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (t : ℕ) :
    WJ n lam ms t ^ 2 ≤ (∑ i, |lam i|) ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_WJ_le n lam ms t) 2

/-- The combined martingale part. -/
noncomputable def MJ (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : ℝ :=
  ∑ t ∈ range n, WJ n lam ms t * inc σ t

theorem MJ_eq (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (hms : ∀ i, ms i ≤ n) :
    MJ σ lam ms = ∑ i, lam i * MpartP σ (ms i) := by
  unfold MJ WJ MpartP
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  have h1 : ∀ t ∈ range n, lam i * (if t < ms i then wP n (ms i) t else 0) * inc σ t
      = if t < ms i then lam i * (wP n (ms i) t * inc σ t) else 0 := by
    intro t _; split_ifs <;> ring
  rw [sum_congr rfl h1, ← sum_filter]
  have h2 : (range n).filter (fun t => t < ms i) = range (ms i) := by
    ext t; simp only [mem_filter, mem_range]; have := hms i; omega
  rw [h2]

/-- The combined bias part. -/
noncomputable def BJ (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : ℝ :=
  ∑ i, lam i * BpartP σ (ms i)

theorem LJ_decomp (σ : Fin n → G) (hn : 0 < n) (lam : Fin k → ℝ) (ms : Fin k → ℕ) (hms : ∀ i, ms i ≤ n) :
    ∑ i, lam i * ((Prefix.NdistP σ (ms i) : ℝ) - cP n (ms i)) = MJ σ lam ms + BJ σ lam ms := by
  rw [MJ_eq σ lam ms hms, BJ, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [decompositionP σ hn (ms i) (hms i)]; ring

theorem BJ_sq_le (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    BJ σ lam ms ^ 2 ≤ k * ∑ i, lam i ^ 2 * BpartP σ (ms i) ^ 2 := by
  unfold BJ
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) (fun i => lam i * BpartP σ (ms i))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  calc _ ≤ (k : ℝ) * ∑ i, (lam i * BpartP σ (ms i)) ^ 2 := h
    _ = _ := by congr 1; refine sum_congr rfl (fun i _ => by ring)

/-! ### Quadratic variation of the combined martingale -/

noncomputable def QJ (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : ℝ :=
  (∑ t ∈ range n, WJ n lam ms t ^ 2 * inc σ t ^ 2) / n

noncomputable def VJ (σ : Fin n → G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : ℝ :=
  (∑ t ∈ range n, WJ n lam ms t ^ 2 * (piK σ (t + 1) * (1 - piK σ (t + 1)))) / n

noncomputable def sigJ (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) : ℝ :=
  (∑ t ∈ range n, WJ n lam ms t ^ 2 * ((1 - 1 / (n : ℝ)) ^ t * (1 - (1 - 1 / (n : ℝ)) ^ t))) / n

theorem mean_abs_QJ_sub_VJ (e : Fin n ≃ G) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    (∑ σ : Fin n ≃ G, |QJ (σ : Fin n → G) lam ms - VJ (σ : Fin n → G) lam ms|) / Fintype.card (Fin n ≃ G)
      ≤ Real.sqrt ((∑ i, |lam i|) ^ 4 * (1 / n)) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  refine (mean_abs_le_sqrt _).trans (Real.sqrt_le_sqrt ?_)
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  set Λ := ∑ i, |lam i| with hΛ
  have hΛ0 : 0 ≤ Λ := sum_nonneg (fun i _ => abs_nonneg _)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0; simp [QJ, VJ]
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdiff : ∀ σ : Fin n ≃ G, QJ (σ : Fin n → G) lam ms - VJ (σ : Fin n → G) lam ms
      = (∑ t ∈ range n, WJ n lam ms t ^ 2 * Zt (σ : Fin n → G) t) / n := by
    intro σ
    unfold QJ VJ
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl (fun t _ => ?_)
    rw [← inc_sq_sub]; ring
  have hsq : ∀ σ : Fin n ≃ G, (QJ (σ : Fin n → G) lam ms - VJ (σ : Fin n → G) lam ms) ^ 2
      = (∑ i ∈ range n, ∑ j ∈ range n,
          WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms j ^ 2 * Zt (σ : Fin n → G) j))
        / ((n : ℝ) * n) := by
    intro σ
    rw [hdiff, div_pow, pow_two (∑ t ∈ range n, WJ n lam ms t ^ 2 * Zt (σ : Fin n → G) t), sum_mul_sum,
      pow_two (n : ℝ)]
  simp_rw [hsq]
  rw [← sum_div, sum_comm]
  have hoff : ∀ i ∈ range n, ∑ σ : Fin n ≃ G, ∑ j ∈ range n,
        WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms j ^ 2 * Zt (σ : Fin n → G) j)
      = ∑ σ : Fin n ≃ G, WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i
          * (WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i) := by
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
    calc ∑ σ : Fin n ≃ G, WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms j ^ 2 * Zt (σ : Fin n → G) j)
        = (WJ n lam ms i ^ 2 * WJ n lam ms j ^ 2)
            * ∑ σ : Fin n ≃ G, Zt (σ : Fin n → G) i * Zt (σ : Fin n → G) j := by
          rw [mul_sum]; refine sum_congr rfl (fun σ _ => by ring)
      _ = 0 := by rw [this, mul_zero]
  rw [sum_congr rfl hoff]
  have hdiag : ∀ i ∈ range n, ∑ σ : Fin n ≃ G,
      WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i)
        ≤ Λ ^ 4 * Fintype.card (Fin n ≃ G) := by
    intro i hi
    have hin := mem_range.mp hi
    calc _ ≤ ∑ _σ : Fin n ≃ G, Λ ^ 4 := by
          refine sum_le_sum (fun σ _ => ?_)
          have hw2 := WJ_sq_le n lam ms i
          have hz := abs_Zt_le (σ : Fin n → G) i hin
          have hz2 : Zt (σ : Fin n → G) i ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
          have hw4 : (WJ n lam ms i ^ 2) ^ 2 ≤ Λ ^ 4 := by
            calc (WJ n lam ms i ^ 2) ^ 2 ≤ (Λ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hw2 2
              _ = Λ ^ 4 := by ring
          calc WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i)
              = (WJ n lam ms i ^ 2) ^ 2 * Zt (σ : Fin n → G) i ^ 2 := by ring
            _ ≤ Λ ^ 4 * 1 := mul_le_mul hw4 hz2 (by positivity) (by positivity)
            _ = Λ ^ 4 := mul_one _
      _ = Λ ^ 4 * Fintype.card (Fin n ≃ G) := by simp [mul_comm]
  calc (∑ i ∈ range n, ∑ σ : Fin n ≃ G,
          WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i * (WJ n lam ms i ^ 2 * Zt (σ : Fin n → G) i))
        / ((n : ℝ) * n) / Fintype.card (Fin n ≃ G)
      ≤ (∑ _i ∈ range n, Λ ^ 4 * (Fintype.card (Fin n ≃ G) : ℝ)) / ((n : ℝ) * n)
          / Fintype.card (Fin n ≃ G) := by
        apply div_le_div_of_nonneg_right _ hord.le
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum hdiag
    _ = Λ ^ 4 * (1 / n) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

theorem mean_abs_VJ (e : Fin n ≃ G) (R : ℕ) (hsmall : 4 * ((R + 1 + 2) * Mpar R n) ≤ n)
    (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    (∑ σ : Fin n ≃ G, |VJ (σ : Fin n → G) lam ms - sigJ n lam ms|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ i, |lam i|) ^ 2 * (((Mpar R n : ℝ) + 3) / n
          + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)) := by
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  have hnpos : 0 < n := by unfold Mpar at hsmall; nlinarith
  have hn : (0 : ℝ) < n := by exact_mod_cast hnpos
  set Λ := ∑ i, |lam i| with hΛ
  have hΛ2 : 0 ≤ Λ ^ 2 := sq_nonneg _
  set s := Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set p : ℕ → ℝ := fun i => (1 - 1 / (n : ℝ)) ^ i
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hnpos
    have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
  have hpt : ∀ σ : Fin n ≃ G, |VJ (σ : Fin n → G) lam ms - sigJ n lam ms|
      ≤ Λ ^ 2 * ((∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n) := by
    intro σ
    unfold VJ sigJ
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn, mul_div_assoc', mul_sum]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
    have hin := mem_range.mp hi
    rw [← mul_sub, abs_mul]
    have hw2 : |WJ n lam ms i ^ 2| ≤ Λ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; exact WJ_sq_le n lam ms i
    exact mul_le_mul hw2 (abs_var_sub_le _ _ (piK_nonneg _ i hin) (piK_le_one _ i hin) (hp i).1 (hp i).2)
      (abs_nonneg _) hΛ2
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
  have hcore : (∑ i ∈ range n, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n ≤ ((Mpar R n : ℝ) + 3) / n + s := by
    calc _ ≤ (∑ i ∈ range n, if 1 ≤ i ∧ i + Mpar R n + 2 ≤ n then s else 1) / n :=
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
  calc (∑ σ : Fin n ≃ G, |VJ (σ : Fin n → G) lam ms - sigJ n lam ms|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, Λ ^ 2 * ((∑ i ∈ range n, |piK (σ : Fin n → G) (i + 1) - p i|) / n))
          / Fintype.card (Fin n ≃ G) :=
        div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
    _ = Λ ^ 2 * ((∑ i ∈ range n, (∑ σ : Fin n ≃ G, |piK (σ : Fin n → G) (i + 1) - p i|)
          / Fintype.card (Fin n ≃ G)) / n) := by
        rw [← mul_sum, mul_div_assoc]
        congr 1
        rw [← sum_div, sum_comm, sum_div, sum_div, sum_div]
        refine sum_congr rfl (fun i _ => by ring)
    _ ≤ Λ ^ 2 * (((Mpar R n : ℝ) + 3) / n + s) := mul_le_mul_of_nonneg_left hcore hΛ2

/-- **Uniform convergence of `E|Q - σ²_n|` for the combined martingale.** -/
theorem hQ_uniformJ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : Fin n ≃ G) (k : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ),
    (∑ σ : Fin n ≃ G, |QJ (σ : Fin n → G) lam ms - sigJ n lam ms|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ i, |lam i|) ^ 2 * ε := by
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
  refine ⟨N, fun n hn G _ _ _ e k lam ms => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  set Λ := ∑ i, |lam i| with hΛ
  have hΛ0 : 0 ≤ Λ := sum_nonneg (fun i _ => abs_nonneg _)
  have q1 := mean_abs_QJ_sub_VJ e lam ms
  have q2 := mean_abs_VJ e R h2 lam ms
  rw [← hΛ] at q1 q2
  have hsq : Real.sqrt (Λ ^ 4 * (1 / n)) = Λ ^ 2 * Real.sqrt (1 / n) := by
    rw [Real.sqrt_mul (by positivity), show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq] at q1
  have hpt : ∀ σ : Fin n ≃ G, |QJ (σ : Fin n → G) lam ms - sigJ n lam ms|
      ≤ |QJ (σ : Fin n → G) lam ms - VJ (σ : Fin n → G) lam ms| + |VJ (σ : Fin n → G) lam ms - sigJ n lam ms| :=
    fun σ => abs_sub_le _ _ _
  have : (∑ σ : Fin n ≃ G, |QJ (σ : Fin n → G) lam ms - sigJ n lam ms|) / Fintype.card (Fin n ≃ G)
      ≤ (∑ σ : Fin n ≃ G, |QJ (σ : Fin n → G) lam ms - VJ (σ : Fin n → G) lam ms|) / Fintype.card (Fin n ≃ G)
        + (∑ σ : Fin n ≃ G, |VJ (σ : Fin n → G) lam ms - sigJ n lam ms|) / Fintype.card (Fin n ≃ G) := by
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => hpt σ)) hord.le
  have hb : Λ ^ 2 * Real.sqrt (1 / n) + Λ ^ 2 * (((Mpar R n : ℝ) + 3) / n
      + Real.sqrt (1 / (Mpar R n : ℝ) + 3 * errG R n 1 + errG R n 2)) ≤ Λ ^ 2 * ε := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

/-! ### The limiting covariance -/

/-- `C_n(a, b) = (1/n) Σ_{t < a ∧ b} q^{a-t-1} q^{b-t-1} q^t (1 - q^t)`. -/
noncomputable def Cn (n a b : ℕ) : ℝ :=
  (∑ t ∈ range n, (if t < a then wP n a t else 0) * (if t < b then wP n b t else 0)
      * ((1 - 1 / (n : ℝ)) ^ t * (1 - (1 - 1 / (n : ℝ)) ^ t))) / n

theorem sigJ_eq (n : ℕ) (lam : Fin k → ℝ) (ms : Fin k → ℕ) :
    sigJ n lam ms = ∑ i, ∑ i', lam i * lam i' * Cn n (ms i) (ms i') := by
  have hpt : ∀ t ∈ range n, WJ n lam ms t ^ 2 * ((1 - 1 / (n : ℝ)) ^ t * (1 - (1 - 1 / (n : ℝ)) ^ t))
      = ∑ i, ∑ i', lam i * lam i' * ((if t < ms i then wP n (ms i) t else 0)
          * (if t < ms i' then wP n (ms i') t else 0)
          * ((1 - 1 / (n : ℝ)) ^ t * (1 - (1 - 1 / (n : ℝ)) ^ t))) := by
    intro t _
    unfold WJ
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_mul]
    refine sum_congr rfl (fun i' _ => by ring)
  unfold sigJ
  rw [sum_congr rfl hpt, sum_comm, sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm, sum_div]
  refine sum_congr rfl (fun i' _ => ?_)
  unfold Cn
  rw [← mul_sum, mul_div_assoc]

theorem Cn_comm (n a b : ℕ) : Cn n a b = Cn n b a := by
  unfold Cn; congr 1; refine sum_congr rfl (fun t _ => by ring)

theorem Cn_eq (n a b : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    Cn n a b = (1 - 1 / (n : ℝ)) ^ (b - 1) * (1 - (1 - 1 / (n : ℝ)) ^ a)
      - (a : ℝ) / n * (1 - 1 / (n : ℝ)) ^ (a + b - 2) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set q := 1 - 1 / (n : ℝ) with hq
  have hq1 : q ≠ 1 := by
    rw [hq]; intro h; have : 1 / (n : ℝ) = 0 := by linarith
    exact absurd this (by positivity)
  unfold Cn wP
  rw [← hq]
  have h1 : ∀ t ∈ range n, (if t < a then q ^ (a - (t + 1)) else 0) * (if t < b then q ^ (b - (t + 1)) else 0)
      * (q ^ t * (1 - q ^ t)) = if t < a then q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * (q ^ t * (1 - q ^ t)) else 0 := by
    intro t _
    by_cases ht : t < a
    · rw [if_pos ht, if_pos (by omega), if_pos ht]
    · rw [if_neg ht, if_neg ht]; ring
  rw [sum_congr rfl h1, ← sum_filter]
  have h2 : (range n).filter (fun t => t < a) = range a := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [h2]
  have h3 : ∀ t ∈ range a, q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * (q ^ t * (1 - q ^ t))
      = q ^ (b - 1) * q ^ (a - 1 - t) - q ^ (a + b - 2) := by
    intro t ht
    have ht' := mem_range.mp ht
    have e1 : q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * q ^ t = q ^ (b - 1) * q ^ (a - 1 - t) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have e2 : q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * q ^ t * q ^ t = q ^ (a + b - 2) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    calc q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * (q ^ t * (1 - q ^ t))
        = q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * q ^ t
          - q ^ (a - (t + 1)) * q ^ (b - (t + 1)) * q ^ t * q ^ t := by ring
      _ = _ := by rw [e2, e1]
  rw [sum_congr rfl h3, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hrefl : ∑ i ∈ range a, q ^ (a - 1 - i) = ∑ i ∈ range a, q ^ i := sum_range_reflect (fun i => q ^ i) a
  rw [hrefl, geom_sum_eq hq1]
  have hq1' : q - 1 = -(1 / (n : ℝ)) := by rw [hq]; ring
  rw [hq1']
  field_simp
  ring

end CLT
end LevConjecture
