import LevConjecture.CLT.Prefix.MartP
import LevConjecture.CLT.Statement
import LevConjecture.Prefix.Variance

/-!
# Prefix CLT, part 4: the central limit theorem for the first `m` steps

**`clt_prefix`.** Let `G_j` be finite abelian groups with `n_j = |G_j| → ∞` and `m_j ≤ n_j` with
`m_j / n_j → α > 0`. Then `(N_{m_j} - n_j(1 - (1 - 1/n_j)^{m_j})) / √n_j → 𝒩(0, e^{-α} - (1+α) e^{-2α})`.

The bias part `B_m` satisfies `E B_m² = o(n)` uniformly in `m` (`mean_B_sq_smallP`), by
`E B_m² = Var N_m - E M_m² + (E N_m - c_m)² - 2 keyErrP`, the variance theorem for the first `m` steps,
the second-order mean, `key_hypP`, and `|V_occ(n,m) - n σ²_{n,m}| ≤ 20` (`Vocc_sig2nP`).
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Complex
open scoped NNReal

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-! ### `V_occ(n,m) = n σ²_{n,m} + O(1)` -/

set_option maxHeartbeats 1600000 in
theorem Vocc_sig2nP (n m : ℕ) (hn : 4 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n) :
    |Prefix.VoccP n m - n * sig2nP n m| ≤ 20 := by
  have hN4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hmN : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [sig2nP_eq n m (by omega) hm1]
  unfold Prefix.VoccP
  set N := (n : ℝ) with hNdef
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hN2 : (0 : ℝ) < N - 2 := by linarith
  set q := 1 - 1 / N with hq
  set p := 1 - 2 / N with hp
  have hq0 : q ≠ 0 := by
    have : 1 / N ≤ 1 / 4 := by gcongr
    rw [hq]; linarith
  have hqv : q = (N - 1) / N := by rw [hq]; field_simp
  have hp0 : 0 < p := by
    have : 2 / N ≤ 2 / 4 := by gcongr
    rw [hp]; linarith
  have hp1 : p ≤ 1 := by have : 0 ≤ 2 / N := by positivity
                         rw [hp]; linarith
  have hq0' : 0 ≤ q := by
    have : 1 / N ≤ 1 / 4 := by gcongr
    rw [hq]; linarith
  have hq1 : q ≤ 1 := by have : 0 ≤ 1 / N := by positivity
                         rw [hq]; linarith
  set a := q ^ m with ha
  set b := p ^ m with hb
  have hb0 : 0 < b := pow_pos hp0 m
  have hb1 : b ≤ 1 := pow_le_one₀ hp0.le hp1
  have ha0 : 0 ≤ a := pow_nonneg hq0' m
  have ha1 : a ≤ 1 := pow_le_one₀ hq0' hq1
  set y := 1 / (N * (N - 2)) with hy
  have hy0 : 0 ≤ y := by positivity
  set A := (1 + y) ^ m with hA
  have hsq : q ^ 2 = p * (1 + y) := by rw [hq, hp, hy]; field_simp; ring
  have hAeq : A = a ^ 2 / b := by
    rw [eq_div_iff hb0.ne', hA, ha, hb, ← pow_mul, mul_comm m 2, pow_mul, hsq, mul_pow]; ring
  have hcq : q ^ (m - 1) = a / q := by
    rw [ha, eq_div_iff hq0, ← pow_succ, Nat.sub_add_cancel hm1]
  have h2m : q ^ (2 * m) = a ^ 2 := by rw [ha, ← pow_mul, mul_comm]
  set r := N / (N - 1) with hr
  set E := N ^ 2 / (N - 1) * (A * m / (N - 1) - (A - 1) * (N - 2)) with hE
  have hD : N * a + N * (N - 1) * b - N ^ 2 * q ^ (2 * m)
      - N * (q ^ (m - 1) * (1 - a) - (m : ℝ) / N * (q ^ (m - 1)) ^ 2)
      = -a * r + b * (r + E) := by
    rw [h2m, hcq, hr, hE, hAeq, hqv]
    field_simp
    ring
  rw [hD]
  -- bounds on `A`
  set t := (m : ℝ) * y with ht
  have ht0 : 0 ≤ t := by positivity
  have htN : t * (N * (N - 2)) = m := by rw [ht, hy]; field_simp
  have ht1 : t ≤ 1 / (N - 2) := by
    rw [ht, hy, le_div_iff₀ hN2]
    rw [show (m : ℝ) * (1 / (N * (N - 2))) * (N - 2) = m / N by field_simp]
    rw [div_le_one hN0]; exact hmN
  have ht12 : t ≤ 1 / 2 := by
    have : 1 / (N - 2) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have hA_lo : 1 + t ≤ A := by
    rw [hA, ht]
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ y by linarith) m
    linarith
  have hA_hi : A ≤ 1 + t + t ^ 2 := by
    have h1 : (1 + y) ^ m ≤ Real.exp y ^ m := by
      apply pow_le_pow_left₀ (by linarith)
      have := Real.add_one_le_exp y; linarith
    have h2 : Real.exp y ^ m = Real.exp t := by rw [← Real.exp_nat_mul]
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; linarith)
    have h4 := (abs_le.mp h3).2
    rw [hA]; linarith
  -- `P = E (N-1)² / N²`
  set P := (m : ℝ) + (A - 1) * m - (A - 1) * (N - 2) * (N - 1) with hP
  have hEP : E * (N - 1) ^ 2 = N ^ 2 * P := by rw [hE, hP]; field_simp; ring
  have h5 : t * (N - 2) * (N - 1) = m - m / N := by
    have : t * (N - 2) = m / N := by
      rw [eq_div_iff hN0.ne']; linarith [htN]
    rw [this]; field_simp
  have hmN' : (m : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact hmN
  have hmN0 : 0 ≤ (m : ℝ) / N := by positivity
  have hP_lo : -((N - 1) / (N - 2)) ≤ P := by
    have h1 : (A - 1) * (N - 2) * (N - 1) ≤ (t + t ^ 2) * (N - 2) * (N - 1) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN2.le) hN1.le
    have h2 : 0 ≤ (A - 1) * m := mul_nonneg (by linarith) hm0
    have h4 : t ^ 2 * (N - 2) * (N - 1) ≤ (N - 1) / (N - 2) := by
      have : t ^ 2 ≤ (1 / (N - 2)) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
      have e : (1 / (N - 2)) ^ 2 * (N - 2) * (N - 1) = (N - 1) / (N - 2) := by field_simp
      rw [← e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hN2.le) hN1.le
    rw [hP]
    linarith
  have hP_hi : P ≤ 5 := by
    have h10 : t * (N - 2) * (N - 1) ≤ (A - 1) * (N - 2) * (N - 1) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN2.le) hN1.le
    have h6 : (A - 1) * m ≤ (t + t ^ 2) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h7 : t ^ 2 ≤ t := by nlinarith
    have h7' : t ^ 2 * m ≤ t * m := mul_le_mul_of_nonneg_right h7 hm0
    have h8 : t * m ≤ 2 := by
      have e : t * m = (m : ℝ) * m / (N * (N - 2)) := by rw [ht, hy]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have hmm : (m : ℝ) * m ≤ N * N := mul_le_mul hmN hmN hm0 hN0.le
      nlinarith
    rw [hP]
    linarith
  have hE_lo : -3 ≤ E := by
    have h1 : N ^ 2 * (-((N - 1) / (N - 2))) ≤ N ^ 2 * P := mul_le_mul_of_nonneg_left hP_lo (by positivity)
    have h2 : N ^ 2 * ((N - 1) / (N - 2)) ≤ 3 * (N - 1) ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hN2]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ N - 4) (by linarith : (0 : ℝ) ≤ 2 * N - 1)) hN1.le]
    have h3 : -3 * (N - 1) ^ 2 ≤ E * (N - 1) ^ 2 := by rw [hEP]; linarith
    have hpos : (0 : ℝ) < (N - 1) ^ 2 := by positivity
    exact le_of_mul_le_mul_right h3 hpos
  have hE_hi : E ≤ 9 := by
    have h1 : N ^ 2 * P ≤ N ^ 2 * 5 := mul_le_mul_of_nonneg_left hP_hi (by positivity)
    have h2 : N ^ 2 * 5 ≤ 9 * (N - 1) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N - 4) (by linarith : (0 : ℝ) ≤ 4 * N - 2)]
    have h3 : E * (N - 1) ^ 2 ≤ 9 * (N - 1) ^ 2 := by rw [hEP]; linarith
    have hpos : (0 : ℝ) < (N - 1) ^ 2 := by positivity
    exact le_of_mul_le_mul_right h3 hpos
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hN1]; linarith
  have hr2 : r ≤ 4 / 3 := by rw [hr, div_le_iff₀ hN1]; linarith
  have har : a * r ≤ 4 / 3 := by nlinarith [mul_le_mul ha1 hr2 (by linarith) zero_le_one]
  have har0 : 0 ≤ a * r := by positivity
  have hbr : b * r ≤ 4 / 3 := by nlinarith [mul_le_mul hb1 hr2 (by linarith) zero_le_one]
  have hbr0 : 0 ≤ b * r := by positivity
  have hbE1 : b * E ≤ 9 := by nlinarith [mul_le_mul_of_nonneg_left hE_hi hb0.le]
  have hbE2 : -3 ≤ b * E := by nlinarith [mul_le_mul_of_nonneg_left hE_lo hb0.le]
  rw [abs_le]; constructor <;> linarith

/-! ### `E B_m²` -/

theorem sum_N_mul_MpartP (m : ℕ) :
    ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * MpartP (σ : Fin n → G) m
      = ∑ i ∈ range m, wP n m i * ∑ σ : Fin n ≃ G,
          (Prefix.NdistP (σ : Fin n → G) m : ℝ) * inc (σ : Fin n → G) i := by
  unfold MpartP
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun σ _ => by ring))

theorem sum_B_sqP (hn : 0 < n) (m : ℕ) (hm : m ≤ n) :
    ∑ σ : Fin n ≃ G, BpartP (σ : Fin n → G) m ^ 2
      = ∑ σ : Fin n ≃ G, ((Prefix.NdistP (σ : Fin n → G) m : ℝ) - cP n m) ^ 2
        - 2 * ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * MpartP (σ : Fin n → G) m
        + ∑ σ : Fin n ≃ G, MpartP (σ : Fin n → G) m ^ 2 := by
  have hB : ∀ σ : Fin n ≃ G, BpartP (σ : Fin n → G) m
      = ((Prefix.NdistP (σ : Fin n → G) m : ℝ) - cP n m) - MpartP (σ : Fin n → G) m := by
    intro σ
    have := decompositionP (σ : Fin n → G) hn m hm
    linarith
  have hM := sum_MpartP (G := G) (n := n) m hm
  have hexp : ∀ σ : Fin n ≃ G, BpartP (σ : Fin n → G) m ^ 2
      = ((Prefix.NdistP (σ : Fin n → G) m : ℝ) - cP n m) ^ 2
        - 2 * ((Prefix.NdistP (σ : Fin n → G) m : ℝ) * MpartP (σ : Fin n → G) m)
        + 2 * cP n m * MpartP (σ : Fin n → G) m + MpartP (σ : Fin n → G) m ^ 2 := by
    intro σ; rw [hB]; ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hM]
  ring

theorem mean_B_sqP (hn : 0 < n) (e : Fin n ≃ G) (m : ℕ) (hm : m ≤ n) :
    (∑ σ : Fin n ≃ G, BpartP (σ : Fin n → G) m ^ 2) / Fintype.card (Fin n ≃ G)
      = Prefix.VarNP G n m
        - n * ((∑ σ : Fin n ≃ G, VcP (σ : Fin n → G) m) / Fintype.card (Fin n ≃ G))
        + (Prefix.ENP G n m - cP n m) ^ 2
        - 2 * keyErrP G n m := by
  unfold Prefix.VarNP Prefix.ENP
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set Nc := (Fintype.card (Fin n ≃ G) : ℝ)
  have hM2 := sum_MpartP_sq (G := G) (n := n) m hm
  have hVc : ∑ σ : Fin n ≃ G, VcP (σ : Fin n → G) m
      = (∑ i ∈ range m, wP n m i ^ 2 *
          ∑ σ : Fin n ≃ G, piK (σ : Fin n → G) (i + 1) * (1 - piK (σ : Fin n → G) (i + 1))) / n := by
    unfold VcP
    rw [← sum_div, sum_comm]
    simp_rw [mul_sum]
  have hkey : keyErrP G n m * Nc
      = ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * MpartP (σ : Fin n → G) m
        - ∑ σ : Fin n ≃ G, MpartP (σ : Fin n → G) m ^ 2 := by
    rw [sum_N_mul_MpartP, hM2]
    unfold keyErrP
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have hc0 : (Fintype.card (Fin n ≃ G) : ℝ) ≠ 0 := hord.ne'
    simp only [Nc]
    field_simp
  have hsq : ∑ σ : Fin n ≃ G, ((Prefix.NdistP (σ : Fin n → G) m : ℝ) - cP n m) ^ 2
      = ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) ^ 2
        - 2 * cP n m * ∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) + Nc * cP n m ^ 2 := by
    have : ∀ σ : Fin n ≃ G, ((Prefix.NdistP (σ : Fin n → G) m : ℝ) - cP n m) ^ 2
        = (Prefix.NdistP (σ : Fin n → G) m : ℝ) ^ 2 - 2 * cP n m * (Prefix.NdistP (σ : Fin n → G) m : ℝ)
          + cP n m ^ 2 := by
      intro σ; ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hk : keyErrP G n m = (∑ σ : Fin n ≃ G, (Prefix.NdistP (σ : Fin n → G) m : ℝ) * MpartP (σ : Fin n → G) m
        - ∑ σ : Fin n ≃ G, MpartP (σ : Fin n → G) m ^ 2) / Nc := by
    rw [← hkey]; field_simp
  rw [sum_B_sqP hn m hm, hVc, hk, hM2]
  rw [hsq]
  field_simp
  ring

/-- **`E B_m² = o(n)`**, uniformly over groups and `2 ≤ m ≤ n`, given `KeyHypP`. -/
theorem mean_B_sq_smallP (hK : KeyHypP) : ∀ ε > 0, ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (m : ℕ), N0 ≤ Fintype.card G → 2 ≤ m → m ≤ Fintype.card G →
    (∑ σ : Fin (Fintype.card G) ≃ G, BpartP (σ : Fin (Fintype.card G) → G) m ^ 2)
      / Fintype.card (Fin (Fintype.card G) ≃ G) ≤ ε * Fintype.card G := by
  intro ε hε
  obtain ⟨C1, hC1⟩ := Prefix.variance_thmP
  obtain ⟨C2, hC2⟩ := Prefix.second_orderP_thm
  obtain ⟨N1, hN1⟩ := hK (ε / 8) (by positivity)
  obtain ⟨N2, hN2⟩ := hQ_uniformP (ε / 8) (by positivity)
  have t1 := (tendsto_logpow_succ_div 2).const_mul (|C1|)
  have t2 := (tendsto_one_div_atTop_nhds_zero_nat).sqrt
  have t3 := (tendsto_logpow_succ_div 2).const_mul (|C2|)
  have t4 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (24 : ℝ)
  simp only [mul_zero] at t1 t3 t4
  rw [Real.sqrt_zero] at t2
  have e1 := t1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  have e2 := t2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  have e3 := t3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have e4 := t4.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
  obtain ⟨N3, hN3⟩ := (e1.and (e2.and (e3.and e4))).exists_forall_of_atTop
  refine ⟨max (max N1 N2) (max N3 4), fun G _ _ _ m hn hm2 hm => ?_⟩
  set n := Fintype.card G with hndef
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨d1, d2, d3, d4⟩ := hN3 n hn3
  have hnpos : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [mean_B_sqP hnpos e m hm]
  -- Var N_m
  have hV := hC1 G m hm2 hm
  have hO := Vocc_sig2nP n m hn4 (by omega) hm
  -- E V_m
  have hVc : |(∑ σ : Fin n ≃ G, VcP (σ : Fin n → G) m) / Fintype.card (Fin n ≃ G) - sig2nP n m|
      ≤ Real.sqrt (1 / n) + ε / 8 := by
    have hq := (hN2 n hn2 G e m hm).le
    have hqv := mean_abs_QP_sub_VP e m hm
    rw [show (∑ σ : Fin n ≃ G, VcP (σ : Fin n → G) m) / Fintype.card (Fin n ≃ G) - sig2nP n m
      = (∑ σ : Fin n ≃ G, (VcP (σ : Fin n → G) m - sig2nP n m)) / Fintype.card (Fin n ≃ G) by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp]
    rw [abs_div, abs_of_pos hord]
    calc |∑ σ : Fin n ≃ G, (VcP (σ : Fin n → G) m - sig2nP n m)| / Fintype.card (Fin n ≃ G)
        ≤ (∑ σ : Fin n ≃ G, (|QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m|
            + |QvP (σ : Fin n → G) m - sig2nP n m|)) / Fintype.card (Fin n ≃ G) := by
          apply div_le_div_of_nonneg_right _ hord.le
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => ?_))
          calc |VcP (σ : Fin n → G) m - sig2nP n m|
              = |(QvP (σ : Fin n → G) m - sig2nP n m) - (QvP (σ : Fin n → G) m - VcP (σ : Fin n → G) m)| := by
                ring_nf
            _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
      _ = _ := by rw [sum_add_distrib, add_div]
      _ ≤ _ := add_le_add hqv hq
  -- E N_m
  have hE := hC2 G m hm2 hm
  obtain ⟨ht1, ht2⟩ := tcount_bounds G
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have hτ0 : 0 ≤ ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) := by
    apply div_nonneg _ hn1R.le
    have : (1 : ℝ) ≤ tcount G := by exact_mod_cast ht1
    linarith
  have hτ1 : ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hn1R]
    have : (tcount G : ℝ) ≤ n := by exact_mod_cast ht2
    linarith
  have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hN]; exact_mod_cast (show 1 ≤ n by omega)
  have hq1 : 1 - 1 / (n : ℝ) ≤ 1 := by have : 0 ≤ 1 / (n : ℝ) := by positivity
                                       linarith
  have hc0 : 0 ≤ ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n := by positivity
  have hc1 : ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n ≤ 1 := by
    rw [div_le_one hN]
    have h1 : (1 - 1 / (n : ℝ)) ^ (m - 3) ≤ 1 := pow_le_one₀ hq0 hq1
    have h2 : ((m - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show m - 2 ≤ n by omega)
    calc ((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) ≤ (n : ℝ) * 1 :=
          mul_le_mul h2 h1 (pow_nonneg hq0 _) hN.le
      _ = n := mul_one _
  have hcorr : 0 ≤ ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n)
      ∧ ((tcount G : ℝ) - 1) / ((n : ℝ) - 1) * (((m - 2 : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 3) / n) ≤ 1 :=
    ⟨mul_nonneg hτ0 hc0, by nlinarith⟩
  have hC2b : C2 * Real.log ((n : ℝ) + 1) ^ 2 / n ≤ 1 := by
    have := d3.le
    have hl : 0 ≤ Real.log ((n : ℝ) + 1) ^ 2 / n := by positivity
    have : C2 * (Real.log ((n : ℝ) + 1) ^ 2 / n) ≤ |C2| * (Real.log ((n : ℝ) + 1) ^ 2 / n) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hl
    rw [mul_div_assoc]; linarith
  have hEN : (Prefix.ENP G n m - cP n m) ^ 2 ≤ 4 := by
    have habs : |Prefix.ENP G n m - cP n m| ≤ 2 := by
      unfold cP
      rw [abs_le] at hE ⊢
      constructor <;> linarith [hcorr.1, hcorr.2]
    have := sq_abs (Prefix.ENP G n m - cP n m)
    rw [← this]
    have h0 := abs_nonneg (Prefix.ENP G n m - cP n m)
    nlinarith
  have hkey := hN1 G m hn1 hm
  rw [abs_le] at hV hO hVc hkey
  have d1' : |C1| * Real.log ((n : ℝ) + 1) ^ 2 ≤ ε / 8 * n := by
    have := d1.le
    rw [mul_div_assoc', div_le_iff₀ hN] at this
    exact this
  have hC1' : C1 * Real.log ((n : ℝ) + 1) ^ 2 ≤ |C1| * Real.log ((n : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have d2' : Real.sqrt (1 / n) ≤ ε / 8 := d2.le
  have d4' : (24 : ℝ) ≤ ε / 8 * n := by
    have := d4.le
    rw [mul_one_div, div_le_iff₀ hN] at this
    exact this
  have hnV : (n : ℝ) * ((∑ σ : Fin n ≃ G, VcP (σ : Fin n → G) m) / Fintype.card (Fin n ≃ G))
      ≥ n * sig2nP n m - n * (Real.sqrt (1 / n) + ε / 8) := by
    have := mul_le_mul_of_nonneg_left hVc.1 hN.le
    nlinarith
  have hsq : (n : ℝ) * Real.sqrt (1 / n) ≤ ε / 8 * n := by
    have := mul_le_mul_of_nonneg_left d2' hN.le; linarith
  linarith [hV.1, hV.2, hO.1, hO.2, hkey.1, hkey.2]

/-- **CLT for the first `m` steps.** If `|G_j| → ∞` and `m_j/|G_j| → α > 0` (`m_j ≤ |G_j|`), then
    `(N_{m_j} - n_j(1 - (1-1/n_j)^{m_j}))/√n_j → 𝒩(0, e^{-α} - (1+α)e^{-2α})`, given `KeyHypP`. -/
theorem clt_prefix_of_key (hK : KeyHypP) (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (ms : ℕ → ℕ) (hms : ∀ j, ms j ≤ Fintype.card (Gs j)) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 α)) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms j) : ℝ) - cP (Fintype.card (Gs j)) (ms j))
          / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 (sig2Pnn α hα0.le)) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun j => Measurable.of_discrete.aemeasurable)
    measurable_id.aemeasurable (fun t => ?_)
  have hM := (martingale_part_cltP Gs hG ms hms α hα0 hα).tendsto_charFun t
  -- eventually `m_j ≥ 2`
  have hm2 : ∀ᶠ j in atTop, 2 ≤ ms j := by
    have h1 : ∀ᶠ j in atTop, α / 2 < (ms j : ℝ) / Fintype.card (Gs j) :=
      hα.eventually (lt_mem_nhds (show α / 2 < α by linarith))
    have h2 : ∀ᶠ j in atTop, 4 / α ≤ (Fintype.card (Gs j) : ℝ) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hG
      exact this.eventually (eventually_ge_atTop _)
    filter_upwards [h1, h2] with j hj1 hj2
    have hnpos : (0 : ℝ) < Fintype.card (Gs j) := lt_of_lt_of_le (by positivity) hj2
    rw [lt_div_iff₀ hnpos] at hj1
    have : (2 : ℝ) < ms j := by
      have e : α / 2 * (4 / α) = 2 := by field_simp; ring
      have := mul_le_mul_of_nonneg_left hj2 (show (0 : ℝ) ≤ α / 2 by positivity)
      linarith
    have : 2 < ms j := by exact_mod_cast this
    omega
  set a : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
      ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms j) : ℝ) - cP (Fintype.card (Gs j)) (ms j))
        / Real.sqrt (Fintype.card (Gs j)))) t with ha
  set b : ℕ → ℂ := fun j => charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j))).map
    (fun σ : Fin (Fintype.card (Gs j)) ≃ Gs j =>
      MpartP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms j) / Real.sqrt (Fintype.card (Gs j)))) t with hb
  have hdiff : Tendsto (fun j => ‖a j - b j‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := mean_B_sq_smallP hK ((ε / (|t| + 1)) ^ 2) (by positivity)
    obtain ⟨J, hJ⟩ := ((tendsto_atTop.mp hG) (max N0 1)).and hm2 |>.exists_forall_of_atTop
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨hnj, hmj⟩ := hJ j hj
    set n := Fintype.card (Gs j)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnj
    have hnN : N0 ≤ n := le_trans (le_max_left _ _) hnj
    have hN : (0 : ℝ) < n := by exact_mod_cast hn1
    have hord : (0 : ℝ) < Fintype.card (Fin n ≃ Gs j) := by exact_mod_cast Fintype.card_pos
    have hB := hN0 (Gs j) (ms j) hnN hmj (hms j)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    simp only [ha, hb]
    rw [MartingaleCLT.charFun_uniformOn_map, MartingaleCLT.charFun_uniformOn_map, ← sub_div,
      ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hpt : ∀ σ : Fin n ≃ Gs j,
        ‖Complex.exp (((t * (((Prefix.NdistP (σ : Fin n → Gs j) (ms j) : ℝ) - cP n (ms j)) / Real.sqrt n) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (MpartP (σ : Fin n → Gs j) (ms j) / Real.sqrt n) : ℝ) : ℂ) * I)‖
        ≤ |t| * |BpartP (σ : Fin n → Gs j) (ms j)| / Real.sqrt n := by
      intro σ
      refine (norm_cexp_sub_cexp _ _).trans (le_of_eq ?_)
      have hdec := decompositionP (σ : Fin n → Gs j) (by omega) (ms j) (hms j)
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
      have : t * (((Prefix.NdistP (σ : Fin n → Gs j) (ms j) : ℝ) - cP n (ms j)) / Real.sqrt n)
          - t * (MpartP (σ : Fin n → Gs j) (ms j) / Real.sqrt n)
          = t * (BpartP (σ : Fin n → Gs j) (ms j) / Real.sqrt n) := by
        rw [hdec]; ring
      rw [this, abs_mul, abs_div, abs_of_pos hs]; ring
    calc ‖∑ σ : Fin n ≃ Gs j,
          (Complex.exp (((t * (((Prefix.NdistP (σ : Fin n → Gs j) (ms j) : ℝ) - cP n (ms j)) / Real.sqrt n) : ℝ) : ℂ) * I)
          - Complex.exp (((t * (MpartP (σ : Fin n → Gs j) (ms j) / Real.sqrt n) : ℝ) : ℂ) * I))‖
          / (Fintype.card (Fin n ≃ Gs j) : ℝ)
        ≤ (∑ σ : Fin n ≃ Gs j, |t| * |BpartP (σ : Fin n → Gs j) (ms j)| / Real.sqrt n)
          / Fintype.card (Fin n ≃ Gs j) :=
          div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum (fun σ _ => hpt σ))) hord.le
      _ = |t| / Real.sqrt n * ((∑ σ : Fin n ≃ Gs j, |BpartP (σ : Fin n → Gs j) (ms j)|)
            / Fintype.card (Fin n ≃ Gs j)) := by
          rw [mul_div_assoc', mul_sum, sum_div, sum_div]
          refine sum_congr rfl (fun σ _ => by ring)
      _ ≤ |t| / Real.sqrt n * Real.sqrt ((∑ σ : Fin n ≃ Gs j, BpartP (σ : Fin n → Gs j) (ms j) ^ 2)
            / Fintype.card (Fin n ≃ Gs j)) :=
          mul_le_mul_of_nonneg_left (mean_abs_le_sqrt _) (by positivity)
      _ ≤ |t| / Real.sqrt n * Real.sqrt ((ε / (|t| + 1)) ^ 2 * n) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)
      _ = |t| * (ε / (|t| + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
          field_simp
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg t]
  have hd : Tendsto (fun j => a j - b j) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  have := hd.add hM
  rw [zero_add] at this
  refine this.congr (fun j => ?_)
  simp only [ha, hb]
  ring

/-- **The central limit theorem for the first `m` steps.** For finite abelian groups `G_j` with
    `n_j = |G_j| → ∞` and `m_j ≤ n_j`, `m_j/n_j → α > 0`:
    `(N_{m_j} - n_j(1 - (1 - 1/n_j)^{m_j})) / √n_j → 𝒩(0, e^{-α} - (1+α)e^{-2α})`. -/
theorem clt_prefix (Gs : ℕ → Type) [∀ j, AddCommGroup (Gs j)] [∀ j, Fintype (Gs j)]
    [∀ j, DecidableEq (Gs j)] (hG : Tendsto (fun j => Fintype.card (Gs j)) atTop atTop)
    (ms : ℕ → ℕ) (hms : ∀ j, ms j ≤ Fintype.card (Gs j)) (α : ℝ) (hα0 : 0 < α)
    (hα : Tendsto (fun j => (ms j : ℝ) / Fintype.card (Gs j)) atTop (𝓝 α)) :
    TendstoInDistribution
      (fun j (σ : Fin (Fintype.card (Gs j)) ≃ Gs j) =>
        ((Prefix.NdistP (σ : Fin (Fintype.card (Gs j)) → Gs j) (ms j) : ℝ) - cP (Fintype.card (Gs j)) (ms j))
          / Real.sqrt (Fintype.card (Gs j)))
      atTop (id : ℝ → ℝ) (fun j => uniformOn (Set.univ : Set (Fin (Fintype.card (Gs j)) ≃ Gs j)))
      (gaussianReal 0 (sig2Pnn α hα0.le)) :=
  clt_prefix_of_key key_hypP Gs hG ms hms α hα0 hα

end CLT
end LevConjecture
