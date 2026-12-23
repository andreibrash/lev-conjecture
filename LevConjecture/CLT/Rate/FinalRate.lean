import LevConjecture.CLT.Rate.KeyRate
import LevConjecture.CLT.Statement
import MartingaleCLT.Stopped

/-!
# Rate, part 4: a rate of convergence in the central limit theorem

* `B_rate`: `E B² ≤ 40 n e^{-c/5}` for all large `n`, uniformly over groups (`c = ⌈log(n+1)⌉`).
* `clt_rate`: there is a constant `C` such that for every finite abelian group `G` of order `n` and
  every real `t` with `|t| ≤ n^{1/20}`,
  `‖φ_n(t) - e^{-σ²t²/2}‖ ≤ C (1 + |t|)³ n^{-1/10}`,
  where `φ_n` is the characteristic function of `(N - n(1 - (1 - 1/n)^n)) / √n`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory Complex

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

theorem sqrt_inv_n_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (1 / (n : ℝ)) ≤ 3 * Real.exp (-((1 / 5 : ℝ) * (cpar n : ℕ))) := by
  apply sqrt_le_of_le_sq (by positivity)
  have hinv := inv_n_le' n hn
  have h1 : Real.exp (-(cpar n : ℝ)) ≤ Real.exp (-((1 / 5 : ℝ) * (cpar n : ℕ))) ^ 2 := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ cpar n := Nat.cast_nonneg _
    push_cast; nlinarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **`E B² ≤ 40 n e^{-c/5}`** for all large `n`. -/
theorem B_rate : ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    N0 ≤ Fintype.card G →
    (∑ σ : Fin (Fintype.card G) ≃ G, Bpart (σ : Fin (Fintype.card G) → G) ^ 2)
      / Fintype.card (Fin (Fintype.card G) ≃ G)
      ≤ 40 * Fintype.card G * Real.exp (-((1 / 5 : ℝ) * (cpar (Fintype.card G) : ℕ))) := by
  obtain ⟨C1, hC1⟩ := variance_thm
  obtain ⟨C2, hC2⟩ := main_theorem
  have ev := (quad_rate.and (keyErr_rate.and ((eventually_ge_atTop 2).and
    (eventually_poly_exp_le (6 * (|C1| + 4 * C2 ^ 2)) 2 1 (1 / 5) (by positivity) (by norm_num)))))
  obtain ⟨N0, hN0⟩ := ev.exists_forall_of_atTop
  refine ⟨N0, fun G _ _ _ hn => ?_⟩
  set n := Fintype.card G with hndef
  obtain ⟨hq, hk, hn2, hlog⟩ := hN0 n hn
  have hnpos : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [mean_B_sq hnpos e]
  set c := cpar n with hcdef
  set x := Real.exp (-((1 / 5 : ℝ) * (c : ℕ))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  -- Var N
  have hV := (hC1 G hn2).2
  have hVar' : VarN G n ≤ n * sig2 + |C1| * Real.log ((n : ℝ) + 1) ^ 2 := by
    have hV2 := (abs_le.mp hV).2
    have e' : (Real.exp (-1) - 2 * Real.exp (-2)) * (n : ℝ) = n * sig2 := by unfold sig2; ring
    rw [e'] at hV2
    have h2 : C1 * Real.log ((n : ℝ) + 1) ^ 2 ≤ |C1| * Real.log ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  -- E Vc
  have hq' := hq G e
  have hVc : sig2 - 12 * x ≤ (∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G) := by
    have hqv := mean_abs_Q_sub_V e
    have hs := sqrt_inv_n_le n (by omega)
    rw [← hcdef, ← hx] at hs
    have hbound : (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G) ≤ 12 * x := by
      calc (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G)
          ≤ (∑ σ : Fin n ≃ G, (|Qv (σ : Fin n → G) - Vc (σ : Fin n → G)| + |Qv (σ : Fin n → G) - sig2|))
              / Fintype.card (Fin n ≃ G) := by
            apply div_le_div_of_nonneg_right _ hord.le
            refine sum_le_sum (fun σ _ => ?_)
            calc |Vc (σ : Fin n → G) - sig2|
                = |(Qv (σ : Fin n → G) - sig2) - (Qv (σ : Fin n → G) - Vc (σ : Fin n → G))| := by ring_nf
              _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
        _ = _ := by rw [sum_add_distrib, add_div]
        _ ≤ Real.sqrt (1 / n) + 9 * x := add_le_add hqv hq'
        _ ≤ 12 * x := by linarith
    have : sig2 - (∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G)
        ≤ (∑ σ : Fin n ≃ G, |Vc (σ : Fin n → G) - sig2|) / Fintype.card (Fin n ≃ G) := by
      rw [show sig2 - (∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G)
        = (∑ σ : Fin n ≃ G, (sig2 - Vc (σ : Fin n → G))) / Fintype.card (Fin n ≃ G) by
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp]
      apply div_le_div_of_nonneg_right _ hord.le
      exact sum_le_sum (fun σ _ => by rw [abs_sub_comm]; exact le_abs_self _)
    linarith
  -- E N
  have hE := hC2 G
  have hEN : ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n) ^ 2
      ≤ 2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2 := by
    have : |(∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n|
        ≤ C2 * Real.log ((n : ℝ) + 1) + C2 := hE
    have hab := sq_abs ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n)
    rw [← hab]
    have h0 := abs_nonneg ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n)
    nlinarith [sq_nonneg (C2 * Real.log ((n : ℝ) + 1) - C2)]
  -- logarithmic terms
  have hl : Real.log ((n : ℝ) + 1) ≤ c := log_le_cpar n
  have hl0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogsum : |C1| * Real.log ((n : ℝ) + 1) ^ 2 + (2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2)
      ≤ n * x := by
    have h1 : |C1| * Real.log ((n : ℝ) + 1) ^ 2 + (2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2)
        ≤ (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 := by
      have hlc : Real.log ((n : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hl0 (by linarith) 2
      have h1c : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hC1 := abs_nonneg C1
      have hC2s := sq_nonneg C2
      nlinarith
    have hinv := inv_n_le' n (by omega)
    have h2 : (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 * (1 / n) ≤ x := by
      have hpos : 0 ≤ (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 := by positivity
      calc _ ≤ (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 * (6 * Real.exp (-(c : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv hpos
        _ = 6 * (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 * Real.exp (-(1 * (c : ℝ))) := by ring_nf
        _ ≤ x := hlog
    have h3 : (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 ≤ n * x := by
      rw [mul_one_div, div_le_iff₀ hN] at h2; linarith
    linarith
  have hkey := hk G e
  have hkey' := (abs_le.mp hkey).1
  have hVarN : (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G)
      - ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G)) ^ 2 = VarN G n := rfl
  rw [hVarN]
  have hnVc : (n : ℝ) * (sig2 - 12 * x) ≤ n * ((∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G)) :=
    mul_le_mul_of_nonneg_left hVc hN.le
  have e1 : (n : ℝ) * (sig2 - 12 * x) = n * sig2 - 12 * (n * x) := by ring
  have e2 : 9 * (n : ℝ) * x = 9 * (n * x) := by ring
  have e3 : 40 * (n : ℝ) * x = 40 * (n * x) := by ring
  rw [e2] at hkey'
  rw [e3]
  have hnx : 0 ≤ (n : ℝ) * x := by positivity
  linarith

/-- `‖(1/|Ω|) ∑ e^{i a_ω}‖ ≤ 1`. -/
theorem norm_avg_exp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) :
    ‖(∑ ω, Complex.exp ((a ω : ℂ) * I)) / (Fintype.card Ω : ℂ)‖ ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_one hc]
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 3200000 in
/-- **A rate of convergence in the central limit theorem.** There is a constant `C` such that for
every finite abelian group `G` of order `n` and every real `t` with `|t| ≤ n^{1/20}`, the
characteristic function of `(N - n(1 - (1 - 1/n)^n))/√n` differs from that of `𝒩(0, e⁻¹ - 2e⁻²)`
by at most `C (1 + |t|)³ n^{-1/10}`. -/
theorem clt_rate : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (t : ℝ),
    |t| ≤ (Fintype.card G : ℝ) ^ ((1 : ℝ) / 20) →
    ‖charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).map
        (fun σ : Fin (Fintype.card G) ≃ G =>
          ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - cN (Fintype.card G)) / Real.sqrt (Fintype.card G))) t
      - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
      ≤ C * (1 + |t|) ^ 3 * (Fintype.card G : ℝ) ^ (-(1 : ℝ) / 10) := by
  obtain ⟨NB, hB⟩ := B_rate
  obtain ⟨NQ, hQ⟩ := (quad_rate.and (eventually_ge_atTop 1)).exists_forall_of_atTop
  set N := max (max NB NQ) 2 with hNdef
  refine ⟨max 800 (2 * (N : ℝ) ^ ((1 : ℝ) / 10)), fun G _ _ _ t ht => ?_⟩
  set n := Fintype.card G with hndef
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [MartingaleCLT.charFun_uniformOn_map]
  have ht3 : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
  have hrp0 : 0 < (n : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_pos_of_pos hN _
  by_cases hsmall : n < N
  · -- small `n`: both terms have modulus at most `1`
    have h1 := norm_avg_exp_le (fun σ : Fin n ≃ G =>
      t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n))
    have h2 : ‖((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by have := sig2_nonneg; nlinarith [sq_nonneg t])
    have hle : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ) - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by beta_reduce at h1; linarith)
    refine hle.trans ?_
    have hNn : (n : ℝ) ≤ N := by exact_mod_cast hsmall.le
    have hpow : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      have h3 : (N : ℝ) ^ (-(1 : ℝ) / 10) ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_nonpos hN hNn (by norm_num)
      have h4 : (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ (-(1 : ℝ) / 10) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hC : 2 * (N : ℝ) ^ ((1 : ℝ) / 10) ≤ max 800 (2 * (N : ℝ) ^ ((1 : ℝ) / 10)) := le_max_right _ _
    have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    calc (2 : ℝ) ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 10)) := by linarith
      _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 10) * 1 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by ring
      _ ≤ max 800 (2 * (N : ℝ) ^ ((1 : ℝ) / 10)) * (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
          gcongr
  · -- large `n`
    push_neg at hsmall
    have hnB : NB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hnQ : NQ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    obtain ⟨hq, _⟩ := hQ n hnQ
    have hq' := hq G e
    have hBn := hB G hnB
    set c := cpar n with hcdef
    set y := Real.exp (-((1 / 10 : ℝ) * (c : ℕ))) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _; nlinarith)
    have hyy : y ^ 2 = Real.exp (-((1 / 5 : ℝ) * (c : ℕ))) := by
      rw [hy, ← Real.exp_nat_mul]; ring_nf
    have hc0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
    -- `y ≤ n^{-1/10}`, `t² y ≤ 1`
    have hlogn : Real.log n ≤ (c : ℕ) := by
      have := log_le_cpar n
      have : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hN (by linarith)
      linarith
    have hyn : y ≤ (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      rw [Real.rpow_def_of_pos hN, hy]
      apply Real.exp_le_exp.mpr; nlinarith
    have ht2 : t ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h0 : 0 ≤ |t| := abs_nonneg t
      calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ h0 ht 2
        _ = (n : ℝ) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
    have hty : t ^ 2 * y ≤ 1 := by
      have : (n : ℝ) ^ ((1 : ℝ) / 10) * y ≤ 1 := by
        rw [Real.rpow_def_of_pos hN, hy, ← Real.exp_add]
        apply Real.exp_le_one_iff.mpr; nlinarith
      nlinarith
    -- `1/n ≤ 6 y²`, `1/√n ≤ 3 y`
    have hinv : 1 / (n : ℝ) ≤ 6 * y ^ 2 := by
      have h := inv_n_le' n hn1
      have : Real.exp (-(c : ℝ)) ≤ y ^ 2 := by
        rw [hyy]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
      linarith
    have hsq : 1 / Real.sqrt n ≤ 3 * y := by
      rw [one_div, ← Real.sqrt_inv, ← one_div]
      apply sqrt_le_of_le_sq (by positivity)
      nlinarith
    -- the bias part
    have hAB : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I))
          / (Fintype.card (Fin n ≃ G) : ℂ)
        - (∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
          / (Fintype.card (Fin n ≃ G) : ℂ)‖ ≤ 7 * |t| * y := by
      rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
      have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hN
      have hpt : ∀ σ : Fin n ≃ G,
          ‖Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I)
            - Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I)‖
          ≤ |t| * |Bpart (σ : Fin n → G)| / Real.sqrt n := by
        intro σ
        refine (norm_cexp_sub_cexp _ _).trans (le_of_eq ?_)
        have hdec := decomposition (σ : Fin n → G) (by omega)
        have hB' : (Ndist (σ : Fin n → G) : ℝ) - cN n
            = Mpart (σ : Fin n → G) + Bpart (σ : Fin n → G) := by unfold cN; linarith
        have : t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n)
            - t * (Mpart (σ : Fin n → G) / Real.sqrt n) = t * (Bpart (σ : Fin n → G) / Real.sqrt n) := by
          rw [hB']; ring
        rw [this, abs_mul, abs_div, abs_of_pos hs]; ring
      have hsqrtB : Real.sqrt ((∑ σ : Fin n ≃ G, Bpart (σ : Fin n → G) ^ 2) / Fintype.card (Fin n ≃ G))
          ≤ Real.sqrt n * (7 * y) := by
        rw [← Real.sqrt_sq (show 0 ≤ 7 * y by positivity), ← Real.sqrt_mul hN.le]
        apply Real.sqrt_le_sqrt
        refine hBn.trans ?_
        rw [← hyy]; nlinarith
      calc ‖∑ σ : Fin n ≃ G, (Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I)
            - Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))‖
            / (Fintype.card (Fin n ≃ G) : ℝ)
          ≤ (∑ σ : Fin n ≃ G, |t| * |Bpart (σ : Fin n → G)| / Real.sqrt n)
            / Fintype.card (Fin n ≃ G) :=
            div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum (fun σ _ => hpt σ))) hord.le
        _ = |t| / Real.sqrt n * ((∑ σ : Fin n ≃ G, |Bpart (σ : Fin n → G)|) / Fintype.card (Fin n ≃ G)) := by
            rw [mul_div_assoc', mul_sum, sum_div, sum_div]
            refine sum_congr rfl (fun σ _ => by ring)
        _ ≤ |t| / Real.sqrt n * Real.sqrt ((∑ σ : Fin n ≃ G, Bpart (σ : Fin n → G) ^ 2)
              / Fintype.card (Fin n ≃ G)) :=
            mul_le_mul_of_nonneg_left (mean_abs_le_sqrt _) (by positivity)
        _ ≤ |t| / Real.sqrt n * (Real.sqrt n * (7 * y)) :=
            mul_le_mul_of_nonneg_left hsqrtB (by positivity)
        _ = 7 * |t| * y := by field_simp
    -- the martingale part
    have hst := MartingaleCLT.charFun_bound_stopped (fun k (σ : Fin n ≃ G) => Xm σ k) n
      (fun k hk φ => Xm_mart k hk φ) t (1 / Real.sqrt n) sig2 y 1 sig2_nonneg hy0 (by positivity)
      (fun k hk σ => abs_Xm_le σ k hk) (fun σ => by rw [sum_Xm_sq]; exact Qv_le_one σ)
    simp_rw [sum_Xm, sum_Xm_sq] at hst
    set ε := (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / (Fintype.card (Fin n ≃ G) : ℝ) with hεdef
    have hε : ε ≤ 9 * y ^ 2 := by rw [hyy]; exact hq'
    have hε0 : 0 ≤ ε := by positivity
    have hεy : ε / y ≤ 9 * y := by rw [div_le_iff₀ hy0]; nlinarith
    have hsig1 : sig2 ≤ 1 := by
      unfold sig2
      have := Real.exp_pos (-2)
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hc2 : (1 / Real.sqrt n) ^ 2 = 1 / n := by
      rw [div_pow, one_pow, Real.sq_sqrt hN.le]
    have hc2' : (1 / Real.sqrt n) ^ 2 ≤ 1 := by
      rw [hc2, div_le_one hN]; exact_mod_cast hn1
    have hexp : Real.exp (t ^ 2 * (y + (1 / Real.sqrt n) ^ 2) / 2) ≤ 81 := by
      have harg : t ^ 2 * (y + (1 / Real.sqrt n) ^ 2) / 2 ≤ 4 := by
        rw [hc2]
        have : 1 / (n : ℝ) ≤ 6 * y := by nlinarith
        have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith
      have h3 := exp_one_le_three
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.exp (t ^ 2 * (y + (1 / Real.sqrt n) ^ 2) / 2) ≤ Real.exp 4 := Real.exp_le_exp.mpr harg
        _ = Real.exp 1 ^ 4 := this
        _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 4
        _ = 81 := by norm_num
    have hM : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
          / (Fintype.card (Fin n ≃ G) : ℂ) - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
        ≤ 18 * y + 18 * |t| ^ 3 * y + 729 * t ^ 2 * y := by
      refine hst.trans ?_
      have hA : 2 * (ε / y) ≤ 18 * y := by linarith
      have hB2 : 2 * |t| ^ 3 * (1 / Real.sqrt n) * (sig2 + y + (1 / Real.sqrt n) ^ 2) ≤ 18 * |t| ^ 3 * y := by
        have h3 : sig2 + y + (1 / Real.sqrt n) ^ 2 ≤ 3 := by linarith
        have ht3 : 0 ≤ |t| ^ 3 := by positivity
        have hs0 : 0 ≤ 1 / Real.sqrt n := by positivity
        calc 2 * |t| ^ 3 * (1 / Real.sqrt n) * (sig2 + y + (1 / Real.sqrt n) ^ 2)
            ≤ 2 * |t| ^ 3 * (3 * y) * 3 := by
              have hpos : 0 ≤ sig2 + y + (1 / Real.sqrt n) ^ 2 := by have := sig2_nonneg; positivity
              gcongr
          _ = 18 * |t| ^ 3 * y := by ring
      have hC : Real.exp (t ^ 2 * (y + (1 / Real.sqrt n) ^ 2) / 2) * (t ^ 2 / 2) * (ε + 1 * (ε / y))
          ≤ 729 * t ^ 2 * y := by
        have h1 : ε + 1 * (ε / y) ≤ 18 * y := by nlinarith
        have ht0 : 0 ≤ t ^ 2 / 2 := by positivity
        have h0 : 0 ≤ ε + 1 * (ε / y) := by positivity
        calc Real.exp (t ^ 2 * (y + (1 / Real.sqrt n) ^ 2) / 2) * (t ^ 2 / 2) * (ε + 1 * (ε / y))
            ≤ 81 * (t ^ 2 / 2) * (18 * y) := by gcongr
          _ = 729 * t ^ 2 * y := by ring
      linarith
    -- assemble
    have htot : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I))
          / (Fintype.card (Fin n ≃ G) : ℂ) - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
        ≤ 7 * |t| * y + (18 * y + 18 * |t| ^ 3 * y + 729 * t ^ 2 * y) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _
        ((∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
          / (Fintype.card (Fin n ≃ G) : ℂ)) _).trans ?_
      exact add_le_add hAB hM
    refine htot.trans ?_
    have ha := abs_nonneg t
    have hpoly : 7 * |t| * y + (18 * y + 18 * |t| ^ 3 * y + 729 * t ^ 2 * y) ≤ 800 * (1 + |t|) ^ 3 * y := by
      have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [this]
      have hexpand : (1 + |t|) ^ 3 = 1 + 3 * |t| + 3 * |t| ^ 2 + |t| ^ 3 := by ring
      rw [hexpand]
      have h2 : 0 ≤ |t| ^ 2 * y := by positivity
      have h3 : 0 ≤ |t| ^ 3 * y := by positivity
      have h1 : 0 ≤ |t| * y := by positivity
      nlinarith
    calc 7 * |t| * y + (18 * y + 18 * |t| ^ 3 * y + 729 * t ^ 2 * y) ≤ 800 * (1 + |t|) ^ 3 * y := hpoly
      _ ≤ max 800 (2 * (N : ℝ) ^ ((1 : ℝ) / 10)) * (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
          gcongr
          exact le_max_left _ _

end CLT
end LevConjecture
