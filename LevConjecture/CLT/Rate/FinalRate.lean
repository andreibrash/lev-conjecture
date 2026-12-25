import LevConjecture.CLT.Rate.KeyRate
import LevConjecture.CLT.Statement
import MartingaleCLT.Stopped

/-!
# Rate, part 4: a rate of convergence in the central limit theorem

* `B_rate`: for every `η > 0`, `E B² ≤ e^{ηc}` for all large `n`, uniformly over groups
  (`c = ⌈log(n+1)⌉`), so `E B² = n^{o(1)}`.
* `clt_rate`: for every `ε > 0` there is a constant `C` such that for every finite abelian group `G`
  of order `n` and every real `t`,
  `‖φ_n(t) - e^{-σ²t²/2}‖ ≤ C (1 + |t|)³ n^{-1/2+ε}`,
  where `φ_n` is the characteristic function of `(N - n(1 - (1 - 1/n)^n)) / √n`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory Complex

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

set_option maxHeartbeats 1600000 in
/-- **`E B² ≤ e^{ηc}`** for every `η > 0` and all large `n`. -/
theorem B_rate (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G], N0 ≤ Fintype.card G →
    (∑ σ : Fin (Fintype.card G) ≃ G, Bpart (σ : Fin (Fintype.card G) → G) ^ 2)
      / Fintype.card (Fin (Fintype.card G) ≃ G)
      ≤ Real.exp (η * (cpar (Fintype.card G) : ℕ)) := by
  obtain ⟨C1, hC1⟩ := variance_thm
  obtain ⟨C2, hC2⟩ := main_theorem
  obtain ⟨K, hK1, hK⟩ := errG_rate (η / 2) (by linarith)
  have ev := (hK.and ((eventually_Rg_sizes K).and ((keyErr_rate (η / 2) (by linarith)).and
    ((eventually_ge_atTop 2).and
    (eventually_poly_le_exp (|C1| + 4 * C2 ^ 2 + 50) 2 (η / 2) (by positivity) (by linarith))))))
  obtain ⟨N0, hN0⟩ := ev.exists_forall_of_atTop
  refine ⟨N0, fun G _ _ _ hn => ?_⟩
  set n := Fintype.card G with hndef
  obtain ⟨herr, hsz, hk, hn2, hpoly⟩ := hN0 n hn
  have hnpos : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hnpos
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [mean_B_sq hnpos e]
  have hVcge := mean_Vc_ge e (Rg K n) hn2 hsz.2
  have hM := Mpar_Rg_le K n
  have hlogn := log_n_le_cpar n (by omega)
  have hnc := n_le_exp_cpar n
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  set s := Real.exp (η / 2 * (c : ℕ)) with hs
  have hs0 : 0 < s := Real.exp_pos _
  -- Var N
  have hV := (hC1 G hn2).2
  have hVar' : VarN G n ≤ n * sig2 + |C1| * Real.log ((n : ℝ) + 1) ^ 2 := by
    have hV2 := (abs_le.mp hV).2
    have e' : (Real.exp (-1) - 2 * Real.exp (-2)) * (n : ℝ) = n * sig2 := by unfold sig2; ring
    rw [e'] at hV2
    have h2 : C1 * Real.log ((n : ℝ) + 1) ^ 2 ≤ |C1| * Real.log ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    linarith
  -- `n σ_n²`
  have hsig : n * sig2 - 10 ≤ n * sig2n n := by
    have h := (abs_le.mp (sig2n_rate n hn2)).1
    have h2 := mul_le_mul_of_nonneg_left h hN.le
    have e1 : (n : ℝ) * (-(10 / n)) = -10 := by field_simp
    rw [e1] at h2
    linarith
  -- the ghost error
  have hgh : (n : ℝ) * (2 * errG (Rg K n) n 1 + errG (Rg K n) n 2) ≤ 3 * s := by
    have h1 := herr 1 (by norm_num)
    have h2 := herr 2 (by norm_num)
    have h3 : 2 * errG (Rg K n) n 1 + errG (Rg K n) n 2 ≤ 3 * Real.exp (-((1 - η / 2) * (c : ℕ))) := by linarith
    calc _ ≤ Real.exp (c : ℝ) * (3 * Real.exp (-((1 - η / 2) * (c : ℕ)))) :=
          mul_le_mul hnc h3 (by
            have := errG_nonneg (Rg K n) n 1; have := errG_nonneg (Rg K n) n 2; linarith) (Real.exp_pos _).le
      _ = 3 * s := by rw [mul_left_comm, ← Real.exp_add, hs]; ring_nf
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
  have h1c : (1 : ℝ) ≤ ((c : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have hcc : (c : ℝ) + 1 ≤ ((c : ℝ) + 1) ^ 2 := by nlinarith
  have hlogsum : |C1| * Real.log ((n : ℝ) + 1) ^ 2 + (2 * C2 ^ 2 * Real.log ((n : ℝ) + 1) ^ 2 + 2 * C2 ^ 2)
      ≤ (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 := by
    have hlc : Real.log ((n : ℝ) + 1) ^ 2 ≤ ((c : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hl0 (by linarith) 2
    have hC1 := abs_nonneg C1
    have hC2s := sq_nonneg C2
    nlinarith
  have hkey' := (abs_le.mp (hk G e)).1
  have hVarN : (∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ) ^ 2) / Fintype.card (Fin n ≃ G)
      - ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G)) ^ 2 = VarN G n := rfl
  rw [hVarN]
  have hss : Real.exp (η * (c : ℕ)) = s * s := by rw [hs, ← Real.exp_add]; ring_nf
  rw [hss]
  have hpoly' : (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 + 50 * ((c : ℝ) + 1) ^ 2 ≤ s := by
    have := hpoly; push_cast at this ⊢; nlinarith
  have hs6 : 6 ≤ s := by
    have : 0 ≤ (|C1| + 4 * C2 ^ 2) * ((c : ℝ) + 1) ^ 2 := by positivity
    linarith
  have htot : VarN G n - n * ((∑ σ : Fin n ≃ G, Vc (σ : Fin n → G)) / Fintype.card (Fin n ≃ G))
      + ((∑ σ : Fin n ≃ G, (Ndist (σ : Fin n → G) : ℝ)) / Fintype.card (Fin n ≃ G) - cN n) ^ 2
      - 2 * keyErr G n ≤ 6 * s := by
    linarith
  nlinarith

/-- `‖(1/|Ω|) ∑ e^{i a_ω}‖ ≤ 1`. -/
theorem norm_avg_exp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) :
    ‖(∑ ω, Complex.exp ((a ω : ℂ) * I)) / (Fintype.card Ω : ℂ)‖ ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_one hc]
  refine (norm_sum_le _ _).trans ?_
  simp [Complex.norm_exp_ofReal_mul_I]

/-- The trivial bound for a difference of characteristic functions. -/
theorem norm_avg_exp_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) (t : ℝ) :
    ‖(∑ ω, Complex.exp ((a ω : ℂ) * I)) / (Fintype.card Ω : ℂ)
      - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖ ≤ 2 := by
  have h1 := norm_avg_exp_le a
  have h2 : ‖((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by have := sig2_nonneg; nlinarith [sq_nonneg t])
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 3200000 in
/-- **A rate of convergence in the central limit theorem.** For every `ε > 0` there is a constant
`C` such that for every finite abelian group `G` of order `n` and every real `t`, the characteristic
function of `(N - n(1 - (1 - 1/n)^n))/√n` differs from that of `𝒩(0, e⁻¹ - 2e⁻²)` by at most
`C (1 + |t|)³ n^{-1/2+ε}`. -/
theorem clt_rate (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (t : ℝ),
    ‖charFun ((uniformOn (Set.univ : Set (Fin (Fintype.card G) ≃ G))).map
        (fun σ : Fin (Fintype.card G) ≃ G =>
          ((Ndist (σ : Fin (Fintype.card G) → G) : ℝ) - cN (Fintype.card G)) / Real.sqrt (Fintype.card G))) t
      - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
      ≤ C * (1 + |t|) ^ 3 * (Fintype.card G : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  by_cases hε2 : 1 / 2 ≤ ε
  · -- nothing to prove
    refine ⟨2, fun G _ _ _ t => ?_⟩
    set n := Fintype.card G
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
    let e : Fin n ≃ G := (Fintype.equivFin G).symm
    haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
    rw [MartingaleCLT.charFun_uniformOn_map]
    refine (norm_avg_exp_sub_le _ t).trans ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := Real.one_le_rpow hn1 (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg t])
    nlinarith
  push_neg at hε2
  obtain ⟨NB, hB⟩ := B_rate (2 * ε) (by linarith)
  obtain ⟨NQ, hQ⟩ := ((quad_rate ε hε hε2.le).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  set N := max (max NB NQ) 2 with hNdef
  refine ⟨max 18 (2 * (N : ℝ) ^ ((1 : ℝ) / 2)), fun G _ _ _ t => ?_⟩
  set n := Fintype.card G with hndef
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let e : Fin n ≃ G := (Fintype.equivFin G).symm
  haveI : Nonempty (Fin n ≃ G) := ⟨e⟩
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos
  rw [MartingaleCLT.charFun_uniformOn_map]
  have ha := abs_nonneg t
  have ht3 : (1 : ℝ) ≤ (1 + |t|) ^ 3 := one_le_pow₀ (by linarith)
  have hrp0 : 0 < (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hN _
  have hrp1 : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hC18 : (18 : ℝ) ≤ max 18 (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := le_max_left _ _
  by_cases hsmall : n < N
  · -- small `n`: both terms have modulus at most `1`
    refine (norm_avg_exp_sub_le _ t).trans ?_
    have hNn : (n : ℝ) ≤ N := by exact_mod_cast hsmall.le
    have hpow : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      have h3 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hN hNn (by norm_num)
      have h4 : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hC : 2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ max 18 (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) := le_max_right _ _
    have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    calc (2 : ℝ) ≤ 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by linarith
      _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 2) * 1 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ max 18 (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
          gcongr
  push_neg at hsmall
  by_cases htbig : Real.sqrt n < |t|
  · -- `|t| > √n`: the bound is trivial
    refine (norm_avg_exp_sub_le _ t).trans ?_
    have hsn : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| := by rw [← Real.sqrt_eq_rpow]; exact htbig.le
    have h4 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hN]; norm_num
    have h5 : 0 < (n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hN _
    have h6 : |t| ≤ (1 + |t|) ^ 3 := by nlinarith [pow_nonneg ha 3, pow_nonneg ha 2]
    have h7 : 1 ≤ (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
      calc (1 : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := h4.symm
        _ ≤ (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
            mul_le_mul (hsn.trans h6) hrp1 h5.le (by positivity)
    rw [mul_assoc]; nlinarith
  push_neg at htbig
  have ht2n : t ^ 2 ≤ n := by
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ Real.sqrt n ^ 2 := pow_le_pow_left₀ ha htbig 2
      _ = n := Real.sq_sqrt hN.le
  -- large `n`
  have hnB : NB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have hnQ : NQ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
  have hq' := (hQ n hnQ).1 G e
  have hBn := hB G hnB
  set c := cpar n with hcdef
  have hc0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  set y := Real.exp (-((1 / 2 - ε) * (c : ℕ))) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hyy : y ^ 2 = Real.exp (2 * ε * (c : ℕ)) * Real.exp (-((c : ℕ) : ℝ)) := by
    rw [hy, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have hyn : y ≤ (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
    rw [Real.rpow_def_of_pos hN, hy]
    apply Real.exp_le_exp.mpr
    have := log_n_le_cpar n hn1
    nlinarith
  have hinv := inv_n_le' n hn1
  rw [← hcdef] at hinv
  have hone : 1 ≤ Real.exp (2 * ε * (c : ℕ)) := Real.one_le_exp (by positivity)
  have hEn0 := Real.exp_pos (-((c : ℕ) : ℝ))
  -- `1/√n ≤ 3 y`
  have hsq : 1 / Real.sqrt n ≤ 3 * y := by
    rw [one_div, ← Real.sqrt_inv, ← one_div]
    apply sqrt_le_of_le_sq (by positivity)
    have : Real.exp (-((c : ℕ) : ℝ)) ≤ y ^ 2 := by rw [hyy]; nlinarith
    nlinarith
  -- the bias part
  have hAB : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ)
      - (∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ)‖ ≤ 3 * |t| * y := by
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
        ≤ Real.sqrt n * (3 * y) := by
      rw [← Real.sqrt_sq (show 0 ≤ 3 * y by positivity), ← Real.sqrt_mul hN.le]
      apply Real.sqrt_le_sqrt
      refine hBn.trans ?_
      -- `e^{2εc} ≤ n · 9 y²`, since `1 ≤ 6 n e^{-c}`
      have h6 : 1 ≤ 6 * (n * Real.exp (-((c : ℕ) : ℝ))) := by
        rw [div_le_iff₀ hN] at hinv; linarith
      have e9 : (n : ℝ) * (3 * y) ^ 2
          = Real.exp (2 * ε * (c : ℕ)) * (9 * (n * Real.exp (-((c : ℕ) : ℝ)))) := by
        rw [mul_pow, hyy]; ring
      rw [e9]
      have h9 : 1 ≤ 9 * (n * Real.exp (-((c : ℕ) : ℝ))) := by
        have : 0 ≤ (n : ℝ) * Real.exp (-((c : ℕ) : ℝ)) := by positivity
        linarith
      nlinarith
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
      _ ≤ |t| / Real.sqrt n * (Real.sqrt n * (3 * y)) :=
          mul_le_mul_of_nonneg_left hsqrtB (by positivity)
      _ = 3 * |t| * y := by field_simp
  -- the martingale part
  set δ := 1 / (1 + t ^ 2) with hδ
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have htδ : t ^ 2 * δ ≤ 1 := by rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
  have hst := MartingaleCLT.charFun_bound_stopped (fun k (σ : Fin n ≃ G) => Xm σ k) n
    (fun k hk φ => Xm_mart k hk φ) t (1 / Real.sqrt n) sig2 δ sig2_nonneg hδ0 (by positivity)
    (fun k hk σ => abs_Xm_le σ k hk)
  simp_rw [sum_Xm, sum_Xm_sq] at hst
  set q := (∑ σ : Fin n ≃ G, |Qv (σ : Fin n → G) - sig2|) / (Fintype.card (Fin n ≃ G) : ℝ) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hsig1 : sig2 ≤ 1 := by
    unfold sig2
    have := Real.exp_pos (-2)
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hc2 : (1 / Real.sqrt n) ^ 2 = 1 / n := by
    rw [div_pow, one_pow, Real.sq_sqrt hN.le]
  have hc2' : (1 / Real.sqrt n) ^ 2 ≤ 1 := by
    rw [hc2, div_le_one hN]; exact hN1
  have hexp : Real.exp (t ^ 2 * (δ + (1 / Real.sqrt n) ^ 2) / 2) ≤ 3 := by
    have harg : t ^ 2 * (δ + (1 / Real.sqrt n) ^ 2) / 2 ≤ 1 := by
      rw [hc2]
      have : t ^ 2 * (1 / n) ≤ 1 := by rw [mul_one_div, div_le_one hN]; exact ht2n
      linarith
    exact (Real.exp_le_exp.mpr harg).trans exp_one_le_three
  have hM : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ) - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
      ≤ 2 * (1 + t ^ 2) * y + 18 * |t| ^ 3 * y + 3 / 2 * t ^ 2 * y := by
    refine hst.trans ?_
    have hA : 2 * (q / δ) ≤ 2 * (1 + t ^ 2) * y := by
      rw [hδ, div_div_eq_mul_div, div_one]; nlinarith
    have hB2 : 2 * |t| ^ 3 * (1 / Real.sqrt n) * (sig2 + δ + (1 / Real.sqrt n) ^ 2) ≤ 18 * |t| ^ 3 * y := by
      have h3 : sig2 + δ + (1 / Real.sqrt n) ^ 2 ≤ 3 := by linarith
      calc 2 * |t| ^ 3 * (1 / Real.sqrt n) * (sig2 + δ + (1 / Real.sqrt n) ^ 2)
          ≤ 2 * |t| ^ 3 * (3 * y) * 3 := by
            have hpos : 0 ≤ sig2 + δ + (1 / Real.sqrt n) ^ 2 := by have := sig2_nonneg; positivity
            gcongr
        _ = 18 * |t| ^ 3 * y := by ring
    have hC : Real.exp (t ^ 2 * (δ + (1 / Real.sqrt n) ^ 2) / 2) * (t ^ 2 / 2) * q
        ≤ 3 / 2 * t ^ 2 * y := by
      calc Real.exp (t ^ 2 * (δ + (1 / Real.sqrt n) ^ 2) / 2) * (t ^ 2 / 2) * q
          ≤ 3 * (t ^ 2 / 2) * y := by gcongr
        _ = 3 / 2 * t ^ 2 * y := by ring
    linarith
  -- assemble
  have htot : ‖(∑ σ : Fin n ≃ G, Complex.exp (((t * (((Ndist (σ : Fin n → G) : ℝ) - cN n) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ) - ((Real.exp (-(t ^ 2 * sig2 / 2)) : ℝ) : ℂ)‖
      ≤ 3 * |t| * y + (2 * (1 + t ^ 2) * y + 18 * |t| ^ 3 * y + 3 / 2 * t ^ 2 * y) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      ((∑ σ : Fin n ≃ G, Complex.exp (((t * (Mpart (σ : Fin n → G) / Real.sqrt n) : ℝ) : ℂ) * I))
        / (Fintype.card (Fin n ≃ G) : ℂ)) _).trans ?_
    exact add_le_add hAB hM
  refine htot.trans ?_
  have hpoly : 3 * |t| * y + (2 * (1 + t ^ 2) * y + 18 * |t| ^ 3 * y + 3 / 2 * t ^ 2 * y)
      ≤ 18 * (1 + |t|) ^ 3 * y := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [this]
    have hexpand : (1 + |t|) ^ 3 = 1 + 3 * |t| + 3 * |t| ^ 2 + |t| ^ 3 := by ring
    rw [hexpand]
    have h2 : 0 ≤ |t| ^ 2 * y := by positivity
    have h3 : 0 ≤ |t| ^ 3 * y := by positivity
    have h1 : 0 ≤ |t| * y := by positivity
    nlinarith
  calc _ ≤ 18 * (1 + |t|) ^ 3 * y := hpoly
    _ ≤ max 18 (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) * (1 + |t|) ^ 3 * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
        gcongr

end CLT
end LevConjecture
