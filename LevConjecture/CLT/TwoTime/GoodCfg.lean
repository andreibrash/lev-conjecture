import LevConjecture.CLT.TwoTime.Sharp

/-!
# Two-time estimate, part 16: exact cancellation for good configurations

On the common cut set `K = A1 ∪ A2 ∪ {β, κ, j', j}` with small-atom set `S = {atoms of size < M}`, if
(M1) `A1` is disjoint from `A2` and no small atom crosses the boundary of `A1`, or
(M2) `κ, j ∉ A2` and the atoms right after `κ` and after `j` are large,
then the time and ghost probabilities agree up to the engine error (`good_diff`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem cntBelow_consec (K : Finset (Fin n)) (x y : Fin n) (hx : x ∈ K) (hxy : y.val = x.val + 1) :
    cntBelow K y = cntBelow K x + 1 := by
  unfold cntBelow
  have : K.filter (· < y) = insert x (K.filter (· < x)) := by
    ext z
    simp only [mem_filter, mem_insert, Fin.lt_def, Fin.ext_iff]
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases h : z.val = x.val
      · exact Or.inl h
      · exact Or.inr ⟨hz, by omega⟩
    · rintro (h | ⟨hz, hzx⟩)
      · exact ⟨by rwa [show z = x from Fin.ext h], by omega⟩
      · exact ⟨hz, by omega⟩
  rw [this, card_insert_of_notMem (by simp)]

theorem Esm_le_pow (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H : Finset (Fin k → G)) : Esm e L S H ≤ (n : ℝ) ^ k := by
  unfold Esm
  have hG : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  have hle : ∀ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mtype L S),
      ((H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card : ℝ) ≤ (n : ℝ) ^ k := by
    intro d _
    have : (H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card ≤ n ^ k := by
      calc _ ≤ (univ : Finset (Fin k → G)).card := card_le_univ _
        _ = n ^ k := by rw [card_univ, Fintype.card_fun, Fintype.card_fin, hG]
    exact_mod_cast this
  have hcnt : (univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mtype L S)).card
      = cnt n (k + 1) (mtype L S) := rfl
  rcases Nat.eq_zero_or_pos (cnt n (k + 1) (mtype L S)) with h0 | hpos
  · rw [h0]; simp
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    calc _ ≤ ∑ _d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mtype L S), (n : ℝ) ^ k :=
          sum_le_sum hle
      _ = (n : ℝ) ^ k * cnt n (k + 1) (mtype L S) := by
          rw [sum_const, nsmul_eq_mul, hcnt]; ring

/-- **Exact cancellation for good configurations.** -/
theorem good_diff (e : Fin n ≃ G) (hn0 : 0 < n) (M : ℕ) (hM2 : 2 ≤ M) (β κ j' j : Fin n)
    (hβ : β.val + 1 = κ.val) (hj' : j'.val + 1 = j.val) (hκj' : κ < j')
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty)
    (K : Finset (Fin n)) (hKdef : K = A1 ∪ A2 ∪ {β, κ, j', j}) {a : ℕ} (hK : K.card = a + 1)
    (hfree : M ≤ typeOf (Llab (k := a) K) 0) (hsmall : 4 * (a * M) ≤ n)
    (hgood : (Disjoint A1 A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          (elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) (l.val + 1) ∈ A1
            ↔ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ∈ A1))
      ∨ (κ ∉ A2 ∧ j ∉ A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ κ
            ∧ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ j)) :
    |((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
      - ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)|
      ≤ 2 * ((n : ℝ) ^ a * (((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)))) := by
  classical
  have hne : K.Nonempty := ⟨κ, by rw [hKdef]; simp⟩
  set k0 := K.min' hne with hk0def
  have hk0 : k0 ∈ K := K.min'_mem hne
  have hk00 : cntBelow K k0 = 0 := cntBelow_min' K hne
  set L := Llab (k := a) K with hL
  set S := univ.filter (fun l : Fin a => typeOf L l.succ < M) with hS
  have hA1K : A1 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hA2K : A2 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hβK : β ∈ K := by rw [hKdef]; simp
  have hκK : κ ∈ K := by rw [hKdef]; simp
  have hj'K : j' ∈ K := by rw [hKdef]; simp
  have hjK : j ∈ K := by rw [hKdef]; simp
  have hlt : ∀ x ∈ A1, x < κ := by
    intro x hx; have := hA1 hx; unfold before at this; simpa using this
  -- atom indices
  have hcκ : cntBelow K κ = cntBelow K β + 1 := cntBelow_consec K β κ hβK (by omega)
  have hcj : cntBelow K j = cntBelow K j' + 1 := cntBelow_consec K j' j hj'K (by omega)
  have hcjlt : cntBelow K j < a + 1 := hK ▸ cntBelow_lt K hjK
  have hcκlt : cntBelow K κ < a + 1 := hK ▸ cntBelow_lt K hκK
  set iκ : Fin a := ⟨cntBelow K β, by omega⟩ with hiκ
  set ij : Fin a := ⟨cntBelow K j', by omega⟩ with hij
  have hκpre : ∀ y : Fin a → G, pre K y κ = pre K y β + y iκ := fun y => pre_step K y β κ iκ rfl hcκ
  have hjpre : ∀ y : Fin a → G, pre K y j = pre K y j' + y ij := fun y => pre_step K y j' j ij rfl hcj
  have htypeκ : typeOf L iκ.succ = 1 := by
    rw [hL, class_succ_card K hK iκ.succ (by simp) β κ hβK hκK (by simp [hiκ]) (by simp [hiκ, hcκ])]; omega
  have htypej : typeOf L ij.succ = 1 := by
    rw [hL, class_succ_card K hK ij.succ (by simp) j' j hj'K hjK (by simp [hij]) (by simp [hij, hcj])]; omega
  have hiκS : iκ ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, by omega⟩
  have hijS : ij ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, by omega⟩
  have hβκ' : β < κ := by rw [Fin.lt_def]; omega
  have hβj' : β < j' := hβκ'.trans hκj'
  have hneij : iκ ≠ ij := by
    intro h
    have : cntBelow K β = cntBelow K j' := by
      have := congrArg Fin.val h; simpa [hiκ, hij] using this
    exact absurd this (ne_of_lt (cntBelow_strictMono K hβK hj'K hβj'))
  have heltκ : elt K k0 (iκ.val + 1) = κ := by
    show elt K k0 (cntBelow K β + 1) = κ; rw [← hcκ]; exact elt_cntBelow K k0 hκK
  have heltβ : elt K k0 iκ.val = β := elt_cntBelow K k0 hβK
  have heltj : elt K k0 (ij.val + 1) = j := by
    show elt K k0 (cntBelow K j' + 1) = j; rw [← hcj]; exact elt_cntBelow K k0 hjK
  have heltj' : elt K k0 ij.val = j' := elt_cntBelow K k0 hj'K
  have hκA1 : κ ∉ A1 := fun h => lt_irrefl _ (hlt κ h)
  have hj'A1 : j' ∉ A1 := fun h => absurd ((hlt j' h).trans hκj') (lt_irrefl _)
  have hjA1 : j ∉ A1 := fun h => by
    have := hlt j h; rw [Fin.lt_def] at this hκj'; omega
  -- equality of the expected fibres
  have hEsm : Esm e L S (H1set K κ A1 A2) = Esm e L S (H2set K β κ j' j A1 A2) := by
    rcases hgood with ⟨hdis, hUS⟩ | ⟨hκ2, hj2, hSe⟩
    · have hβA1 : β ∉ A1 := by
        have := hUS iκ hiκS
        rw [heltκ, heltβ] at this
        exact fun h => hκA1 (this.mpr h)
      refine Esm_eq_of_fib e L S _ _ (fun v => ?_)
      exact card_fib_M1 K hK k0 hk0 hk00 β κ j' j A1 A2 hA1K hA2K hβK hκK hj'K hjK S iκ ij hiκS hijS
        hκpre hjpre A1 subset_rfl hβA1 hκA1 hj'A1 hjA1
        (fun s hs t ht => ⟨fun h => absurd hs (disjoint_left.mp hdis h),
          fun h => absurd ht (disjoint_left.mp hdis h)⟩) hUS v
    · refine Esm_eq_of_fib_swap e L S _ _ hiκS hijS (by rw [htypeκ, htypej]) (fun v => ?_)
      refine card_fib_M2 K hK k0 hk0 hk00 β κ j' j A1 A2 hA1K hA2K hβK hκK hj'K hjK S iκ ij hiκS hijS
        hneij hκpre hjpre (ne_of_lt hβκ') (ne_of_lt (hβj'.trans (by rw [Fin.lt_def]; omega)))
        (ne_of_gt hκj') (by intro h; rw [Fin.ext_iff] at h; omega)
        (by intro h; rw [h, Fin.lt_def] at hκj'; omega)
        hκA1 hjA1 hκ2 hj2 heltκ heltβ heltj heltj' ?_ v
      intro l hl hl1 hl2
      have hlt' : l.val + 1 < K.card := by rw [hK]; omega
      refine ⟨fun h => ?_, fun h => ?_, (hSe l hl).1, (hSe l hl).2⟩
      · have := cntBelow_elt K k0 (l.val + 1) hlt'
        rw [h, hcκ] at this
        exact hl1 (Fin.ext (by simp [hiκ]; omega))
      · have := cntBelow_elt K k0 (l.val + 1) hlt'
        rw [h, hcj] at this
        exact hl2 (Fin.ext (by simp [hij]; omega))
  -- the engine
  have hlarge : ∀ i, i ∉ S → M ≤ typeOf L i.succ := by
    intro i hi; rw [hS, mem_filter] at hi; exact not_lt.mp (fun h => hi ⟨mem_univ _, h⟩)
  have hsm : 4 * ∑ i ∈ S, typeOf L i.succ ≤ n := by
    have h1 : ∑ i ∈ S, typeOf L i.succ ≤ ∑ _i ∈ S, M := sum_le_sum (fun i hi => by
      rw [hS, mem_filter] at hi; omega)
    have h2 : ∑ _i ∈ S, M ≤ a * M := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
    omega
  have E1 := prob_atoms_gen e L M S hfree hlarge hsm hn0 (H1set K κ A1 A2)
  have E2 := prob_atoms_gen e L M S hfree hlarge hsm hn0 (H2set K β κ j' j A1 A2)
  rw [hEsm] at E1
  have B := Esm_le_pow e L S (H2set K β κ j' j A1 A2)
  set ε : ℝ := ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hE0 : 0 ≤ Esm e L S (H2set K β κ j' j A1 A2) := by
    unfold Esm; positivity
  have hB : Esm e L S (H2set K β κ j' j A1 A2) * ε ≤ (n : ℝ) ^ a * ε := mul_le_mul_of_nonneg_right B hε0
  set X1 := ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H1set K κ A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
  set X2 := ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
  set Y := Esm e L S (H2set K β κ j' j A1 A2) / (n : ℝ) ^ (a - S.card)
  have h3 : |X1 - X2| ≤ |X1 - Y| + |Y - X2| := abs_sub_le X1 Y X2
  rw [abs_sub_comm Y X2] at h3
  linarith

end CLT
end LevConjecture
