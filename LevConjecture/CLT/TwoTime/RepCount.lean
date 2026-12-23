import LevConjecture.CLT.TwoTime.Crude

/-!
# Two-time estimate, part 13: sizes of the target sets via representatives

An atom vector is determined by its prefix profile on the cut points (`y_eq_pre_diff`), so if the
constraints determine the profile from its values on `Rep`, then `|H| ≤ n^|Rep|` (`card_le_of_determined`).
Applied to the time event (`card_H1set_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem pre_elt {a : ℕ} (K : Finset (Fin n)) (k0 : Fin n) (y : Fin a → G) (r : ℕ) (hr : r < K.card) :
    pre K y (elt K k0 r) = ∑ l ∈ univ.filter (fun l : Fin a => l.val < r), y l := by
  unfold pre; rw [cntBelow_elt K k0 r hr]

theorem y_eq_pre_diff {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1) (k0 : Fin n) (y : Fin a → G)
    (l : Fin a) : y l = pre K y (elt K k0 (l.val + 1)) - pre K y (elt K k0 l.val) := by
  rw [pre_elt K k0 y _ (by omega), pre_elt K k0 y _ (by omega)]
  have : univ.filter (fun l' : Fin a => l'.val < l.val + 1)
      = insert l (univ.filter (fun l' : Fin a => l'.val < l.val)) := by
    ext l'; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [this, sum_insert (by simp)]; abel

theorem pre_k0 {a : ℕ} (K : Finset (Fin n)) (y : Fin a → G) (k0 : Fin n) (hk00 : cntBelow K k0 = 0) :
    pre K y k0 = 0 := by
  unfold pre; rw [hk00]; simp

/-- **Counting by representatives.** -/
theorem card_le_of_determined (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (H : Finset (Fin a → G)) (Rep : Finset (Fin n))
    (hdet : ∀ y ∈ H, ∀ y' ∈ H, (∀ x ∈ Rep, pre K y x = pre K y' x) → ∀ x ∈ K, pre K y x = pre K y' x) :
    H.card ≤ n ^ Rep.card := by
  have hinj : Set.InjOn (fun y : Fin a → G => (fun x : ↥Rep => pre K y x.1)) H := by
    intro y hy y' hy' h
    have hR : ∀ x ∈ Rep, pre K y x = pre K y' x := fun x hx => congrFun h ⟨x, hx⟩
    have hall := hdet y hy y' hy' hR
    funext l
    rw [y_eq_pre_diff K hK k0 y l, y_eq_pre_diff K hK k0 y' l,
      hall _ (elt_mem K k0 _ (by omega)), hall _ (elt_mem K k0 _ (by omega))]
  have := Finset.card_le_card_of_injOn (t := (univ : Finset (↥Rep → G))) _ (fun y _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_fun, Fintype.card_coe] at this
  have hG : Fintype.card G = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
  rwa [hG] at this

/-- Size of the time-event set: representatives are the cut points outside `A1`, outside `A2 \ {t2}`
and other than the first one. -/
theorem card_H1set_le (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk00 : cntBelow K k0 = 0) (κ : Fin n) (A1 A2 : Finset (Fin n))
    (hκK : κ ∈ K) (hA1 : κ ∉ A1) (t2 : Fin n) (ht2 : t2 ∈ A2) (ht2K : t2 ∈ K)
    (ht2κ : κ ∈ A2 → t2 = κ) :
    (H1set (G := G) (a := a) K κ A1 A2).card ≤ n ^ (K \ insert k0 (A1 ∪ A2.erase t2)).card := by
  refine card_le_of_determined e K hK k0 _ _ ?_
  intro y hy y' hy' hR
  unfold H1set at hy hy'
  rw [mem_filter] at hy hy'
  obtain ⟨_, h1, h2⟩ := hy
  obtain ⟨_, h1', h2'⟩ := hy'
  have hk0 : pre K y k0 = pre K y' k0 := by rw [pre_k0 K y k0 hk00, pre_k0 K y' k0 hk00]
  have hgen : ∀ x ∈ K, x ∉ A1 → x ∉ A2.erase t2 → pre K y x = pre K y' x := by
    intro x hx h1x h2x
    by_cases hx0 : x = k0
    · rw [hx0]; exact hk0
    · exact hR x (mem_sdiff.mpr ⟨hx, by simp [hx0, h1x, h2x]⟩)
  have hκ : pre K y κ = pre K y' κ := by
    refine hgen κ hκK hA1 (fun h => ?_)
    have := mem_erase.mp h
    exact this.1 (ht2κ this.2).symm
  have hpt2 : pre K y t2 = pre K y' t2 := by
    by_cases ht1 : t2 ∈ A1
    · rw [h1 t2 ht1, h1' t2 ht1, hκ]
    · exact hgen t2 ht2K ht1 (by simp)
  intro x hx
  by_cases hx1 : x ∈ A1
  · rw [h1 x hx1, h1' x hx1, hκ]
  · by_cases hx2 : x ∈ A2.erase t2
    · have hx2' := (mem_erase.mp hx2).2
      rw [h2 x hx2' t2 ht2, h2' x hx2' t2 ht2, hpt2]
    · exact hgen x hx hx1 hx2

/-- **Crude configuration bound** (time event): with `K = A1 ∪ A2 ∪ {κ}`, `|K| = a + 1`,
`P(T(A1) ∧ C(A2)) ≤ 2^(a+1) · n / n^N`, `N = |A1 ∪ (A2 \ {t2})|`. -/
theorem prob_TC_le (e : Fin n ≃ G) (hn0 : 0 < n) {a Lp : ℕ} (κ : Fin n) (A1 A2 : Finset (Fin n))
    (hA1 : κ ∉ A1) (t2 : Fin n) (ht2 : t2 ∈ A2) (ht2κ : κ ∈ A2 → t2 = κ)
    (hK : (A1 ∪ A2 ∪ {κ}).card = a + 1)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ 2 ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2.erase t2).card) := by
  set K := A1 ∪ A2 ∪ {κ} with hKdef
  have hA1K : A1 ⊆ K := fun x hx => by simp [hKdef, hx]
  have hA2K : A2 ⊆ K := fun x hx => by simp [hKdef, hx]
  have hκK : κ ∈ K := by simp [hKdef]
  have hne : K.Nonempty := ⟨κ, hκK⟩
  set k0 := K.min' hne
  have hk00 : cntBelow K k0 = 0 := cntBelow_min' K hne
  have hev : univ.filter (fun σ : Fin n ≃ G => (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ)
        ∧ Ccon (σ : Fin n → G) A2)
      = univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    have hiff := event_iff_pre σ K hK (P1f κ A1 A2) (P1f_shift κ A1 A2)
      (P1f_loc κ A1 A2 K hA1K hA2K hκK)
    unfold H1set
    rw [mem_filter]
    constructor
    · intro h; exact ⟨mem_univ _, hiff.mp h⟩
    · intro h; exact hiff.mpr h.2
  rw [hev]
  have hcr := prob_atoms_crude e (Llab (k := a) K) (Llab_classes_nonempty K hK) hn hL (H1set K κ A1 A2)
  refine hcr.trans ?_
  have hcard := card_H1set_le e K hK k0 hk00 κ A1 A2 hκK hA1 t2 ht2 (hA2K ht2) ht2κ
  have hsub : insert k0 (A1 ∪ A2.erase t2) ⊆ K := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact K.min'_mem hne
    · rcases mem_union.mp h with h | h
      · exact hA1K h
      · exact hA2K (mem_of_mem_erase h)
  have hN : (A1 ∪ A2.erase t2).card ≤ (insert k0 (A1 ∪ A2.erase t2)).card := card_le_card (subset_insert _ _)
  have hrep : (K \ insert k0 (A1 ∪ A2.erase t2)).card + (A1 ∪ A2.erase t2).card ≤ a + 1 := by
    rw [card_sdiff_of_subset hsub, ← hK]
    have := card_le_card hsub
    omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hpow : ((H1set (G := G) (a := a) K κ A1 A2).card : ℝ)
      ≤ (n : ℝ) ^ (a + 1 - (A1 ∪ A2.erase t2).card) := by
    calc ((H1set (G := G) (a := a) K κ A1 A2).card : ℝ)
        ≤ (n : ℝ) ^ (K \ insert k0 (A1 ∪ A2.erase t2)).card := by exact_mod_cast hcard
      _ ≤ (n : ℝ) ^ (a + 1 - (A1 ∪ A2.erase t2).card) := pow_le_pow_right₀ hnR (by omega)
  have hNa : (A1 ∪ A2.erase t2).card ≤ a + 1 := by omega
  have hpos : (0 : ℝ) < (n : ℝ) ^ (A1 ∪ A2.erase t2).card := by positivity
  have hposa : (0 : ℝ) < (n : ℝ) ^ a := by positivity
  calc ((H1set (G := G) (a := a) K κ A1 A2).card : ℝ) * (2 ^ (a + 1) / (n : ℝ) ^ a)
      ≤ (n : ℝ) ^ (a + 1 - (A1 ∪ A2.erase t2).card) * (2 ^ (a + 1) / (n : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2.erase t2).card) := by
        have h1 : (n : ℝ) ^ (a + 1 - (A1 ∪ A2.erase t2).card) * (n : ℝ) ^ (A1 ∪ A2.erase t2).card
            = (n : ℝ) ^ a * n := by
          rw [← pow_add, Nat.sub_add_cancel hNa, pow_succ]
        have hX : (n : ℝ) ^ (a + 1 - (A1 ∪ A2.erase t2).card)
            = (n : ℝ) ^ a * n / (n : ℝ) ^ (A1 ∪ A2.erase t2).card := by
          rw [eq_div_iff hpos.ne', h1]
        rw [hX]
        field_simp

theorem card_H2set_le (e : Fin n ≃ G) {a : ℕ} (K : Finset (Fin n)) (hK : K.card = a + 1)
    (k0 : Fin n) (hk00 : cntBelow K k0 = 0) (β κ j' j : Fin n) (A1 A2 : Finset (Fin n))
    (hβK : β ∈ K) (hκK : κ ∈ K) (hj'K : j' ∈ K) (hjK : j ∈ K)
    (t2 : Fin n) (ht2 : t2 ∈ A2) (ht2K : t2 ∈ K)
    (hfour : ∀ x, (x = β ∨ x = κ ∨ x = j' ∨ x = j) → x ∉ A1 ∧ (x ∈ A2 → x = t2 ∨ t2 ∉ A1)) :
    (H2set (G := G) (a := a) K β κ j' j A1 A2).card ≤ n ^ (K \ insert k0 (A1 ∪ A2.erase t2)).card := by
  refine card_le_of_determined e K hK k0 _ _ ?_
  intro y hy y' hy' hR
  unfold H2set at hy hy'
  rw [mem_filter] at hy hy'
  obtain ⟨_, h1, h2⟩ := hy
  obtain ⟨_, h1', h2'⟩ := hy'
  have hk0 : pre K y k0 = pre K y' k0 := by rw [pre_k0 K y k0 hk00, pre_k0 K y' k0 hk00]
  have hgen : ∀ x ∈ K, x ∉ A1 → x ∉ A2.erase t2 → pre K y x = pre K y' x := by
    intro x hx h1x h2x
    by_cases hx0 : x = k0
    · rw [hx0]; exact hk0
    · exact hR x (mem_sdiff.mpr ⟨hx, by simp [hx0, h1x, h2x]⟩)
  have hnot : t2 ∉ A1 → pre K y t2 = pre K y' t2 := fun h => hgen t2 ht2K h (by simp)
  have hf : ∀ x ∈ K, (x = β ∨ x = κ ∨ x = j' ∨ x = j) → pre K y x = pre K y' x := by
    intro x hx hxf
    obtain ⟨hxA1, hxA2⟩ := hfour x hxf
    by_cases h2x : x ∈ A2.erase t2
    · obtain ⟨hxt, hxA⟩ := mem_erase.mp h2x
      have ht1 : t2 ∉ A1 := by
        rcases hxA2 hxA with h | h
        · exact absurd h hxt
        · exact h
      rw [h2 x hxA t2 ht2, h2' x hxA t2 ht2, hnot ht1]
    · exact hgen x hx hxA1 h2x
  have hA1 : ∀ s ∈ A1, pre K y s = pre K y' s := by
    intro s hs
    rw [h1 s hs, h1' s hs, hf β hβK (Or.inl rfl), hf κ hκK (Or.inr (Or.inl rfl)),
      hf j' hj'K (Or.inr (Or.inr (Or.inl rfl))), hf j hjK (Or.inr (Or.inr (Or.inr rfl)))]
  have hpt2 : pre K y t2 = pre K y' t2 := by
    by_cases ht1 : t2 ∈ A1
    · exact hA1 t2 ht1
    · exact hnot ht1
  intro x hx
  by_cases hx1 : x ∈ A1
  · exact hA1 x hx1
  · by_cases hx2 : x ∈ A2.erase t2
    · have hx2' := (mem_erase.mp hx2).2
      rw [h2 x hx2' t2 ht2, h2' x hx2' t2 ht2, hpt2]
    · exact hgen x hx hx1 hx2

theorem crude_arith (hn0 : 0 < n) (a c N : ℕ) (h : c + N ≤ a + 1) (X : ℝ) (hX : X ≤ (n : ℝ) ^ c) :
    X * (2 ^ (a + 1) / (n : ℝ) ^ a) ≤ 2 ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ N) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hNa : N ≤ a + 1 := by omega
  have hpow : X ≤ (n : ℝ) ^ (a + 1 - N) := hX.trans (pow_le_pow_right₀ hnR (by omega))
  have hpos : (0 : ℝ) < (n : ℝ) ^ N := by positivity
  have hposa : (0 : ℝ) < (n : ℝ) ^ a := by positivity
  calc X * (2 ^ (a + 1) / (n : ℝ) ^ a) ≤ (n : ℝ) ^ (a + 1 - N) * (2 ^ (a + 1) / (n : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ N) := by
        have h1 : (n : ℝ) ^ (a + 1 - N) * (n : ℝ) ^ N = (n : ℝ) ^ a * n := by
          rw [← pow_add, Nat.sub_add_cancel hNa, pow_succ]
        have hX : (n : ℝ) ^ (a + 1 - N) = (n : ℝ) ^ a * n / (n : ℝ) ^ N := by
          rw [eq_div_iff hpos.ne', h1]
        rw [hX]
        field_simp

/-- **Crude configuration bound** (ghost event), `K = A1 ∪ A2 ∪ {β, κ, j', j}`. -/
theorem prob_GC_le (e : Fin n ≃ G) (hn0 : 0 < n) {a Lp : ℕ} (κ j : Fin n) (hκ : 0 < κ.val) (hκj : κ < j)
    (A1 A2 : Finset (Fin n)) (t2 : Fin n) (ht2 : t2 ∈ A2)
    (hfour : ∀ x, (x = (⟨κ.val - 1, by omega⟩ : Fin n) ∨ x = κ ∨ x = (⟨j.val - 1, by omega⟩ : Fin n) ∨ x = j)
      → x ∉ A1 ∧ (x ∈ A2 → x = t2 ∨ t2 ∉ A1))
    (hK : (A1 ∪ A2 ∪ {⟨κ.val - 1, by omega⟩, κ, ⟨j.val - 1, by omega⟩, j}).card = a + 1)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp) :
    ((univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ 2 ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ (A1 ∪ A2.erase t2).card) := by
  set β : Fin n := ⟨κ.val - 1, by omega⟩ with hβ
  set j' : Fin n := ⟨j.val - 1, by omega⟩ with hj'
  set K := A1 ∪ A2 ∪ {β, κ, j', j} with hKdef
  have hA1K : A1 ⊆ K := fun x hx => by simp [hKdef, hx]
  have hA2K : A2 ⊆ K := fun x hx => by simp [hKdef, hx]
  have hβK : β ∈ K := by simp [hKdef]
  have hκK : κ ∈ K := by simp [hKdef]
  have hj'K : j' ∈ K := by simp [hKdef]
  have hjK : j ∈ K := by simp [hKdef]
  have hne : K.Nonempty := ⟨κ, hκK⟩
  set k0 := K.min' hne
  have hk00 : cntBelow K k0 = 0 := cntBelow_min' K hne
  have hev : univ.filter (fun σ : Fin n ≃ G =>
        (∀ s ∈ A1, psum (σ : Fin n → G) s = psum (σ : Fin n → G) κ + ((σ : Fin n → G) j - (σ : Fin n → G) κ))
        ∧ Ccon (σ : Fin n → G) A2)
      = univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    have hiff := event_iff_pre σ K hK (P2f β κ j' j A1 A2) (P2f_shift β κ j' j A1 A2)
      (P2f_loc β κ j' j A1 A2 K hA1K hA2K hβK hκK hj'K hjK)
    have hσj := psum_prev (σ : Fin n → G) j (by have := Fin.lt_def.mp hκj; omega)
    have hσκ := psum_prev (σ : Fin n → G) κ hκ
    have hjd : psum (σ : Fin n → G) j - psum (σ : Fin n → G) j' = (σ : Fin n → G) j := by
      rw [hσj]; abel
    have hkd : psum (σ : Fin n → G) κ - psum (σ : Fin n → G) β = (σ : Fin n → G) κ := by
      rw [hσκ]; abel
    unfold H2set
    rw [mem_filter, ← hiff]
    unfold P2f Ccon
    rw [hjd, hkd]
    simp
  rw [hev]
  have hcr := prob_atoms_crude e (Llab (k := a) K) (Llab_classes_nonempty K hK) hn hL (H2set K β κ j' j A1 A2)
  refine hcr.trans ?_
  have hcard := card_H2set_le e K hK k0 hk00 β κ j' j A1 A2 hβK hκK hj'K hjK t2 ht2 (hA2K ht2) hfour
  have hsub : insert k0 (A1 ∪ A2.erase t2) ⊆ K := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact K.min'_mem hne
    · rcases mem_union.mp h with h | h
      · exact hA1K h
      · exact hA2K (mem_of_mem_erase h)
  have hN : (A1 ∪ A2.erase t2).card ≤ (insert k0 (A1 ∪ A2.erase t2)).card := card_le_card (subset_insert _ _)
  have hrep : (K \ insert k0 (A1 ∪ A2.erase t2)).card + (A1 ∪ A2.erase t2).card ≤ a + 1 := by
    rw [card_sdiff_of_subset hsub, ← hK]
    have := card_le_card hsub
    omega
  exact crude_arith hn0 a _ _ hrep _ (by exact_mod_cast hcard)

end CLT
end LevConjecture
