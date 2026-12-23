import LevConjecture.CLT.TwoTime.Straddle

/-!
# Two-time estimate, part 4: the probability engine for atom-sum events

For a position labeling `L` (class `0` free) and a set `H` of atom-sum vectors:
* `prob_atoms_eq`: `P(atomSums L σ ∈ H)` in labeling form;
* `prob_atoms_le`: `≤ |H| 2^k (n^{-k} + ε)` (all classes positive, free class large, small classes few);
* `prob_atoms_free`: if the coordinates of the small atoms are free in `H` with constant fibre size `m`, then
  `P = m / n^{k - |S|} ± m ε`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem prob_atoms_eq (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (H : Finset (Fin k → G)) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
      = ((univ.filter (fun c : Fin n → Fin (k + 1) =>
          typeOf c = typeOf L ∧ (fun i : Fin k => blockSum e c i.succ) ∈ H)).card : ℝ)
        / cnt n (k + 1) (typeOf L) := by
  have hcnt : (0 : ℝ) < cnt n (k + 1) (typeOf L) := by
    have : 0 < cnt n (k + 1) (typeOf L) := Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hperm : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hE := ordering_to_labeling e L (fun c => (fun i : Fin k => blockSum e c i.succ) ∈ H)
  have hσ : (univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H))
      = univ.filter (fun σ : Fin n ≃ G => (fun i : Fin k => blockSum e (posLabel e L σ) i.succ) ∈ H) := by
    congr 1; ext σ
    have : (fun i : Fin k => blockSum e (posLabel e L σ) i.succ) = atomSums L σ := by
      funext i; rw [blockSum_posLabel]; rfl
    rw [this]
  rw [hσ, div_eq_div_iff hperm.ne' hcnt.ne', ← filter_filter]
  exact_mod_cast hE

/-- Split a labeling count over the values of the atom-sum vector. -/
theorem card_atoms_split (e : Fin n ≃ G) {k : ℕ} (w : Fin (k + 1) → ℕ) (H : Finset (Fin k → G)) :
    (univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = w ∧ (fun i : Fin k => blockSum e c i.succ) ∈ H)).card
      = ∑ y ∈ H, (univ.filter (fun c : Fin n → Fin (k + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = (Fin.cons 0 y : Fin (k + 1) → G) i)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c : Fin n → Fin (k + 1) => fun i : Fin k => blockSum e c i.succ)
    (t := H) (fun c hc => (mem_filter.mp hc).2.2)]
  refine sum_congr rfl (fun y _ => ?_)
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨hw, _⟩, hy⟩
    refine ⟨hw, fun i hi => ?_⟩
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
    rw [Fin.cons_succ, ← hy]
  · rintro ⟨hw, h⟩
    have hy : (fun i : Fin k => blockSum e c i.succ) = y := by
      funext i; rw [h i.succ (Fin.succ_ne_zero i), Fin.cons_succ]
    exact ⟨⟨hw, hy ▸ by assumption⟩, hy⟩

/-- **Upper bound for atom-sum events.** -/
theorem prob_atoms_le (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (M : ℕ) (hM2 : 2 ≤ M)
    (hfree : M ≤ typeOf L 0) (hpos : ∀ i, 0 < typeOf L i) (hsmall : 4 * (k * M) ≤ n)
    (H : Finset (Fin k → G)) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ H.card * (2 ^ k * (1 / (n : ℝ) ^ k + ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4)))) := by
  rw [prob_atoms_eq e L H, card_atoms_split e (typeOf L) H]
  set w := typeOf L with hwdef
  have hw : ∑ i, w i = n := typeOf_sum _
  set S := univ.filter (fun i : Fin (k + 1) => i ≠ 0 ∧ w i < M) with hSdef
  have hp : (0 : Fin (k + 1)) ∉ S := by simp [hSdef]
  have hS : ∀ i ∈ S, 0 < w i := fun i _ => hpos i
  have hScard2 : S.card ≤ k := by
    have : S ⊆ univ.erase 0 := fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.1, mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  have h0c : (0 : Fin (k + 1)) ∈ Sᶜ := mem_compl.mpr hp
  set j := Sᶜ.card - 1 with hjdef
  have hj : Sᶜ.card = j + 1 := by have := card_pos.mpr ⟨_, h0c⟩; omega
  have hSj : S.card + j = k := by
    have := card_add_card_compl S
    rw [Fintype.card_fin] at this; omega
  have hM : ∀ i, i ∉ S → M ≤ w i := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0]; exact hfree
    · by_contra hlt; push Not at hlt
      exact hi (mem_filter.mpr ⟨mem_univ _, hi0, hlt⟩)
  set m' := ∑ i ∈ Sᶜ, w i with hm'def
  have hSsum : ∑ i ∈ S, w i ≤ k * M := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, M := sum_le_sum (fun i hi => (mem_filter.mp hi).2.2.le)
      _ = S.card * M := by rw [sum_const, smul_eq_mul]
      _ ≤ k * M := Nat.mul_le_mul_right _ hScard2
  have h2 : ∑ i ∈ S, w i + m' = n := by rw [hm'def, sum_add_sum_compl, hw]
  have hm0 : 0 < m' := by
    have : w 0 ≤ m' := single_le_sum (fun _ _ => Nat.zero_le _) h0c
    omega
  have hs : n - m' ≤ m' := by omega
  set Bj := ((m' : ℝ) + 1) ^ (j + 1) *
    Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hBj
  have hcnt : (0 : ℝ) < cnt n (k + 1) w := by
    have : 0 < cnt n (k + 1) w := Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBj0 : 0 ≤ Bj := by rw [hBj]; positivity
  have hBjle : Bj ≤ ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4)) :=
    exp_err_le n m' j k M (by omega) (by omega) hm0 (by omega)
  have hper : ∀ y : Fin k → G,
      ((univ.filter (fun c : Fin n → Fin (k + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = (Fin.cons 0 y : Fin (k + 1) → G) i)).card : ℝ)
        / cnt n (k + 1) w ≤ 2 ^ k * (1 / (n : ℝ) ^ k + ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4))) := by
    intro y
    have hCB := cond_bound e w hw S 0 hp hS hj M hM m' rfl hm0 hs (Fin.cons 0 y)
    rw [div_le_iff₀ hcnt]
    refine hCB.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hcnt.le
    obtain ⟨t, ht⟩ : ∃ t, S.card = t := ⟨_, rfl⟩
    rw [ht]
    have hx : (1 / (m' : ℝ)) ≤ 2 / n := by
      rw [div_le_div_iff₀ (by exact_mod_cast hm0) hnpos]
      have : n ≤ 2 * m' := by omega
      have : (n : ℝ) ≤ 2 * m' := by exact_mod_cast this
      linarith
    have hxs : (1 / (m' : ℝ)) ^ t ≤ (2 / n) ^ t := pow_le_pow_left₀ (by positivity) hx _
    have hkt : k = t + j := by omega
    have hnt : (1 : ℝ) ≤ (n : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have h2pow : (2 : ℝ) ^ t ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (1 / (m' : ℝ)) ^ t * (1 / (n : ℝ) ^ j + Bj)
        ≤ (2 / (n : ℝ)) ^ t * (1 / (n : ℝ) ^ j + Bj) :=
          mul_le_mul_of_nonneg_right hxs (by positivity)
      _ = 2 ^ t * (1 / (n : ℝ) ^ k) + 2 ^ t * (Bj / (n : ℝ) ^ t) := by
          rw [hkt, div_pow, pow_add]; field_simp
      _ ≤ 2 ^ k * (1 / (n : ℝ) ^ k) + 2 ^ k * (((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right h2pow (by positivity)
          · apply mul_le_mul h2pow _ (by positivity) (by positivity)
            calc Bj / (n : ℝ) ^ t ≤ Bj := div_le_self hBj0 hnt
              _ ≤ _ := hBjle
      _ = _ := by ring
  push_cast
  rw [sum_div]
  calc _ ≤ ∑ _y ∈ H, 2 ^ k * (1 / (n : ℝ) ^ k + ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4))) :=
        sum_le_sum (fun y _ => hper y)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Atom-sum events with free small coordinates.** -/
theorem prob_atoms_free (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (M : ℕ)
    (S : Finset (Fin k)) (hfree : M ≤ typeOf L 0) (hlarge : ∀ i, i ∉ S → M ≤ typeOf L i.succ)
    (hsmall : 4 * ∑ i ∈ S, typeOf L i.succ ≤ n) (hnM : 0 < n)
    (H : Finset (Fin k → G)) (m : ℕ)
    (hfib : ∀ v : Fin k → G, (H.filter (fun y => ∀ i ∈ S, y i = v i)).card = m) :
    |((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - m / (n : ℝ) ^ (k - S.card)|
      ≤ m * (((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4))) := by
  rw [prob_atoms_eq e L H, card_atoms_split e (typeOf L) H]
  set w := typeOf L with hwdef
  have hw : ∑ i, w i = n := typeOf_sum _
  set Scl : Finset (Fin (k + 1)) := S.map ⟨Fin.succ, Fin.succ_injective _⟩ with hScl
  have hp : (0 : Fin (k + 1)) ∉ Scl := by
    simp [hScl, Fin.succ_ne_zero]
  have hSclcard : Scl.card = S.card := by rw [hScl, card_map]
  have hcompl : Sclᶜ.card = (k - S.card) + 1 := by
    have := card_add_card_compl Scl
    rw [Fintype.card_fin, hSclcard] at this
    have : S.card ≤ k := by
      have := card_le_univ S; rwa [Fintype.card_fin] at this
    omega
  obtain ⟨eL, heL0⟩ := exists_eL Scl 0 hp hcompl
  have hM : ∀ i, i ∉ Scl → M ≤ w i := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0]; exact hfree
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      apply hlarge
      intro hi'
      exact hi (mem_map.mpr ⟨i', hi', rfl⟩)
  set m' := ∑ i ∈ Sclᶜ, w i with hm'def
  have hSs : ∑ i ∈ Scl, w i = ∑ i ∈ S, w i.succ := by
    rw [hScl, sum_map]; rfl
  have h2 : ∑ i ∈ Scl, w i + m' = n := by rw [hm'def, sum_add_sum_compl, hw]
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  set X := cnt m' ((k - S.card) + 1) (fun b => w (eL b).1) with hX
  set B := ((m' : ℝ) + 1) ^ ((k - S.card) + 1) *
    Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  set T : (Fin k → G) → Finset (Fin n → Fin (k + 1)) := fun y =>
    (univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType Scl 0 w m')).filter
      (fun d => ∀ i ∈ Scl, blockSum e d i = (Fin.cons 0 y : Fin (k + 1) → G) i) with hTdef
  have hCE : ∀ y : Fin k → G,
      |((univ.filter (fun c : Fin n → Fin (k + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = (Fin.cons 0 y : Fin (k + 1) → G) i)).card : ℝ)
        - ((T y).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ (k - S.card))| ≤ ((T y).card : ℝ) * ((X : ℝ) * B) :=
    fun y => cond_exact e w Scl 0 hp eL heL0 M hM m' rfl hm0 hs (Fin.cons 0 y)
  -- double counting of the small coordinates
  have hTsum : ∑ y ∈ H, (T y).card = m * cnt n (k + 1) (mergedType Scl 0 w m') := by
    simp only [hTdef, card_filter]
    rw [sum_comm]
    unfold cnt
    rw [card_eq_sum_ones, mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl (fun d _ => ?_)
    split_ifs with hd
    · rw [mul_one, ← card_filter]
      have := hfib (fun i => blockSum e d i.succ)
      rw [← this]
      congr 1
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨hy, fun i hi => ?_⟩
        have := h i.succ (mem_map.mpr ⟨i, hi, rfl⟩)
        rw [Fin.cons_succ] at this
        exact this.symm
      · rintro ⟨hy, h⟩
        refine ⟨hy, fun i hi => ?_⟩
        obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
        simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
        exact (h i' hi').symm
    · simp
  have hsplit := cnt_split w hw Scl 0 hp eL m' hm'def
  have hcnt : (0 : ℝ) < cnt n (k + 1) w := by
    have : 0 < cnt n (k + 1) w := Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBle : B ≤ ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4)) :=
    exp_err_le n m' (k - S.card) k M (by omega) (by omega) hm0 (by omega)
  have hmain : ∑ y ∈ H, ((T y).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ (k - S.card))
      = (cnt n (k + 1) w : ℝ) * (m / (n : ℝ) ^ (k - S.card)) := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, hsplit]; push_cast; ring
  have herr : ∑ y ∈ H, ((T y).card : ℝ) * ((X : ℝ) * B) = (cnt n (k + 1) w : ℝ) * (m * B) := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, hsplit]; push_cast; ring
  push_cast
  rw [show (m : ℝ) / (n : ℝ) ^ (k - S.card)
      = (cnt n (k + 1) w : ℝ) * (m / (n : ℝ) ^ (k - S.card)) / (cnt n (k + 1) w : ℝ) by field_simp,
    ← sub_div, abs_div, abs_of_pos hcnt, div_le_iff₀ hcnt, ← hmain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => hCE y)).trans ?_)
  rw [herr, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hcnt.le
  exact mul_le_mul_of_nonneg_left hBle (by positivity)

/-- The merged type (small atoms `S` kept, everything else merged into the free class). -/
noncomputable def mtype {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k)) : Fin (k + 1) → ℕ :=
  mergedType (S.map ⟨Fin.succ, Fin.succ_injective _⟩) 0 (typeOf L)
    (∑ i ∈ (S.map ⟨Fin.succ, Fin.succ_injective _⟩)ᶜ, typeOf L i)

/-- The expected fibre size `E_d[#{y ∈ H : y|_S = d|_S}]` over uniform labelings of the merged type. -/
noncomputable def Esm (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (S : Finset (Fin k))
    (H : Finset (Fin k → G)) : ℝ :=
  (∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mtype L S),
      ((H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card : ℝ)) / cnt n (k + 1) (mtype L S)

/-- **Atom-sum events with small atoms (general form).** -/
theorem prob_atoms_gen (e : Fin n ≃ G) {k : ℕ} (L : Fin n → Fin (k + 1)) (M : ℕ)
    (S : Finset (Fin k)) (hfree : M ≤ typeOf L 0) (hlarge : ∀ i, i ∉ S → M ≤ typeOf L i.succ)
    (hsmall : 4 * ∑ i ∈ S, typeOf L i.succ ≤ n) (hnM : 0 < n)
    (H : Finset (Fin k → G)) :
    |((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - Esm e L S H / (n : ℝ) ^ (k - S.card)|
      ≤ Esm e L S H * (((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4))) := by
  rw [prob_atoms_eq e L H, card_atoms_split e (typeOf L) H]
  set w := typeOf L with hwdef
  have hw : ∑ i, w i = n := typeOf_sum _
  set Scl : Finset (Fin (k + 1)) := S.map ⟨Fin.succ, Fin.succ_injective _⟩ with hScl
  have hp : (0 : Fin (k + 1)) ∉ Scl := by
    simp [hScl, Fin.succ_ne_zero]
  have hSclcard : Scl.card = S.card := by rw [hScl, card_map]
  have hcompl : Sclᶜ.card = (k - S.card) + 1 := by
    have := card_add_card_compl Scl
    rw [Fintype.card_fin, hSclcard] at this
    have : S.card ≤ k := by
      have := card_le_univ S; rwa [Fintype.card_fin] at this
    omega
  obtain ⟨eL, heL0⟩ := exists_eL Scl 0 hp hcompl
  have hM : ∀ i, i ∉ Scl → M ≤ w i := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0]; exact hfree
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      apply hlarge
      intro hi'
      exact hi (mem_map.mpr ⟨i', hi', rfl⟩)
  set m' := ∑ i ∈ Sclᶜ, w i with hm'def
  have hSs : ∑ i ∈ Scl, w i = ∑ i ∈ S, w i.succ := by
    rw [hScl, sum_map]; rfl
  have h2 : ∑ i ∈ Scl, w i + m' = n := by rw [hm'def, sum_add_sum_compl, hw]
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  set X := cnt m' ((k - S.card) + 1) (fun b => w (eL b).1) with hX
  set B := ((m' : ℝ) + 1) ^ ((k - S.card) + 1) *
    Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  set T : (Fin k → G) → Finset (Fin n → Fin (k + 1)) := fun y =>
    (univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType Scl 0 w m')).filter
      (fun d => ∀ i ∈ Scl, blockSum e d i = (Fin.cons 0 y : Fin (k + 1) → G) i) with hTdef
  have hCE : ∀ y : Fin k → G,
      |((univ.filter (fun c : Fin n → Fin (k + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = (Fin.cons 0 y : Fin (k + 1) → G) i)).card : ℝ)
        - ((T y).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ (k - S.card))| ≤ ((T y).card : ℝ) * ((X : ℝ) * B) :=
    fun y => cond_exact e w Scl 0 hp eL heL0 M hM m' rfl hm0 hs (Fin.cons 0 y)
  -- double counting of the small coordinates
  have hTsum : ∑ y ∈ H, (T y).card
      = ∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType Scl 0 w m'),
          (H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card := by
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := H) (t := univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType Scl 0 w m'))
      (r := fun y d => ∀ i ∈ Scl, blockSum e d i = (Fin.cons 0 y : Fin (k + 1) → G) i)
    have hrel : ∀ (y : Fin k → G) (d : Fin n → Fin (k + 1)),
        (∀ i ∈ Scl, blockSum e d i = (Fin.cons 0 y : Fin (k + 1) → G) i)
          ↔ (∀ i ∈ S, y i = blockSum e d i.succ) := by
      intro y d
      constructor
      · intro h i hi
        have := h i.succ (mem_map.mpr ⟨i, hi, rfl⟩)
        rw [Fin.cons_succ] at this
        exact this.symm
      · intro h i hi
        obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
        simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
        exact (h i' hi').symm
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
    rw [show (∑ y ∈ H, (T y).card) = ∑ y ∈ H, ((univ.filter (fun d : Fin n → Fin (k + 1) =>
        typeOf d = mergedType Scl 0 w m')).filter (fun d =>
          ∀ i ∈ Scl, blockSum e d i = (Fin.cons 0 y : Fin (k + 1) → G) i)).card from rfl, hdc]
    refine sum_congr rfl (fun d _ => ?_)
    congr 1
    exact filter_congr (fun y _ => hrel y d)
  have hsplit := cnt_split w hw Scl 0 hp eL m' hm'def
  have hcnt : (0 : ℝ) < cnt n (k + 1) w := by
    have : 0 < cnt n (k + 1) w := Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBle : B ≤ ((n : ℝ) + 1) ^ (k + 1) * Real.exp (-((M : ℝ) / 4)) :=
    exp_err_le n m' (k - S.card) k M (by omega) (by omega) hm0 (by omega)
  have hEsm : Esm e L S H * cnt n (k + 1) (mergedType Scl 0 w m')
      = ((∑ d ∈ univ.filter (fun d : Fin n → Fin (k + 1) => typeOf d = mergedType Scl 0 w m'),
          (H.filter (fun y => ∀ i ∈ S, y i = blockSum e d i.succ)).card : ℕ) : ℝ) := by
    have hc : (0 : ℝ) < cnt n (k + 1) (mergedType Scl 0 w m') := by
      have := hsplit; have h0 : 0 < cnt n (k + 1) w :=
        Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rw [this] at h0
      exact_mod_cast Nat.pos_of_mul_pos_right h0
    unfold Esm mtype
    rw [← hwdef, ← hScl, ← hm'def]
    push_cast
    field_simp
  have hmain : ∑ y ∈ H, ((T y).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ (k - S.card))
      = (cnt n (k + 1) w : ℝ) * (Esm e L S H / (n : ℝ) ^ (k - S.card)) := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, ← hEsm, hsplit]; push_cast; ring
  have herr : ∑ y ∈ H, ((T y).card : ℝ) * ((X : ℝ) * B) = (cnt n (k + 1) w : ℝ) * (Esm e L S H * B) := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, ← hEsm, hsplit]; push_cast; ring
  push_cast
  rw [show Esm e L S H / (n : ℝ) ^ (k - S.card)
      = (cnt n (k + 1) w : ℝ) * (Esm e L S H / (n : ℝ) ^ (k - S.card)) / (cnt n (k + 1) w : ℝ) by field_simp,
    ← sub_div, abs_div, abs_of_pos hcnt, div_le_iff₀ hcnt, ← hmain, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => hCE y)).trans ?_)
  rw [herr, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hcnt.le
  have hE0 : 0 ≤ Esm e L S H := by unfold Esm; positivity
  exact mul_le_mul_of_nonneg_left hBle hE0

end CLT
end LevConjecture
