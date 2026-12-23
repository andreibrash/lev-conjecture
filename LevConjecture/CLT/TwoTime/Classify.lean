import LevConjecture.CLT.TwoTime.Leftover

/-!
# Two-time estimate, part 19: classification of the leftover configurations

A straddling configuration that is neither in the main class `O` nor good (`good_diff` hypotheses) exhibits
point patterns near `κ`, near `j`, or at both ends of the time range (`classify`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

def R2set (κ j : Fin n) (M : ℕ) : Finset (Fin n) :=
  univ.filter (fun c => (κ ≤ c ∧ c.val < κ.val + M) ∨ (j ≤ c ∧ c.val < j.val + M))
def Rtop (M : ℕ) : Finset (Fin n) := univ.filter (fun c : Fin n => n ≤ c.val + M)
def Rbot (M : ℕ) : Finset (Fin n) := univ.filter (fun c : Fin n => c.val < M)
def R1set (κ : Fin n) (M : ℕ) : Finset (Fin n) := univ.filter (fun s : Fin n => s < κ ∧ κ.val ≤ s.val + M + 1)
def Close (M : ℕ) (s c : Fin n) : Prop := s.val < c.val + M ∧ c.val < s.val + M

instance (M : ℕ) (s c : Fin n) : Decidable (Close M s c) := by unfold Close; infer_instance

theorem atom_size (K : Finset (Fin n)) {a : ℕ} (hK : K.card = a + 1) (k0 : Fin n) (l : Fin a) :
    typeOf (Llab (k := a) K) l.succ = (elt K k0 (l.val + 1)).val - (elt K k0 l.val).val :=
  class_succ_card K hK l.succ (by simp) _ _ (elt_mem K k0 _ (by omega)) (elt_mem K k0 _ (by omega))
    (by rw [cntBelow_elt K k0 _ (by omega)]; simp) (by rw [cntBelow_elt K k0 _ (by omega)]; simp)

theorem elt_lt_succ (K : Finset (Fin n)) {a : ℕ} (hK : K.card = a + 1) (k0 : Fin n) (l : Fin a) :
    elt K k0 l.val < elt K k0 (l.val + 1) := by
  have h1 := elt_mem K k0 l.val (by omega)
  have h2 := elt_mem K k0 (l.val + 1) (by omega)
  have c1 := cntBelow_elt K k0 l.val (by omega)
  have c2 := cntBelow_elt K k0 (l.val + 1) (by omega)
  by_contra h
  have := (le_iff_cntBelow K h1 (elt K k0 (l.val + 1))).mp (not_lt.mp h)
  omega

/-- **Classification.** -/
theorem classify (M : ℕ) (hM : 2 ≤ M) (β κ j' j : Fin n) (hβ : β.val + 1 = κ.val) (hj' : j'.val + 1 = j.val)
    (hκM : M + 1 ≤ κ.val) (hκj : κ.val + M + 1 ≤ j.val)
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty)
    (K : Finset (Fin n)) (hKdef : K = A1 ∪ A2 ∪ {β, κ, j', j}) {a : ℕ} (hK : K.card = a + 1)
    (hnotO : ¬ ((A1 ∩ A2).Nonempty ∧ κ ∈ A2))
    (hL : ¬ (M ≤ typeOf (Llab (k := a) K) 0 ∧
      ((Disjoint A1 A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          (elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) (l.val + 1) ∈ A1
            ↔ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ∈ A1))
      ∨ (κ ∉ A2 ∧ j ∉ A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ κ
            ∧ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ j)))) :
    ((A1 ∩ A2).Nonempty ∧ ∃ r ∈ A1 ∪ A2, r ∈ R2set κ j M ∪ Rtop M ∪ Rbot M)
    ∨ (¬ (A1 ∩ A2).Nonempty ∧
        ((∃ s ∈ A1 ∪ A2, ∃ r ∈ A1 ∪ A2, s ∈ R1set κ M ∧ r ∈ R2set κ j M)
        ∨ (∃ x ∈ A1 ∪ A2, ∃ y ∈ A1 ∪ A2, x ∈ Rbot M ∧ y ∈ Rtop M)
        ∨ (∃ s ∈ A1 ∪ A2, ∃ c ∈ A1 ∪ A2, s ≠ c ∧ Close M s c ∧ c ∈ R2set κ j M)
        ∨ (∃ s ∈ A1 ∪ A2, ∃ c ∈ A1 ∪ A2, ∃ r ∈ A1 ∪ A2, s ≠ c ∧ s ≠ r ∧ c ≠ r ∧ Close M s c
            ∧ r ∈ R2set κ j M)
        ∨ (n < j.val + M + 1 ∧ ∃ x ∈ A1 ∪ A2, x ∈ Rbot M))) := by
  classical
  have hne : K.Nonempty := ⟨κ, by rw [hKdef]; simp⟩
  set k0 := K.min' hne with hk0def
  have hk0 : k0 ∈ K := K.min'_mem hne
  have hk00 : cntBelow K k0 = 0 := cntBelow_min' K hne
  set L := Llab (k := a) K with hLdef
  have hA1K : A1 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hA2K : A2 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hlt : ∀ x ∈ A1, x < κ := by
    intro x hx; have := hA1 hx; unfold before at this; simpa using this
  have hmemK : ∀ x ∈ K, x ∈ A1 ∨ x ∈ A2 ∨ x = β ∨ x = κ ∨ x = j' ∨ x = j := by
    intro x hx; rw [hKdef] at hx; simp only [mem_union, mem_insert, mem_singleton] at hx; tauto
  -- (1) failure of the free condition
  have hfreefail : typeOf L 0 < M → (∃ x ∈ A1 ∪ A2, x ∈ Rbot M)
      ∧ ((∃ y ∈ A1 ∪ A2, y ∈ Rtop M) ∨ n < j.val + M + 1) := by
    intro hlt0
    have hkm := elt_mem K k0 a (by omega)
    have hcm := cntBelow_elt K k0 a (by omega)
    have hz := class_zero_card K hK k0 (elt K k0 a) hk0 hkm hk00 hcm
    rw [← hLdef] at hz
    have hlo := k0.isLt
    have hhi := (elt K k0 a).isLt
    have hjK : j ∈ K := by rw [hKdef]; simp
    have hjmax : j ≤ elt K k0 a := (le_iff_cntBelow K hkm j).mpr (by
      rw [hcm]; have := cntBelow_lt K hjK; omega)
    rw [Fin.le_def] at hjmax
    refine ⟨⟨k0, ?_, ?_⟩, ?_⟩
    · rcases hmemK k0 hk0 with h | h | h | h | h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ h
      all_goals (exfalso; subst h; omega)
    · simp only [Rbot, mem_filter, mem_univ, true_and]; omega
    · by_cases hend : n < j.val + M + 1
      · exact Or.inr hend
      · left
        refine ⟨elt K k0 a, ?_, ?_⟩
        · rcases hmemK _ hkm with h | h | h | h | h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ h
          all_goals (exfalso; rw [h] at hz hhi hjmax; omega)
        · simp only [Rtop, mem_filter, mem_univ, true_and]; omega
  -- (2) failure of the leaf condition
  have hleaffail : ¬ (κ ∉ A2 ∧ j ∉ A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf L l.succ < M),
      elt K k0 l.val ≠ κ ∧ elt K k0 l.val ≠ j) → ∃ r ∈ A2, r ∈ R2set κ j M := by
    intro h
    by_cases hκ2 : κ ∈ A2
    · exact ⟨κ, hκ2, by simp only [R2set, mem_filter, mem_univ, true_and]; left; exact ⟨le_rfl, by omega⟩⟩
    by_cases hj2 : j ∈ A2
    · exact ⟨j, hj2, by simp only [R2set, mem_filter, mem_univ, true_and]; right; exact ⟨le_rfl, by omega⟩⟩
    have : ∃ l ∈ univ.filter (fun l : Fin a => typeOf L l.succ < M),
        elt K k0 l.val = κ ∨ elt K k0 l.val = j := by
      by_contra hc
      push_neg at hc
      exact h ⟨hκ2, hj2, hc⟩
    obtain ⟨l, hl, hlκ⟩ := this
    rw [mem_filter] at hl
    have hsz := atom_size K hK k0 l
    rw [← hLdef] at hsz
    have hlt2 := elt_lt_succ K hK k0 l
    rw [Fin.lt_def] at hlt2
    set c := elt K k0 (l.val + 1)
    have hcK : c ∈ K := elt_mem K k0 _ (by omega)
    have hcsz : c.val < (elt K k0 l.val).val + M := by omega
    refine ⟨c, ?_, ?_⟩
    · rcases hmemK c hcK with h' | h' | h' | h' | h' | h'
      · exfalso; have := hlt c h'; rw [Fin.lt_def] at this
        rcases hlκ with e | e <;> rw [e] at hlt2 <;> omega
      · exact h'
      all_goals (exfalso; rw [h'] at hlt2 hcsz; rcases hlκ with e | e <;> rw [e] at hlt2 hcsz <;> omega)
    · simp only [R2set, mem_filter, mem_univ, true_and]
      rcases hlκ with e | e
      · left; rw [e] at hlt2 hcsz; exact ⟨by rw [Fin.le_def]; omega, by omega⟩
      · right; rw [e] at hlt2 hcsz; exact ⟨by rw [Fin.le_def]; omega, by omega⟩
  -- (3) failure of the isolation condition (when disjoint)
  have hisofail : Disjoint A1 A2 → ¬ (∀ l ∈ univ.filter (fun l : Fin a => typeOf L l.succ < M),
      (elt K k0 (l.val + 1) ∈ A1 ↔ elt K k0 l.val ∈ A1)) →
      (∃ s ∈ A1, s ∈ R1set κ M) ∨ (∃ s ∈ A1, ∃ c ∈ A2, Close M s c) := by
    intro hdis h
    push_neg at h
    obtain ⟨l, hl, hx⟩ := h
    rw [mem_filter] at hl
    have hsz := atom_size K hK k0 l
    rw [← hLdef] at hsz
    have hlt2 := elt_lt_succ K hK k0 l
    rw [Fin.lt_def] at hlt2
    set c2 := elt K k0 (l.val + 1)
    set c1 := elt K k0 l.val
    have hc1K : c1 ∈ K := elt_mem K k0 _ (by omega)
    have hc2K : c2 ∈ K := elt_mem K k0 _ (by omega)
    have hd : c2.val < c1.val + M := by omega
    -- one in A1, the other not
    obtain ⟨s, t, hsA, htA, hst⟩ : ∃ s t, s ∈ A1 ∧ t ∉ A1 ∧ t ∈ K ∧ Close M s t := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨c2, c1, h1, h2, hc1K, by unfold Close; omega⟩
      · exact ⟨c1, c2, h2, h1, hc2K, by unfold Close; omega⟩
    have hsκ := Fin.lt_def.mp (hlt s hsA)
    rcases hmemK t hst.1 with h' | h' | h' | h' | h' | h'
    · exact absurd h' htA
    · exact Or.inr ⟨s, hsA, t, h', hst.2⟩
    · left; refine ⟨s, hsA, ?_⟩
      simp only [R1set, mem_filter, mem_univ, true_and]
      have := hst.2; unfold Close at this; rw [h'] at this
      exact ⟨hlt s hsA, by omega⟩
    · left; refine ⟨s, hsA, ?_⟩
      simp only [R1set, mem_filter, mem_univ, true_and]
      have := hst.2; unfold Close at this; rw [h'] at this
      exact ⟨hlt s hsA, by omega⟩
    · exfalso; have := hst.2; unfold Close at this; rw [h'] at this; omega
    · exfalso; have := hst.2; unfold Close at this; rw [h'] at this; omega
  -- assemble
  simp only [not_and_or] at hL
  by_cases hov : (A1 ∩ A2).Nonempty
  · left
    refine ⟨hov, ?_⟩
    rcases hL with h | h
    · obtain ⟨⟨x, hx, hx'⟩, _⟩ := hfreefail (by omega)
      exact ⟨x, hx, mem_union_right _ hx'⟩
    · rw [not_or] at h
      obtain ⟨r, hr, hr'⟩ := hleaffail h.2
      exact ⟨r, mem_union_right _ hr, mem_union_left _ (mem_union_left _ hr')⟩
  · right
    refine ⟨hov, ?_⟩
    have hdis : Disjoint A1 A2 := by
      rw [disjoint_iff_ne]; intro x hx y hy hxy; exact hov ⟨x, mem_inter.mpr ⟨hx, hxy ▸ hy⟩⟩
    rcases hL with h | h
    · obtain ⟨⟨x, hx, hx'⟩, hy⟩ := hfreefail (by omega)
      rcases hy with ⟨y, hy, hy'⟩ | hend
      · exact Or.inr (Or.inl ⟨x, hx, y, hy, hx', hy'⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hend, x, hx, hx'⟩)))
    · rw [not_or] at h
      obtain ⟨r, hr, hr'⟩ := hleaffail h.2
      have hiso : ¬ (∀ l ∈ univ.filter (fun l : Fin a => typeOf L l.succ < M),
          (elt K k0 (l.val + 1) ∈ A1 ↔ elt K k0 l.val ∈ A1)) := fun hh => h.1 ⟨hdis, hh⟩
      have hrκ : κ ≤ r := by
        simp only [R2set, mem_filter, mem_univ, true_and] at hr'
        rcases hr' with h' | h'
        · exact h'.1
        · exact le_trans (by rw [Fin.le_def]; omega) h'.1
      rcases hisofail hdis hiso with ⟨s, hs, hs'⟩ | ⟨s, hs, c, hc, hsc⟩
      · exact Or.inl ⟨s, mem_union_left _ hs, r, mem_union_right _ hr, hs', hr'⟩
      · have hsr : s ≠ r := fun e => absurd (hlt s hs) (by rw [e]; exact not_lt.mpr hrκ)
        have hsc' : s ≠ c := fun e => disjoint_left.mp hdis hs (e ▸ hc)
        by_cases hcr : c = r
        · exact Or.inr (Or.inr (Or.inl ⟨s, mem_union_left _ hs, c, mem_union_right _ hc, hsc', hsc,
            hcr ▸ hr'⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, mem_union_left _ hs, c, mem_union_right _ hc, r,
            mem_union_right _ hr, hsc', hsr, hcr, hsc, hr'⟩)))

/-- Point-pattern families. -/
def pairS (p : Fin n × Fin n) : Finset (Fin n) := {p.1, p.2}

def Ta (κ j : Fin n) (M : ℕ) : Finset (Finset (Fin n)) :=
  (R2set κ j M ∪ Rtop M ∪ Rbot M).image (fun r => ({r} : Finset (Fin n)))

def Te (M : ℕ) : Finset (Finset (Fin n)) := (Rbot M).image (fun r => ({r} : Finset (Fin n)))

def Tb (κ j : Fin n) (M : ℕ) : Finset (Finset (Fin n)) :=
  ((((R1set κ M ×ˢ R2set κ j M).image pairS) ∪ ((Rbot M ×ˢ Rtop M).image pairS))
    ∪ (((univ ×ˢ R2set κ j M).filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ Close M p.1 p.2)).image pairS)).filter
    (fun t => t.card = 2)

def Tc (κ j : Fin n) (M : ℕ) : Finset (Finset (Fin n)) :=
  (((univ ×ˢ (univ ×ˢ R2set κ j M)).filter (fun p : Fin n × (Fin n × Fin n) => Close M p.1 p.2.1)).image
    (fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)))).filter (fun t => t.card = 3)

def Td (β j' j : Fin n) : Finset (Finset (Fin n)) :=
  ({({β, j', j} : Finset (Fin n))} : Finset (Finset (Fin n))).filter (fun t => t.card = 3)

noncomputable def indP (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

/-- The per-union bound for leftover configurations. -/
noncomputable def Gleft (β κ j' j : Fin n) (M : ℕ) (U : Finset (Fin n)) : ℝ :=
  2 ^ U.card * (64 * (1 / (n : ℝ) ^ U.card) * indP (∃ t ∈ Ta κ j M, t ⊆ U)
    + 64 * ((n : ℝ) / (n : ℝ) ^ U.card) * (indP (∃ t ∈ Tb κ j M, t ⊆ U) + indP (∃ t ∈ Tc κ j M, t ⊆ U)
      + (if n < j.val + M + 1 then (1 : ℝ) else 0) * indP (∃ t ∈ Te M, t ⊆ U))
    + 32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ U.card) * indP (∃ t ∈ Td β j' j, t ⊆ U))

theorem indP_nonneg (P : Prop) [Decidable P] : 0 ≤ indP P := by unfold indP; split_ifs <;> norm_num
theorem indP_of (P : Prop) [Decidable P] (h : P) : indP P = 1 := by unfold indP; rw [if_pos h]

theorem Gleft_nonneg (β κ j' j : Fin n) (M : ℕ) (U : Finset (Fin n)) : 0 ≤ Gleft β κ j' j M U := by
  unfold Gleft
  have := indP_nonneg (∃ t ∈ Ta κ j M, t ⊆ U)
  have := indP_nonneg (∃ t ∈ Tb κ j M, t ⊆ U)
  have := indP_nonneg (∃ t ∈ Tc κ j M, t ⊆ U)
  have := indP_nonneg (∃ t ∈ Td β j' j, t ⊆ U)
  have := indP_nonneg (∃ t ∈ Te (n := n) M, t ⊆ U)
  have : (0 : ℝ) ≤ (if n < j.val + M + 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  positivity

theorem div_pow_sub (hn0 : 0 < n) (x : ℝ) (u c : ℕ) (hc : c ≤ u) :
    x / (n : ℝ) ^ (u - c) = x * (n : ℝ) ^ c / (n : ℝ) ^ u := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have : (n : ℝ) ^ u = (n : ℝ) ^ (u - c) * (n : ℝ) ^ c := by rw [← pow_add, Nat.sub_add_cancel hc]
  rw [this]; field_simp

theorem H2set_empty {a : ℕ} (K : Finset (Fin n)) (β κ j' j : Fin n) (A2 : Finset (Fin n)) :
    H2set (G := G) (a := a) K β κ j' j ∅ A2 = H1set K κ ∅ A2 := by
  ext y; unfold H2set H1set P2f P1f; simp

/-- **Leftover configurations are bounded by `Gleft`.** -/
theorem leftover_le (e : Fin n ≃ G) (hn0 : 0 < n) (M : ℕ) (hM : 2 ≤ M) (β κ j' j : Fin n)
    (hβ : β.val + 1 = κ.val) (hj' : j'.val + 1 = j.val)
    (hκM : M + 1 ≤ κ.val) (hκj : κ.val + M + 1 ≤ j.val)
    (A1 A2 : Finset (Fin n)) (hA1 : A1 ⊆ before κ) (hA2 : A2.Nonempty)
    (K : Finset (Fin n)) (hKdef : K = A1 ∪ A2 ∪ {β, κ, j', j}) {a Lp : ℕ} (hK : K.card = a + 1)
    (hn : 4 * ((a + 1) * (Lp + 1)) ≤ n) (hLp : 6 * ((a : ℝ) + 1) * Real.log (n + 1) ≤ Lp)
    (hnotO : ¬ ((A1 ∩ A2).Nonempty ∧ κ ∈ A2))
    (hL : ¬ (M ≤ typeOf (Llab (k := a) K) 0 ∧
      ((Disjoint A1 A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          (elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) (l.val + 1) ∈ A1
            ↔ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ∈ A1))
      ∨ (κ ∉ A2 ∧ j ∉ A2 ∧ ∀ l ∈ univ.filter (fun l : Fin a => typeOf (Llab (k := a) K) l.succ < M),
          elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ κ
            ∧ elt K (K.min' ⟨κ, by rw [hKdef]; simp⟩) l.val ≠ j)))) :
    |((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)
      - ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G)|
      ≤ Gleft β κ j' j M (A1 ∪ A2) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcl := classify M hM β κ j' j hβ hj' hκM hκj A1 A2 hA1 hA2 K hKdef hK hnotO hL
  have hA1K : A1 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hA2K : A2 ⊆ K := fun x hx => by rw [hKdef]; simp [hx]
  have hβK : β ∈ K := by rw [hKdef]; simp
  have hκK : κ ∈ K := by rw [hKdef]; simp
  have hj'K : j' ∈ K := by rw [hKdef]; simp
  have hjK : j ∈ K := by rw [hKdef]; simp
  have hlt : ∀ x ∈ A1, x < κ := by
    intro x hx; have := hA1 hx; unfold before at this; simpa using this
  have hκA1 : κ ∉ A1 := fun h => lt_irrefl _ (hlt κ h)
  set U := A1 ∪ A2 with hU
  set u := U.card with hu
  have hUu : (A1 ∪ A2).card = u := rfl
  have hu1 : 1 ≤ u := card_pos.mpr (hA2.mono subset_union_right)
  have hKu : a + 1 ≤ u + 4 := by
    rw [← hK, hKdef]
    calc _ ≤ (A1 ∪ A2).card + ({β, κ, j', j} : Finset (Fin n)).card := card_union_le _ _
      _ ≤ u + 4 := by
          have : ({β, κ, j', j} : Finset (Fin n)).card ≤ 4 := by
            refine (card_insert_le _ _).trans ?_
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
            simp
          rw [hUu]; omega
  have h2a : (2 : ℝ) ^ (a + 1) ≤ 16 * 2 ^ u := by
    calc (2 : ℝ) ^ (a + 1) ≤ 2 ^ (u + 4) := pow_le_pow_right₀ (by norm_num) hKu
      _ = 16 * 2 ^ u := by rw [pow_add]; norm_num; ring
  set P1v := ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H1set K κ A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G) with hP1v
  set P2v := ((univ.filter (fun σ : Fin n ≃ G => atomSums (Llab (k := a) K) σ ∈ H2set K β κ j' j A1 A2)).card : ℝ)
        / Fintype.card (Fin n ≃ G) with hP2v
  have hP1n : 0 ≤ P1v := by positivity
  have hP2n : 0 ≤ P2v := by positivity
  have habs : |P1v - P2v| ≤ P1v + P2v := by rw [abs_le]; constructor <;> linarith
  refine habs.trans ?_
  have hP1 := P1_sharp e hn0 K hK κ A1 A2 hκK hκA1 hA1K hA2K hA2 hn hLp
  rw [← hP1v] at hP1
  -- the base rank term
  have hrk : rank1 κ A1 A2 = rank2 A1 A2 := by
    unfold rank1 rank2
    by_cases hov : (A1 ∩ A2).Nonempty
    · have hκ2 : κ ∉ A2 := fun h => hnotO ⟨hov, h⟩
      rw [if_pos ⟨hov, hκ2⟩, if_pos hov]
    · rw [if_neg (fun h => hov h.1), if_neg hov]
  -- base term bound: 2^(a+1)/n^rank ≤ (Ta-term or Tb/Tc-term) / 2
  set ia := indP (∃ t ∈ Ta κ j M, t ⊆ U)
  set ib := indP (∃ t ∈ Tb κ j M, t ⊆ U)
  set ic := indP (∃ t ∈ Tc κ j M, t ⊆ U)
  set id := indP (∃ t ∈ Td β j' j, t ⊆ U)
  have hia := indP_nonneg (∃ t ∈ Ta κ j M, t ⊆ U)
  have hib := indP_nonneg (∃ t ∈ Tb κ j M, t ⊆ U)
  have hic := indP_nonneg (∃ t ∈ Tc κ j M, t ⊆ U)
  have hid := indP_nonneg (∃ t ∈ Td β j' j, t ⊆ U)
  set ie := (if n < j.val + M + 1 then (1 : ℝ) else 0) * indP (∃ t ∈ Te (n := n) M, t ⊆ U) with hie
  have hie0 : 0 ≤ ie := by
    have := indP_nonneg (∃ t ∈ Te (n := n) M, t ⊆ U)
    have : (0 : ℝ) ≤ (if n < j.val + M + 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    positivity
  have hnu : (0 : ℝ) < (n : ℝ) ^ u := by positivity
  have hbase : (2 : ℝ) ^ (a + 1) / (n : ℝ) ^ rank1 κ A1 A2
      ≤ 2 ^ u * (16 * (1 / (n : ℝ) ^ u) * ia + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie)) := by
    have hMn : M ≤ n - M := by omega
    rcases hcl with ⟨hov, r, hr, hr'⟩ | ⟨hov, hpat⟩
    · have hκ2 : κ ∉ A2 := fun h => hnotO ⟨hov, h⟩
      have hr1 : rank1 κ A1 A2 = u := by unfold rank1; rw [if_pos ⟨hov, hκ2⟩, hUu]; omega
      have hia1 : ia = 1 := indP_of _ ⟨{r}, mem_image.mpr ⟨r, hr', rfl⟩, singleton_subset_iff.mpr hr⟩
      rw [hr1, hia1]
      have : (2 : ℝ) ^ (a + 1) / (n : ℝ) ^ u ≤ 16 * 2 ^ u * (1 / (n : ℝ) ^ u) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right h2a (by positivity)
      have h0 : 0 ≤ 2 ^ u * (16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie)) := by positivity
      have e : (2 : ℝ) ^ u * (16 * (1 / (n : ℝ) ^ u) * 1 + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie))
          = 16 * 2 ^ u * (1 / (n : ℝ) ^ u) + 2 ^ u * (16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie)) := by ring
      rw [e]; linarith
    · have hr1 : rank1 κ A1 A2 = u - 1 := by unfold rank1; rw [if_neg (fun h => hov h.1), hUu]; omega
      have hbc : 1 ≤ ib + ic + ie := by
        rcases hpat with ⟨s, hs, r, hr, hs', hr'⟩ | ⟨x, hx, y, hy, hx', hy'⟩ |
            ⟨s, hs, c, hc, hsc, hcl', hc'⟩ | ⟨s, hs, c, hc, r, hr, hsc, hsr, hcr, hcl', hr'⟩ |
            ⟨hend, x, hx, hx'⟩
        · have hsr : s ≠ r := by
            intro h
            simp only [R1set, mem_filter, mem_univ, true_and] at hs'
            simp only [R2set, mem_filter, mem_univ, true_and] at hr'
            rw [h] at hs'
            rcases hr' with h' | h'
            · exact absurd h'.1 (not_le.mpr hs'.1)
            · have := hs'.1; rw [Fin.lt_def] at this; rw [Fin.le_def] at h'; omega
          have : ib = 1 := indP_of _ ⟨{s, r}, mem_filter.mpr ⟨mem_union_left _ (mem_union_left _
            (mem_image.mpr ⟨(s, r), mem_product.mpr ⟨hs', hr'⟩, rfl⟩)), card_pair hsr⟩,
            by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
          linarith
        · have hxy : x ≠ y := by
            intro h
            simp only [Rbot, mem_filter, mem_univ, true_and] at hx'
            simp only [Rtop, mem_filter, mem_univ, true_and] at hy'
            rw [h] at hx'; omega
          have : ib = 1 := indP_of _ ⟨{x, y}, mem_filter.mpr ⟨mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx', hy'⟩, rfl⟩)), card_pair hxy⟩,
            by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
          linarith
        · have : ib = 1 := indP_of _ ⟨{s, c}, mem_filter.mpr ⟨mem_union_right _
            (mem_image.mpr ⟨(s, c), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hc'⟩, hsc, hcl'⟩, rfl⟩),
            card_pair hsc⟩,
            by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
          linarith
        · have hcard : ({s, c, r} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hsc, hsr]), card_pair hcr]
          have : ic = 1 := indP_of _ ⟨{s, c, r}, mem_filter.mpr ⟨mem_image.mpr ⟨(s, (c, r)),
            mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, hr'⟩⟩, hcl'⟩, rfl⟩,
            hcard⟩,
            by intro z hz; simp only [mem_insert, mem_singleton] at hz
               rcases hz with rfl | rfl | rfl <;> assumption⟩
          linarith
        · have : ie = 1 := by
            rw [hie, if_pos hend, one_mul]
            exact indP_of _ ⟨{x}, mem_image.mpr ⟨x, hx', rfl⟩, singleton_subset_iff.mpr hx⟩
          linarith
      rw [hr1, div_pow_sub hn0 _ u 1 hu1, pow_one]
      have : (2 : ℝ) ^ (a + 1) * n / (n : ℝ) ^ u ≤ 16 * 2 ^ u * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie) := by
        rw [mul_div_assoc]
        calc (2 : ℝ) ^ (a + 1) * ((n : ℝ) / (n : ℝ) ^ u) ≤ 16 * 2 ^ u * ((n : ℝ) / (n : ℝ) ^ u) :=
              mul_le_mul_of_nonneg_right h2a (by positivity)
          _ ≤ 16 * 2 ^ u * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie) := le_mul_of_one_le_right (by positivity) hbc
      have h0 : 0 ≤ 2 ^ u * (16 * (1 / (n : ℝ) ^ u) * ia) := by positivity
      have e : (2 : ℝ) ^ u * (16 * (1 / (n : ℝ) ^ u) * ia + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie))
          = 2 ^ u * (16 * (1 / (n : ℝ) ^ u) * ia) + 16 * 2 ^ u * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie) := by ring
      rw [e]; linarith
  -- the ghost term
  have hP2 : P2v ≤ 2 ^ u * (16 * (1 / (n : ℝ) ^ u) * ia + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie))
      + 2 ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) * id) := by
    have hd0 : 0 ≤ 2 ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) * id) := by positivity
    by_cases hA1e : A1 = ∅
    · have : P2v = P1v := by rw [hP2v, hP1v, hA1e, H2set_empty]
      rw [this]; linarith [hP1.trans hbase]
    have hA1n : A1.Nonempty := nonempty_iff_ne_empty.mpr hA1e
    have hne : K.Nonempty := ⟨β, hβK⟩
    have hk0β : K.min' hne ≤ β := K.min'_le β hβK
    have hβj' : β ≠ j' := by intro h; rw [Fin.ext_iff] at h; omega
    have hβj : β ≠ j := by intro h; rw [Fin.ext_iff] at h; omega
    have hj'j : j' ≠ j := by intro h; rw [Fin.ext_iff] at h; omega
    by_cases hpiv : ∃ z, (z = β ∨ z = j' ∨ z = j) ∧ z ∉ A1 ∧ z ∉ A2 ∧ z ≠ K.min' hne
    · obtain ⟨z, hz, hz1, hz2, hzk⟩ := hpiv
      have := P2_sharp e hn0 K hK β κ j' j A1 A2 hβK hj'K hjK hA1K hA2K hA1n hA2 hβj' hβj hj'j z hz hz1 hz2
        hzk hn hLp
      rw [← hP2v, ← hrk] at this
      linarith [this.trans hbase]
    · push_neg at hpiv
      have hjU : j ∈ U := by
        by_contra h
        rw [hU, mem_union, not_or] at h
        exact absurd (hpiv j (Or.inr (Or.inr rfl)) h.1 h.2) (fun e => by
          have := e ▸ hk0β; rw [Fin.le_def] at this; omega)
      have hj'U : j' ∈ U := by
        by_contra h
        rw [hU, mem_union, not_or] at h
        exact absurd (hpiv j' (Or.inr (Or.inl rfl)) h.1 h.2) (fun e => by
          have := e ▸ hk0β; rw [Fin.le_def] at this; omega)
      have hβU : β ∈ U := by
        by_contra h
        rw [hU, mem_union, not_or] at h
        have hk : β = K.min' hne := hpiv β (Or.inl rfl) h.1 h.2
        obtain ⟨s, hs⟩ := hA1n
        have h1 : K.min' hne ≤ s := K.min'_le s (hA1K hs)
        have h2 := Fin.lt_def.mp (hlt s hs)
        rw [← hk, Fin.le_def] at h1
        have : s = β := Fin.ext (by omega)
        exact h.1 (this ▸ hs)
      have hidv : id = 1 := by
        refine indP_of _ ⟨{β, j', j}, mem_filter.mpr ⟨mem_singleton_self _, ?_⟩, ?_⟩
        · rw [card_insert_of_notMem (by simp [hβj', hβj]), card_pair hj'j]
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hu2 : 2 ≤ u := by
        have : ({j', j} : Finset (Fin n)) ⊆ U := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
        have := card_le_card this; rw [card_pair hj'j] at this; omega
      have hUK : u ≤ a + 1 := by
        have := card_le_card (union_subset hA1K hA2K); rw [hK] at this; exact this
      have := P2_nopivot e hn0 K hK β κ j' j A1 A2 hA1K hA2K hA1n hA2 (by rw [hUu]; omega) hu2 hn hLp
      rw [← hP2v] at this
      rw [div_pow_sub hn0 _ u 2 hu2] at this
      have hb0 : 0 ≤ 2 ^ u * (16 * (1 / (n : ℝ) ^ u) * ia + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie)) := by
        positivity
      have : P2v ≤ 2 ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) * id) := by
        rw [hidv, mul_one]
        refine this.trans ?_
        rw [mul_div_assoc]
        calc (2 : ℝ) ^ (a + 1) * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) ≤ 16 * 2 ^ u * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) :=
              mul_le_mul_of_nonneg_right h2a (by positivity)
          _ ≤ 2 ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u)) := by
              have : (0 : ℝ) ≤ 2 ^ u * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) := by positivity
              have e : (2 : ℝ) ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u))
                  = 16 * 2 ^ u * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) + 16 * (2 ^ u * ((n : ℝ) ^ 2 / (n : ℝ) ^ u)) := by ring
              rw [e]; linarith
      linarith
  have hP1' := hP1.trans hbase
  set X := (2 : ℝ) ^ u * (16 * (1 / (n : ℝ) ^ u) * ia + 16 * ((n : ℝ) / (n : ℝ) ^ u) * (ib + ic + ie)) with hX
  set Y := (2 : ℝ) ^ u * (32 * ((n : ℝ) ^ 2 / (n : ℝ) ^ u) * id) with hY
  have hX0 : 0 ≤ X := by positivity
  have hG : Gleft β κ j' j M U = 4 * X + Y := by unfold Gleft; rw [← hu, hX, hY]; ring
  rw [hG]; linarith

end CLT
end LevConjecture
