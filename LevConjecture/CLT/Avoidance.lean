import LevConjecture.CLT.Conditioning

/-!
# CLT, part 5: avoidance (Lemma 15 of the notes)

Indexing as in the first paper: `psum σ q = σ 0 + ⋯ + σ q`. Fix a base time `β` and `D` marked
positions `J d > β`. The marked points are `Y_d = psum σ β + σ (J d)`. A *configuration* is a set
`K` of times with maximum `β` together with an assignment `f` of a marked point to each time of
`K \ {β}`; its event is `psum σ q = Y_{f q}` for `q ∈ K \ {β}`.

* Section A: `shifted_const_iff`, a shifted version of `const_iff_blocks`.
* Section B: the labeling `markLab`: the blocks of `K` (classes `1..a`), one singleton class per
  marked position, and the rest (class `0`).
* Section C: the configuration event as per-class targets `hT u`, `u` the values at the marked
  positions.
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

section A

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- The value of `c` at the element of `K` of rank `j` (zero if there is none). -/
def rankVal (K : Finset (Fin n)) (c : Fin n → G) (j : ℕ) : G :=
  ∑ q ∈ K.filter (fun q => cntBelow K q = j), c q

theorem rankVal_eq (K : Finset (Fin n)) (c : Fin n → G) {q : Fin n} (hq : q ∈ K) :
    rankVal K c (cntBelow K q) = c q := by
  unfold rankVal
  have : K.filter (fun q' => cntBelow K q' = cntBelow K q) = {q} := by
    ext q'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq', h⟩
      rcases lt_trichotomy q' q with hlt | heq | hgt
      · exact absurd h (ne_of_lt (cntBelow_strictMono K hq' hq hlt))
      · exact heq
      · exact absurd h (ne_of_gt (cntBelow_strictMono K hq hq' hgt))
    · rintro rfl; exact ⟨hq, rfl⟩
  rw [this, sum_singleton]

/-- `psum - c` is constant on `K` iff each block of `K` sums to the jump of `c`. -/
theorem shifted_const_iff (σ : Fin n → G) (K : Finset (Fin n)) (c : Fin n → G) :
    (∀ k ∈ K, ∀ k' ∈ K, psum σ k - c k = psum σ k' - c k') ↔
      (∀ j, 1 ≤ j → j < K.card → ∑ q ∈ univ.filter (fun q => cntBelow K q = j), σ q
          = rankVal K c j - rankVal K c (j - 1)) := by
  set F : ℕ → G := fun i => ∑ q ∈ univ.filter (fun q => cntBelow K q ≤ i), σ q with hF
  have hpsum : ∀ k ∈ K, psum σ k - c k = F (cntBelow K k) - rankVal K c (cntBelow K k) := by
    intro k hk
    rw [rankVal_eq K c hk]
    congr 1
    simp only [psum, hF]
    exact Finset.sum_congr (Finset.filter_congr (fun q _ => le_iff_cntBelow K hk q)) (fun _ _ => rfl)
  have hstep : ∀ j, F (j + 1) = F j + ∑ q ∈ univ.filter (fun q => cntBelow K q = j + 1), σ q := by
    intro j
    simp only [hF]
    rw [← Finset.sum_union]
    · congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; omega
  constructor
  · intro H j hj1 hjr
    obtain ⟨k, hk, hkj⟩ := cntBelow_surj K j hjr
    obtain ⟨k', hk', hk'j⟩ := cntBelow_surj K (j - 1) (by omega)
    have h := H k hk k' hk'
    rw [hpsum k hk, hpsum k' hk', hkj, hk'j] at h
    have hs := hstep (j - 1)
    rw [show j - 1 + 1 = j by omega] at hs
    rw [hs] at h
    set X := ∑ q ∈ univ.filter (fun q => cntBelow K q = j), σ q
    calc X = (F (j - 1) + X - rankVal K c j) - F (j - 1) + rankVal K c j := by abel
      _ = (F (j - 1) - rankVal K c (j - 1)) - F (j - 1) + rankVal K c j := by rw [h]
      _ = rankVal K c j - rankVal K c (j - 1) := by abel
  · intro H
    have hconst : ∀ i, i < K.card → F i - rankVal K c i = F 0 - rankVal K c 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [hstep i, H (i + 1) (by omega) hi, show i + 1 - 1 = i by omega, ← ih (by omega)]
        abel
    intro k hk k' hk'
    rw [hpsum k hk, hpsum k' hk', hconst _ (cntBelow_lt K hk), hconst _ (cntBelow_lt K hk')]

end A

section B

variable {n : ℕ}

/-- The class of the marked position `J d`. -/
def mk (a D : ℕ) (d : Fin D) : Fin (a + D + 1) := ⟨a + 1 + d.val, by omega⟩

/-- Blocks of `K` (classes `1..a`), the marked positions (classes `a+1+d`), the rest (class `0`). -/
noncomputable def markLab (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n) : Fin n → Fin (a + D + 1) :=
  fun q => if h : ∃ d, J d = q then mk a D h.choose
    else ⟨(Llab (k := a) K q).val, by have := (Llab (k := a) K q).isLt; omega⟩

theorem markLab_notJ_val (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n) (q : Fin n)
    (hq : ∀ d, J d ≠ q) : (markLab K a D J q).val = cntBelow K q % (a + 1) := by
  unfold markLab
  rw [dif_neg (by rintro ⟨d, hd⟩; exact hq d hd)]
  rfl

theorem markLab_val_ge (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n) (q : Fin n)
    (hq : ∃ d, J d = q) : a + 1 ≤ (markLab K a D J q).val := by
  unfold markLab
  rw [dif_pos hq]
  simp [mk]

theorem markLab_J (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n) (hJ : Function.Injective J)
    (d : Fin D) : markLab K a D J (J d) = mk a D d := by
  have h : ∃ d', J d' = J d := ⟨d, rfl⟩
  unfold markLab
  rw [dif_pos h]
  congr 1
  exact hJ h.choose_spec

theorem cntBelow_of_gt (K : Finset (Fin n)) (q : Fin n) (hq : ∀ x ∈ K, x < q) :
    cntBelow K q = K.card := by
  unfold cntBelow
  rw [Finset.filter_true_of_mem hq]

theorem markLab_eq_marked_iff (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n)
    (hJ : Function.Injective J) (q : Fin n) (d : Fin D) :
    markLab K a D J q = mk a D d ↔ q = J d := by
  constructor
  · intro h
    by_cases hq : ∃ d', J d' = q
    · obtain ⟨d', rfl⟩ := hq
      rw [markLab_J K a D J hJ d'] at h
      have := congrArg Fin.val h
      simp only [mk] at this
      rw [show d' = d from Fin.ext (by omega)]
    · push Not at hq
      have h1 := markLab_notJ_val K a D J q hq
      have h3 := Nat.mod_lt (cntBelow K q) (show 0 < a + 1 by omega)
      have h4 : (mk a D d).val = a + 1 + d.val := rfl
      rw [h] at h1
      omega
  · rintro rfl; exact markLab_J K a D J hJ d

theorem markLab_eq_atom_iff (K : Finset (Fin n)) (a D : ℕ) (hK : K.card = a + 1) (β : Fin n)
    (hβ : ∀ x ∈ K, x ≤ β) (J : Fin D → Fin n) (hJβ : ∀ d, β < J d) (q : Fin n)
    (i : Fin (a + D + 1)) (hi1 : 1 ≤ i.val) (hia : i.val < a + 1) :
    markLab K a D J q = i ↔ cntBelow K q = i.val := by
  by_cases hq : ∃ d, J d = q
  · have h1 := markLab_val_ge K a D J q hq
    obtain ⟨d, rfl⟩ := hq
    have hc : cntBelow K (J d) = a + 1 := by
      rw [cntBelow_of_gt K (J d) (fun x hx => lt_of_le_of_lt (hβ x hx) (hJβ d)), hK]
    rw [hc]
    constructor
    · intro h; rw [h] at h1; omega
    · intro h; omega
  · push Not at hq
    rw [Fin.ext_iff, markLab_notJ_val K a D J q hq]
    have hle := cntBelow_le K q
    rw [hK] at hle
    rcases Nat.lt_or_ge (cntBelow K q) (a + 1) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · rw [show cntBelow K q = a + 1 by omega, Nat.mod_self]
      constructor <;> intro h <;> omega

theorem markLab_free (K : Finset (Fin n)) (a D : ℕ) (hK : K.card = a + 1) (β : Fin n)
    (hβ : ∀ x ∈ K, x ≤ β) (J : Fin D → Fin n) (q : Fin n) (hq : ∀ d, J d ≠ q) (hβq : β < q) :
    markLab K a D J q = 0 := by
  rw [Fin.ext_iff, markLab_notJ_val K a D J q hq,
    cntBelow_of_gt K q (fun x hx => lt_of_le_of_lt (hβ x hx) hβq), hK, Nat.mod_self]
  rfl

end B

section C

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}

/-- The shift at the times of `K`: `u (f q)` on `K \ {β}`, `0` at `β`. -/
def cK (K : Finset (Fin n)) (β : Fin n) {D : ℕ} (f : {x // x ∈ K.erase β} → Fin D) (u : Fin D → G) :
    Fin n → G :=
  fun q => if h : q ∈ K.erase β then u (f ⟨q, h⟩) else 0

/-- Per-class targets for marked values `u`. -/
def hT (K : Finset (Fin n)) (β : Fin n) (a : ℕ) {D : ℕ} (f : {x // x ∈ K.erase β} → Fin D)
    (u : Fin D → G) : Fin (a + D + 1) → G :=
  fun i => if hi : i.val < a + 1 then rankVal K (cK K β f u) i.val - rankVal K (cK K β f u) (i.val - 1)
    else u ⟨i.val - (a + 1), by have := i.isLt; omega⟩

theorem hT_mk (K : Finset (Fin n)) (β : Fin n) (a : ℕ) {D : ℕ} (f : {x // x ∈ K.erase β} → Fin D)
    (u : Fin D → G) (d : Fin D) : hT K β a f u (mk a D d) = u d := by
  unfold hT
  rw [dif_neg (by simp only [mk]; omega)]
  congr 1
  apply Fin.ext
  simp [mk]

/-- The configuration event. -/
def cfgEvent (K : Finset (Fin n)) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (f : {x // x ∈ K.erase β} → Fin D) (σ : Fin n → G) : Prop :=
  ∀ q (hq : q ∈ K.erase β), psum σ q = psum σ β + σ (J (f ⟨q, hq⟩))

instance (K : Finset (Fin n)) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (f : {x // x ∈ K.erase β} → Fin D) : DecidablePred (cfgEvent (G := G) K β J f) := by
  intro σ; unfold cfgEvent; infer_instance

theorem cfgEvent_iff_const (K : Finset (Fin n)) (β : Fin n) (hβK : β ∈ K) {D : ℕ}
    (J : Fin D → Fin n) (f : {x // x ∈ K.erase β} → Fin D) (σ : Fin n → G) :
    cfgEvent K β J f σ ↔
      ∀ k ∈ K, ∀ k' ∈ K, psum σ k - cK K β f (fun d => σ (J d)) k
        = psum σ k' - cK K β f (fun d => σ (J d)) k' := by
  have hβe : β ∉ K.erase β := by simp
  constructor
  · intro H
    have h1 : ∀ k ∈ K, psum σ k - cK K β f (fun d => σ (J d)) k = psum σ β := by
      intro k hk
      by_cases hkb : k = β
      · subst hkb; simp only [cK, dif_neg hβe, sub_zero]
      · have hm : k ∈ K.erase β := mem_erase.mpr ⟨hkb, hk⟩
        simp only [cK, dif_pos hm]
        rw [H k hm]; abel
    intro k hk k' hk'
    rw [h1 k hk, h1 k' hk']
  · intro H q hq
    have h := H q (mem_of_mem_erase hq) β hβK
    simp only [cK, dif_pos hq, dif_neg hβe, sub_zero] at h
    rw [← h]; abel

theorem filter_markLab_mk (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n)
    (hJ : Function.Injective J) (d : Fin D) :
    univ.filter (fun q => markLab K a D J q = mk a D d) = {J d} := by
  ext q
  rw [mem_filter, mem_singleton, markLab_eq_marked_iff K a D J hJ]
  simp

theorem blockSum_marked (e : Fin n ≃ G) (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n)
    (hJ : Function.Injective J) (σ : Fin n ≃ G) (d : Fin D) :
    blockSum e (posLabel e (markLab K a D J) σ) (mk a D d) = σ (J d) := by
  rw [blockSum_posLabel, filter_markLab_mk K a D J hJ, sum_singleton]

theorem eq_mk_of_ge {a D : ℕ} (i : Fin (a + D + 1)) (hia : ¬ i.val < a + 1) :
    i = mk a D ⟨i.val - (a + 1), by have := i.isLt; omega⟩ := by
  ext; simp only [mk]; omega

theorem cfgEvent_iff (e : Fin n ≃ G) (K : Finset (Fin n)) (a : ℕ) (hK : K.card = a + 1)
    (β : Fin n) (hβK : β ∈ K) (hβ : ∀ x ∈ K, x ≤ β) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d)
    (f : {x // x ∈ K.erase β} → Fin D) (σ : Fin n ≃ G) :
    cfgEvent K β J f σ ↔
      ∀ i, i ≠ 0 → blockSum e (posLabel e (markLab K a D J) σ) i
        = hT K β a f (fun d => σ (J d)) i := by
  rw [cfgEvent_iff_const K β hβK J f, shifted_const_iff, hK]
  constructor
  · intro H i hi0
    by_cases hia : i.val < a + 1
    · have hi1 : 1 ≤ i.val := by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · exact absurd (Fin.ext h) hi0
        · exact h
      rw [blockSum_posLabel,
        Finset.filter_congr (fun q _ => markLab_eq_atom_iff K a D hK β hβ J hJβ q i hi1 hia)]
      rw [H i.val hi1 hia]
      simp only [hT, dif_pos hia]
    · rw [eq_mk_of_ge i hia, blockSum_marked e K a D J hJ, hT_mk]
  · intro H j hj1 hjr
    have hi0 : (⟨j, by omega⟩ : Fin (a + D + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h := H ⟨j, by omega⟩ hi0
    rw [blockSum_posLabel, Finset.filter_congr (fun q _ => markLab_eq_atom_iff K a D hK β hβ J hJβ q
      ⟨j, by omega⟩ (by simpa using hj1) (by simpa using hjr))] at h
    rw [h]
    simp only [hT, show j < a + 1 from hjr, dif_pos]

end C

section D

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Splitting the configuration event by the values at the marked positions. -/
theorem card_cfg_split (e : Fin n ≃ G) (K : Finset (Fin n)) (a : ℕ) (hK : K.card = a + 1)
    (β : Fin n) (hβK : β ∈ K) (hβ : ∀ x ∈ K, x ≤ β) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d)
    (f : {x // x ∈ K.erase β} → Fin D) :
    (univ.filter (fun σ : Fin n ≃ G => cfgEvent K β J f σ)).card
      = ∑ u : Fin D → G, (univ.filter (fun σ : Fin n ≃ G =>
          ∀ i, i ≠ 0 → blockSum e (posLabel e (markLab K a D J) σ) i = hT K β a f u i)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Fin n ≃ G => fun d => σ (J d)) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun u _ => ?_)
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hE, rfl⟩
    exact (cfgEvent_iff e K a hK β hβK hβ J hJ hJβ f σ).mp hE
  · intro H
    have hu : (fun d => σ (J d)) = u := by
      funext d
      have := H (mk a D d) (by intro h; have := congrArg Fin.val h; simp [mk] at this)
      rwa [blockSum_marked e K a D J hJ, hT_mk] at this
    subst hu
    exact ⟨(cfgEvent_iff e K a hK β hβK hβ J hJ hJβ f σ).mpr H, rfl⟩

/-- The configuration probability in labeling form. -/
theorem prob_cfg (e : Fin n ≃ G) (K : Finset (Fin n)) (a : ℕ) (hK : K.card = a + 1)
    (β : Fin n) (hβK : β ∈ K) (hβ : ∀ x ∈ K, x ≤ β) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d)
    (f : {x // x ∈ K.erase β} → Fin D) :
    ((univ.filter (fun σ : Fin n ≃ G => cfgEvent K β J f σ)).card : ℝ) / Fintype.card (Fin n ≃ G)
      = ∑ u : Fin D → G, ((univ.filter (fun c : Fin n → Fin (a + D + 1) =>
          typeOf c = typeOf (markLab K a D J) ∧ ∀ i, i ≠ 0 → blockSum e c i = hT K β a f u i)).card : ℝ)
          / cnt n (a + D + 1) (typeOf (markLab K a D J)) := by
  rw [card_cfg_split e K a hK β hβK hβ J hJ hJβ f]
  push_cast
  rw [sum_div]
  refine sum_congr rfl (fun u _ => ?_)
  have hbr := ordering_to_labeling e (markLab K a D J)
    (fun c => ∀ i, i ≠ 0 → blockSum e c i = hT K β a f u i)
  rw [filter_filter] at hbr
  have hcnt : 0 < cnt n (a + D + 1) (typeOf (markLab K a D J)) := by
    apply Finset.card_pos.mpr
    exact ⟨markLab K a D J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hord : 0 < Fintype.card (Fin n ≃ G) := Fintype.card_pos_iff.mpr ⟨e⟩
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast hbr

end D

section Gaps

variable {n : ℕ}

/-- Consecutive times of `K` are at least `M` apart. -/
def Gaps (K : Finset (Fin n)) (M : ℕ) : Prop := ∀ a ∈ K, ∀ b ∈ K, a < b → a.val + M ≤ b.val

instance (K : Finset (Fin n)) (M : ℕ) : Decidable (Gaps K M) := by unfold Gaps; infer_instance

theorem gaps_classes {k L : ℕ} (K : Finset (Fin n)) (hK : K.card = k + 1) (hs : Gaps K L)
    (i : Fin (k + 1)) (hipos : 0 < i.val) : L ≤ typeOf (Llab (k := k) K) i := by
  obtain ⟨a, ha, haj⟩ := cntBelow_surj K (i.val - 1) (by rw [hK]; omega)
  obtain ⟨b, hb, hbj⟩ := cntBelow_surj K i.val (by rw [hK]; exact i.isLt)
  have hab : a < b := by
    by_contra h
    push Not at h
    have := (le_iff_cntBelow K ha b).mp h
    omega
  have hsub : Finset.Ioc a b ⊆ univ.filter (fun q => Llab (k := k) K q = i) := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    have h1 := (le_iff_cntBelow K hb q).mp hq.2
    have h2 := lt_of_cntBelow_lt K ha hq.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Llab, Fin.ext_iff]
    rw [show cntBelow K q = i.val by omega]
    exact Nat.mod_eq_of_lt i.isLt
  calc L ≤ b.val - a.val := by have := hs a ha b hb hab; omega
    _ = (Finset.Ioc a b).card := by rw [Fin.card_Ioc]
    _ ≤ _ := Finset.card_le_card hsub

end Gaps

section E

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-! ### Class sizes of `markLab` -/

theorem typeOf_markLab_mk (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n)
    (hJ : Function.Injective J) (d : Fin D) : typeOf (markLab K a D J) (mk a D d) = 1 := by
  unfold typeOf
  rw [filter_markLab_mk K a D J hJ, card_singleton]

theorem typeOf_markLab_atom (K : Finset (Fin n)) (a D : ℕ) (hK : K.card = a + 1) (β : Fin n)
    (hβ : ∀ x ∈ K, x ≤ β) (J : Fin D → Fin n) (hJβ : ∀ d, β < J d)
    (i : Fin (a + D + 1)) (hi1 : 1 ≤ i.val) (hia : i.val < a + 1) :
    typeOf (markLab K a D J) i = typeOf (Llab (k := a) K) ⟨i.val, hia⟩ := by
  unfold typeOf
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  rw [markLab_eq_atom_iff K a D hK β hβ J hJβ q i hi1 hia]
  have := Llab_eq_succ_iff K hK q ⟨i.val - 1, by omega⟩
  rw [show (⟨i.val - 1, by omega⟩ : Fin a).succ = ⟨i.val, hia⟩ from Fin.ext (by simp; omega)] at this
  rw [this]
  constructor <;> intro h <;> simp only [Fin.val_mk] at h ⊢ <;> omega

theorem typeOf_markLab_atom_pos (K : Finset (Fin n)) (a D : ℕ) (hK : K.card = a + 1) (β : Fin n)
    (hβ : ∀ x ∈ K, x ≤ β) (J : Fin D → Fin n) (hJβ : ∀ d, β < J d)
    (i : Fin (a + D + 1)) (hi1 : 1 ≤ i.val) (hia : i.val < a + 1) :
    0 < typeOf (markLab K a D J) i := by
  unfold typeOf
  obtain ⟨k, hk, hkj⟩ := cntBelow_surj K i.val (by rw [hK]; exact hia)
  exact Finset.card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _,
    (markLab_eq_atom_iff K a D hK β hβ J hJβ k i hi1 hia).mpr hkj⟩⟩

theorem typeOf_markLab_free (K : Finset (Fin n)) (a D : ℕ) (hK : K.card = a + 1) (β : Fin n)
    (hβ : ∀ x ∈ K, x ≤ β) (J : Fin D → Fin n) :
    n - 1 - β.val - D ≤ typeOf (markLab K a D J) 0 := by
  unfold typeOf
  have hsub : univ.filter (fun q : Fin n => β < q) ⊆
      (univ.filter (fun q : Fin n => β < q ∧ ∀ d, J d ≠ q)) ∪ univ.image J := by
    intro q hq
    rw [mem_union, mem_filter, mem_image]
    by_cases h : ∃ d, J d = q
    · right; obtain ⟨d, hd⟩ := h; exact ⟨d, mem_univ _, hd⟩
    · left; push Not at h; exact ⟨mem_univ _, (mem_filter.mp hq).2, h⟩
  have h1 : (univ.filter (fun q : Fin n => β < q)).card = n - 1 - β.val := by
    rw [show univ.filter (fun q : Fin n => β < q) = Finset.Ioi β by ext; simp, Fin.card_Ioi]
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : (univ.image J).card ≤ D := card_image_le.trans (by simp)
  have h4 : (univ.filter (fun q : Fin n => β < q ∧ ∀ d, J d ≠ q)).card
      ≤ (univ.filter (fun q => markLab K a D J q = 0)).card := by
    apply card_le_card
    intro q hq
    obtain ⟨_, hβq, hJq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, markLab_free K a D hK β hβ J q hJq hβq⟩
  omega

/-- The marked classes. -/
def markSet (a D : ℕ) : Finset (Fin (a + D + 1)) := univ.filter (fun i => a + 1 ≤ i.val)

theorem markSet_eq_image (a D : ℕ) : markSet a D = univ.image (mk a D) := by
  ext i
  simp only [markSet, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨⟨i.val - (a + 1), by have := i.isLt; omega⟩, by ext; simp [mk]; omega⟩
  · rintro ⟨d, rfl⟩; simp [mk]

theorem mk_injective (a D : ℕ) : Function.Injective (mk a D) := by
  intro x y h
  have := congrArg Fin.val h
  simp only [mk] at this
  exact Fin.ext (by omega)

theorem card_markSet_compl (a D : ℕ) : (markSet a D)ᶜ.card = a + 1 := by
  rw [card_compl, markSet_eq_image, card_image_of_injective _ (mk_injective a D), card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

theorem sum_markSet (K : Finset (Fin n)) (a D : ℕ) (J : Fin D → Fin n) (hJ : Function.Injective J) :
    ∑ i ∈ markSet a D, typeOf (markLab K a D J) i = D := by
  rw [markSet_eq_image, sum_image (fun x _ y _ h => mk_injective a D h)]
  simp [typeOf_markLab_mk K a D J hJ]

/-- The exponential error term of the conditioned Lemma 2, in a uniform shape. -/
theorem exp_err_le (n m' j a M : ℕ) (hm' : m' ≤ n) (h2 : 2 * (n - m') ≤ m') (hm0 : 0 < m')
    (hj : j ≤ a) :
    ((m' : ℝ) + 1) ^ (j + 1) * Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2)
      ≤ ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)) := by
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · calc ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (j + 1) := by
          apply pow_le_pow_left₀ (by positivity); exact_mod_cast Nat.add_le_add_right hm' 1
      _ ≤ ((n : ℝ) + 1) ^ (a + 1) := pow_le_pow_right₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
          (by omega)
  · apply Real.exp_le_exp.mpr
    have hmpos : (0 : ℝ) < m' := by exact_mod_cast hm0
    have ht : (((n - m' : ℕ) : ℝ)) * 2 ≤ m' := by exact_mod_cast (by omega : (n - m') * 2 ≤ m')
    have hM : (0 : ℝ) ≤ M := M.cast_nonneg
    have : (M : ℝ) / 2 ≤ (M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
      nlinarith
    linarith

/-! ### Configuration probabilities -/

/-- **Spread configurations.** -/
theorem prob_cfg_good (e : Fin n ≃ G) (K : Finset (Fin n)) (a : ℕ) (hK : K.card = a + 1)
    (β : Fin n) (hβK : β ∈ K) (hβ : ∀ x ∈ K, x ≤ β) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d)
    (f : {x // x ∈ K.erase β} → Fin D) (M : ℕ) (hspread : Gaps K M)
    (hfree : M + D + β.val + 1 ≤ n) (hD : 4 * D ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => cfgEvent K β J f σ)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - 1 / (n : ℝ) ^ a|
      ≤ ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)) := by
  rw [prob_cfg e K a hK β hβK hβ J hJ hJβ f]
  set w := typeOf (markLab K a D J) with hwdef
  set S := markSet a D with hSdef
  have hp : (0 : Fin (a + D + 1)) ∉ S := by simp [hSdef, markSet]
  obtain ⟨eL, heL0⟩ := exists_eL S 0 hp (card_markSet_compl a D)
  have hw : ∑ i, w i = n := typeOf_sum _
  set m' := ∑ i ∈ Sᶜ, w i with hm'def
  have hmD : m' + D = n := by
    have h1 : ∑ i ∈ S, w i = D := by rw [hSdef, hwdef]; exact sum_markSet K a D J hJ
    have h2 : ∑ i ∈ S, w i + m' = n := by rw [hm'def, sum_add_sum_compl, hw]
    omega
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  have hM : ∀ i, i ∉ S → M ≤ w i := by
    intro i hi
    have hia : i.val < a + 1 := by simpa [hSdef, markSet] using hi
    rcases Nat.eq_zero_or_pos i.val with h0 | h1
    · have : i = 0 := Fin.ext h0
      subst this
      have := typeOf_markLab_free K a D hK β hβ J
      rw [← hwdef] at this
      omega
    · rw [hwdef, typeOf_markLab_atom K a D hK β hβ J hJβ i h1 hia]
      exact gaps_classes K hK hspread _ h1
  set X := cnt m' (a + 1) (fun b => w (eL b).1) with hX
  set B := ((m' : ℝ) + 1) ^ (a + 1) *
    Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  set T : (Fin D → G) → Finset (Fin n → Fin (a + D + 1)) := fun u =>
    (univ.filter (fun d : Fin n → Fin (a + D + 1) => typeOf d = mergedType S 0 w m')).filter
      (fun d => ∀ i ∈ S, blockSum e d i = hT K β a f u i) with hTdef
  have hCE : ∀ u : Fin D → G,
      |((univ.filter (fun c : Fin n → Fin (a + D + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = hT K β a f u i)).card : ℝ)
        - ((T u).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ a)| ≤ ((T u).card : ℝ) * ((X : ℝ) * B) :=
    fun u => cond_exact e w S 0 hp eL heL0 M hM m' rfl hm0 hs (hT K β a f u)
  -- the targets on the marked classes are the values `u`
  have hTsum : ∑ u : Fin D → G, (T u).card = cnt n (a + D + 1) (mergedType S 0 w m') := by
    unfold cnt
    rw [card_eq_sum_card_fiberwise (f := fun d : Fin n → Fin (a + D + 1) => fun d' => blockSum e d (mk a D d'))
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl (fun u _ => ?_)
    congr 1
    ext d
    simp only [hTdef, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hd, hS'⟩
      refine ⟨hd, funext (fun d' => ?_)⟩
      have := hS' (mk a D d') (by rw [hSdef, markSet_eq_image]; exact mem_image_of_mem _ (mem_univ _))
      rwa [hT_mk] at this
    · rintro ⟨hd, rfl⟩
      refine ⟨hd, fun i hi => ?_⟩
      have hia : ¬ i.val < a + 1 := by simp [hSdef, markSet] at hi; omega
      rw [eq_mk_of_ge i hia, hT_mk]
  have hsplit := cnt_split w hw S 0 hp eL m' hm'def
  have hcnt : (0 : ℝ) < cnt n (a + D + 1) w := by
    have : 0 < cnt n (a + D + 1) w :=
      Finset.card_pos.mpr ⟨markLab K a D J, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBle : B ≤ ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)) :=
    exp_err_le n m' a a M (by omega) (by omega) hm0 le_rfl
  have hmain : ∑ u : Fin D → G, ((T u).card : ℝ) * ((X : ℝ) / (n : ℝ) ^ a)
      = (cnt n (a + D + 1) w : ℝ) * (1 / (n : ℝ) ^ a) := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, hsplit]; push_cast; ring
  have herr : ∑ u : Fin D → G, ((T u).card : ℝ) * ((X : ℝ) * B)
      = (cnt n (a + D + 1) w : ℝ) * B := by
    rw [← sum_mul, ← Nat.cast_sum, hTsum, hsplit]; push_cast; ring
  rw [← sum_div, show (1 : ℝ) / (n : ℝ) ^ a = (cnt n (a + D + 1) w : ℝ) * (1 / (n : ℝ) ^ a)
      / (cnt n (a + D + 1) w : ℝ) by field_simp, ← sub_div, abs_div, abs_of_pos hcnt,
    div_le_iff₀ hcnt, ← hmain]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => hCE u)).trans ?_)
  rw [herr, mul_comm]
  exact mul_le_mul_of_nonneg_right hBle hcnt.le

/-- **All configurations**: an upper bound. -/
theorem prob_cfg_le (e : Fin n ≃ G) (K : Finset (Fin n)) (a : ℕ) (hK : K.card = a + 1)
    (β : Fin n) (hβK : β ∈ K) (hβ : ∀ x ∈ K, x ≤ β) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d)
    (f : {x // x ∈ K.erase β} → Fin D) (M : ℕ) (hM2 : 2 ≤ M)
    (hfree : M + D + β.val + 1 ≤ n) (hsmall : 4 * ((a + D) * M) ≤ n) :
    ((univ.filter (fun σ : Fin n ≃ G => cfgEvent K β J f σ)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ 2 ^ (a + D) * (1 / (n : ℝ) ^ a + ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4))) := by
  rw [prob_cfg e K a hK β hβK hβ J hJ hJβ f]
  have hcardG : Fintype.card G = n := by
    rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  set w := typeOf (markLab K a D J) with hwdef
  set S := univ.filter (fun i : Fin (a + D + 1) => i ≠ 0 ∧ w i < M) with hSdef
  have hp : (0 : Fin (a + D + 1)) ∉ S := by simp [hSdef]
  have hw : ∑ i, w i = n := typeOf_sum _
  have hS : ∀ i ∈ S, 0 < w i := by
    intro i hi
    have hi0 : i ≠ 0 := (mem_filter.mp hi).2.1
    by_cases hia : i.val < a + 1
    · have hi1 : 1 ≤ i.val := by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · exact absurd (Fin.ext h) hi0
        · exact h
      exact typeOf_markLab_atom_pos K a D hK β hβ J hJβ i hi1 hia
    · rw [hwdef, eq_mk_of_ge i hia, typeOf_markLab_mk K a D J hJ]; omega
  have hmarkS : markSet a D ⊆ S := by
    intro i hi
    have hia : ¬ i.val < a + 1 := by simp [markSet] at hi; omega
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro h; rw [h] at hia; simp at hia
    · rw [hwdef, eq_mk_of_ge i hia, typeOf_markLab_mk K a D J hJ]; omega
  have hScard : D ≤ S.card := by
    have := card_le_card hmarkS
    rwa [markSet_eq_image, card_image_of_injective _ (mk_injective a D), card_univ,
      Fintype.card_fin] at this
  have hScard2 : S.card ≤ a + D := by
    have : S ⊆ univ.erase 0 := fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.1, mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  have h0c : (0 : Fin (a + D + 1)) ∈ Sᶜ := mem_compl.mpr hp
  set j := Sᶜ.card - 1 with hjdef
  have hj : Sᶜ.card = j + 1 := by
    have := card_pos.mpr ⟨_, h0c⟩; omega
  have hSj : S.card + j = a + D := by
    have := card_add_card_compl S
    rw [Fintype.card_fin] at this; omega
  have hfr : M ≤ w 0 := by
    have := typeOf_markLab_free K a D hK β hβ J
    rw [← hwdef] at this; omega
  have hM : ∀ i, i ∉ S → M ≤ w i := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [hi0]; exact hfr
    · by_contra hlt
      push Not at hlt
      exact hi (mem_filter.mpr ⟨mem_univ _, hi0, hlt⟩)
  set m' := ∑ i ∈ Sᶜ, w i with hm'def
  have hSsum : ∑ i ∈ S, w i ≤ (a + D) * M := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, M := sum_le_sum (fun i hi => (mem_filter.mp hi).2.2.le)
      _ = S.card * M := by rw [sum_const, smul_eq_mul]
      _ ≤ (a + D) * M := Nat.mul_le_mul_right _ hScard2
  have h2 : ∑ i ∈ S, w i + m' = n := by rw [hm'def, sum_add_sum_compl, hw]
  have hm0 : 0 < m' := by
    have : w 0 ≤ m' := single_le_sum (fun _ _ => Nat.zero_le _) h0c
    omega
  have hs : n - m' ≤ m' := by omega
  set Bj := ((m' : ℝ) + 1) ^ (j + 1) *
    Real.exp (-((M : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hBj
  have hCB : ∀ u : Fin D → G,
      ((univ.filter (fun c : Fin n → Fin (a + D + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = hT K β a f u i)).card : ℝ)
        ≤ (cnt n (a + D + 1) w : ℝ) * ((1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + Bj)) :=
    fun u => cond_bound e w hw S 0 hp hS hj M hM m' rfl hm0 hs (hT K β a f u)
  have hcnt : (0 : ℝ) < cnt n (a + D + 1) w := by
    have : 0 < cnt n (a + D + 1) w :=
      Finset.card_pos.mpr ⟨markLab K a D J, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBj0 : 0 ≤ Bj := by rw [hBj]; positivity
  have hBjle : Bj ≤ ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4)) :=
    exp_err_le n m' j a M (by omega) (by omega) hm0 (by omega)
  -- sum over the marked values
  calc ∑ u : Fin D → G, ((univ.filter (fun c : Fin n → Fin (a + D + 1) =>
          typeOf c = w ∧ ∀ i, i ≠ 0 → blockSum e c i = hT K β a f u i)).card : ℝ)
          / cnt n (a + D + 1) w
      ≤ ∑ _u : Fin D → G, ((1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + Bj)) := by
        refine sum_le_sum (fun u _ => ?_)
        rw [div_le_iff₀ hcnt, mul_comm]
        exact hCB u
    _ = (n : ℝ) ^ D * ((1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + Bj)) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, hcardG, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 2 ^ (a + D) * (1 / (n : ℝ) ^ a + ((n : ℝ) + 1) ^ (a + 1) * Real.exp (-((M : ℝ) / 4))) := by
        obtain ⟨t, ht⟩ : ∃ t, S.card = D + t := ⟨S.card - D, by omega⟩
        have hat : a = t + j := by omega
        rw [ht]
        have hx : (1 / (m' : ℝ)) ≤ 2 / n := by
          rw [div_le_div_iff₀ (by exact_mod_cast hm0) hnpos]
          have : n ≤ 2 * m' := by omega
          have : (n : ℝ) ≤ 2 * m' := by exact_mod_cast this
          linarith
        have hxs : (1 / (m' : ℝ)) ^ (D + t) ≤ (2 / n) ^ (D + t) :=
          pow_le_pow_left₀ (by positivity) hx _
        have hA : (n : ℝ) ^ D * (2 / (n : ℝ)) ^ (D + t) = 2 ^ (D + t) / (n : ℝ) ^ t := by
          rw [div_pow, pow_add (n : ℝ)]; field_simp
        have hnt : (1 : ℝ) ≤ (n : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
        have h2pow : (2 : ℝ) ^ (D + t) ≤ 2 ^ (a + D) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (n : ℝ) ^ D * ((1 / (m' : ℝ)) ^ (D + t) * (1 / (n : ℝ) ^ j + Bj))
            ≤ (n : ℝ) ^ D * ((2 / (n : ℝ)) ^ (D + t) * (1 / (n : ℝ) ^ j + Bj)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hxs (by positivity)
          _ = 2 ^ (D + t) / (n : ℝ) ^ t * (1 / (n : ℝ) ^ j + Bj) := by rw [← hA]; ring
          _ = 2 ^ (D + t) * (1 / (n : ℝ) ^ a) + 2 ^ (D + t) * (Bj / (n : ℝ) ^ t) := by
              rw [hat, pow_add]; field_simp; ring
          _ ≤ 2 ^ (a + D) * (1 / (n : ℝ) ^ a) + 2 ^ (a + D) * (((n : ℝ) + 1) ^ (a + 1)
                * Real.exp (-((M : ℝ) / 4))) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right h2pow (by positivity)
              · apply mul_le_mul h2pow _ (by positivity) (by positivity)
                calc Bj / (n : ℝ) ^ t ≤ Bj := div_le_self hBj0 hnt
                  _ ≤ _ := hBjle
          _ = _ := by ring

end E

section F

/-! ### Bonferroni over configurations -/

theorem bonf_partial (H R : ℕ) (hH : 1 ≤ H) :
    ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * (H.choose r : ℝ) = (-1) ^ R * ((H - 1).choose R : ℝ) := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast; ring

theorem bonf_err (H R : ℕ) :
    |(if H = 0 then (1 : ℝ) else 0) - ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * (H.choose r : ℝ)|
      ≤ (H.choose (R + 1) : ℝ) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · subst h0
    rw [sum_range_succ']
    simp
  · rw [if_neg (by omega), bonf_partial H R hpos, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    linarith [(Nat.choose H' (R + 1)).cast_nonneg (α := ℝ)]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Times before `β` whose partial sum is one of the marked points. -/
def hitSet (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (σ : Fin n → G) : Finset (Fin n) :=
  univ.filter (fun q : Fin n => q < β ∧ ∃ d, psum σ q = psum σ β + σ (J d))

/-- The times before `β`. -/
def before (β : Fin n) : Finset (Fin n) := univ.filter (fun q : Fin n => q < β)

theorem hitSet_sub (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (σ : Fin n → G) :
    hitSet β J σ ⊆ before β := by
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩

theorem card_before (β : Fin n) : (before β).card = β.val := by
  rw [show before β = Finset.Iio β by ext; simp [before], Fin.card_Iio]

theorem card_cfg_f (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (hJ : Function.Injective J)
    (σ : Fin n ≃ G) (A : Finset (Fin n)) (hA : A ⊆ before β) :
    (univ.filter (fun f : {x // x ∈ (insert β A).erase β} → Fin D =>
        cfgEvent (insert β A) β J f σ)).card = if A ⊆ hitSet β J σ then 1 else 0 := by
  have hβA : β ∉ A := fun h => by simpa [before] using hA h
  have hE : (insert β A).erase β = A := erase_insert hβA
  have hmemA : ∀ q, q ∈ (insert β A).erase β → q ∈ A := fun q hq => by rw [hE] at hq; exact hq
  have hpi : univ.filter (fun f : {x // x ∈ (insert β A).erase β} → Fin D =>
        cfgEvent (insert β A) β J f σ)
      = Fintype.piFinset (fun x : {x // x ∈ (insert β A).erase β} =>
          univ.filter (fun d => psum σ x.1 = psum σ β + σ (J d))) := by
    ext f
    rw [Fintype.mem_piFinset]
    constructor
    · intro h x; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2 x.1 x.2⟩
    · intro h; exact mem_filter.mpr ⟨mem_univ _, fun q hq => (mem_filter.mp (h ⟨q, hq⟩)).2⟩
  rw [hpi, Fintype.card_piFinset]
  have hone : ∀ x : {x // x ∈ (insert β A).erase β},
      (univ.filter (fun d => psum σ x.1 = psum σ β + σ (J d))).card
        = if x.1 ∈ hitSet β J σ then 1 else 0 := by
    intro x
    have hle : (univ.filter (fun d => psum σ x.1 = psum σ β + σ (J d))).card ≤ 1 := by
      rw [card_le_one]
      intro d1 h1 d2 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      rw [e1] at e2
      exact hJ (σ.injective (add_left_cancel e2))
    have hx : x.1 < β := by
      simpa [before] using hA (hmemA x.1 x.2)
    by_cases hm : x.1 ∈ hitSet β J σ
    · rw [if_pos hm]
      obtain ⟨d, hd⟩ := (mem_filter.mp hm).2.2
      have : 0 < (univ.filter (fun d => psum σ x.1 = psum σ β + σ (J d))).card :=
        card_pos.mpr ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
      omega
    · rw [if_neg hm, card_eq_zero, filter_eq_empty_iff]
      intro d _ hd
      exact hm (mem_filter.mpr ⟨mem_univ _, hx, d, hd⟩)
  simp_rw [hone]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h q hq
    have hq' : q ∈ (insert β A).erase β := by rw [hE]; exact hq
    exact h ⟨q, hq'⟩
  · intro h x
    exact h (hmemA x.1 x.2)

theorem sum_card_cfg_f (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (hJ : Function.Injective J)
    (σ : Fin n ≃ G) (r : ℕ) :
    ∑ A ∈ (before β).powersetCard r, (univ.filter (fun f : {x // x ∈ (insert β A).erase β} → Fin D =>
        cfgEvent (insert β A) β J f σ)).card = (hitSet β J σ).card.choose r := by
  rw [sum_congr rfl (fun A hA => card_cfg_f β J hJ σ A (mem_powersetCard.mp hA).1), sum_boole,
    Nat.cast_id, ← card_powersetCard]
  congr 1
  ext A
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, hs⟩; exact ⟨hs, hc⟩
  · rintro ⟨hs, hc⟩; exact ⟨⟨hs.trans (hitSet_sub β J σ), hc⟩, hs⟩

/-- The configuration counts `Q_r = ∑_{A, f} #{σ : event}`. -/
noncomputable def Qc (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (r : ℕ) : ℝ :=
  ∑ A ∈ (before β).powersetCard r, ∑ f : {x // x ∈ (insert β A).erase β} → Fin D,
    ((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)

theorem sum_choose_hit (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (hJ : Function.Injective J) (r : ℕ) :
    ∑ σ : Fin n ≃ G, ((hitSet β J σ).card.choose r : ℝ) = Qc (G := G) β J r := by
  unfold Qc
  simp_rw [← sum_card_cfg_f β J hJ _ r]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl (fun A _ => ?_)
  simp_rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  rw [sum_comm]

/-- **Bonferroni over configurations.** -/
theorem allNew_bonferroni (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (hJ : Function.Injective J)
    (R : ℕ) :
    |((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ)
        - ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * Qc (G := G) β J r|
      ≤ Qc (G := G) β J (R + 1) := by
  rw [← sum_choose_hit β J hJ (R + 1)]
  have hcard : ((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ)
      = ∑ σ : Fin n ≃ G, (if (hitSet β J σ).card = 0 then (1 : ℝ) else 0) := by
    rw [← sum_boole]; congr 2; ext σ; simp [card_eq_zero]
  have hmain : ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * Qc (G := G) β J r
      = ∑ σ : Fin n ≃ G, ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((hitSet β J σ).card.choose r : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl (fun r _ => ?_)
    rw [← sum_choose_hit β J hJ r, mul_sum]
  rw [hcard, hmain, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun σ _ => bonf_err _ R))

end F

section F2

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- Configurations whose times are not `M`-separated. -/
theorem card_bad (β : Fin n) (r M : ℕ) :
    (((before β).powersetCard r).filter (fun A => ¬ Gaps (insert β A) M)).card
      ≤ r * M * β.val.choose (r - 1) := by
  rcases r with _ | r
  · rw [card_eq_zero.mpr]
    · simp
    rw [filter_eq_empty_iff]
    intro A hA
    rw [mem_powersetCard, card_eq_zero] at hA
    rw [hA.2, insert_empty]
    intro hng
    apply hng
    intro x hx y hy hxy
    rw [mem_singleton] at hx hy
    subst hx; subst hy
    exact absurd hxy (lt_irrefl _)
  set Bset : Finset (Fin n) → Finset (Fin n) := fun A' =>
    (A'.biUnion (fun x => univ.filter (fun y : Fin n => x ≤ y ∧ y.val < x.val + M)))
      ∪ univ.filter (fun y : Fin n => y < β ∧ β.val < y.val + M) with hBset
  have hsub : ((before β).powersetCard (r + 1)).filter (fun A => ¬ Gaps (insert β A) M)
      ⊆ ((before β).powersetCard r).biUnion (fun A' => (Bset A').image (fun y => insert y A')) := by
    intro A hA
    obtain ⟨hAP, hns⟩ := mem_filter.mp hA
    obtain ⟨hAsub, hAc⟩ := mem_powersetCard.mp hAP
    have hlt : ∀ x ∈ A, x < β := fun x hx => by simpa [before] using hAsub hx
    simp only [Gaps] at hns
    push Not at hns
    obtain ⟨x, hx, y, hy, hxy, hyx⟩ := hns
    rw [mem_biUnion]
    by_cases hyb : y = β
    · subst hyb
      have hxA : x ∈ A := by
        rcases mem_insert.mp hx with h | h
        · exact absurd h (ne_of_lt hxy)
        · exact h
      refine ⟨A.erase x, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨(erase_subset _ _).trans hAsub, by rw [card_erase_of_mem hxA, hAc]; rfl⟩
      · rw [mem_image]
        refine ⟨x, ?_, insert_erase hxA⟩
        rw [hBset, mem_union]
        right
        exact mem_filter.mpr ⟨mem_univ _, hxy, hyx⟩
    · have hyA : y ∈ A := by
        rcases mem_insert.mp hy with h | h
        · exact absurd h hyb
        · exact h
      have hxA : x ∈ A := by
        rcases mem_insert.mp hx with h | h
        · subst h; exact absurd (lt_trans hxy (hlt y hyA)) (lt_irrefl _)
        · exact h
      refine ⟨A.erase y, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨(erase_subset _ _).trans hAsub, by rw [card_erase_of_mem hyA, hAc]; rfl⟩
      · rw [mem_image]
        refine ⟨y, ?_, insert_erase hyA⟩
        rw [hBset, mem_union]
        left
        rw [mem_biUnion]
        exact ⟨x, mem_erase.mpr ⟨ne_of_lt hxy, hxA⟩, mem_filter.mpr ⟨mem_univ _, le_of_lt hxy, hyx⟩⟩
  have hB : ∀ A' ∈ (before β).powersetCard r, (Bset A').card ≤ r * M + M := by
    intro A' hA'
    have hA'c := (mem_powersetCard.mp hA').2
    rw [hBset]
    refine le_trans (card_union_le _ _) (add_le_add ?_ ?_)
    · refine le_trans card_biUnion_le ?_
      calc ∑ x ∈ A', (univ.filter (fun y : Fin n => x ≤ y ∧ y.val < x.val + M)).card
          ≤ ∑ _x ∈ A', M := by
            refine sum_le_sum (fun x _ => ?_)
            calc _ ≤ (Finset.Ico x.val (x.val + M)).card := by
                  apply card_le_card_of_injOn (fun y : Fin n => y.val)
                  · intro y hy
                    obtain ⟨_, h1, h2⟩ := mem_filter.mp hy
                    rw [coe_Ico, Set.mem_Ico]
                    exact ⟨h1, h2⟩
                  · intro y1 _ y2 _ h; exact Fin.ext h
              _ = M := by rw [Nat.card_Ico]; omega
        _ = r * M := by rw [sum_const, smul_eq_mul, hA'c]
    · calc (univ.filter (fun y : Fin n => y < β ∧ β.val < y.val + M)).card
          ≤ (Finset.Ico (β.val - M) β.val).card := by
            apply card_le_card_of_injOn (fun y : Fin n => y.val)
            · intro y hy
              obtain ⟨_, h1, h2⟩ := mem_filter.mp hy
              rw [coe_Ico, Set.mem_Ico]
              have h1' : y.val < β.val := h1
              exact ⟨show β.val - M ≤ y.val by omega, h1'⟩
            · intro y1 _ y2 _ h; exact Fin.ext h
        _ ≤ M := by rw [Nat.card_Ico]; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ A' ∈ (before β).powersetCard r, ((Bset A').image (fun y => insert y A')).card :=
        card_biUnion_le
    _ ≤ ∑ _A' ∈ (before β).powersetCard r, (r * M + M) :=
        sum_le_sum (fun A' hA' => le_trans card_image_le (hB A' hA'))
    _ = (r + 1) * M * β.val.choose (r + 1 - 1) := by
        rw [sum_const, smul_eq_mul, card_powersetCard, card_before, Nat.add_sub_cancel]; ring

/-- The error `ε_r` of a spread configuration. -/
noncomputable def epsA (n r M : ℕ) : ℝ := ((n : ℝ) + 1) ^ (r + 1) * Real.exp (-((M : ℝ) / 4))

theorem epsA_nonneg (n r M : ℕ) : 0 ≤ epsA n r M := by unfold epsA; positivity

theorem card_f_type (β : Fin n) {D : ℕ} (A : Finset (Fin n)) (hβA : β ∉ A) :
    Fintype.card ({x // x ∈ (insert β A).erase β} → Fin D) = D ^ A.card := by
  rw [Fintype.card_fun, Fintype.card_coe, erase_insert hβA, Fintype.card_fin]

theorem cfg_hyps (β : Fin n) (A : Finset (Fin n)) (r : ℕ) (hA : A ∈ (before β).powersetCard r) :
    β ∉ A ∧ (insert β A).card = r + 1 ∧ β ∈ insert β A ∧ ∀ x ∈ insert β A, x ≤ β := by
  obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
  have hlt : ∀ x ∈ A, x < β := fun x hx => by simpa [before] using hAs hx
  have hβA : β ∉ A := fun h => absurd (hlt β h) (lt_irrefl _)
  refine ⟨hβA, by rw [card_insert_of_notMem hβA, hAc], mem_insert_self _ _, fun x hx => ?_⟩
  rcases mem_insert.mp hx with h | h
  · exact h.le
  · exact (hlt x h).le

theorem Qc_div (β : Fin n) {D : ℕ} (J : Fin D → Fin n) (r : ℕ) :
    Qc (G := G) β J r / Fintype.card (Fin n ≃ G)
      = ∑ A ∈ (before β).powersetCard r, ∑ f : {x // x ∈ (insert β A).erase β} → Fin D,
          ((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)
            / Fintype.card (Fin n ≃ G) := by
  unfold Qc
  rw [sum_div]
  exact sum_congr rfl (fun A _ => sum_div _ _ _)

theorem Qc_upper (e : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d) (r M : ℕ) (hM2 : 2 ≤ M)
    (hfree : M + D + β.val + 1 ≤ n) (hsmall : 4 * ((r + D) * M) ≤ n) :
    Qc (G := G) β J r / Fintype.card (Fin n ≃ G)
      ≤ (β.val.choose r : ℝ) * ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M))) := by
  rw [Qc_div]
  calc _ ≤ ∑ _A ∈ (before β).powersetCard r, ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M))) := by
        refine sum_le_sum (fun A hA => ?_)
        obtain ⟨hβA, hK, hβK, hβ⟩ := cfg_hyps β A r hA
        have hAc := (mem_powersetCard.mp hA).2
        calc _ ≤ ∑ _f : {x // x ∈ (insert β A).erase β} → Fin D,
              (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M)) :=
              sum_le_sum (fun f _ => prob_cfg_le e (insert β A) r hK β hβK hβ J hJ hJβ f M hM2 hfree hsmall)
          _ = _ := by
              rw [sum_const, card_univ, card_f_type β A hβA, hAc, nsmul_eq_mul]; push_cast; ring
    _ = _ := by rw [sum_const, card_powersetCard, card_before, nsmul_eq_mul]

theorem Qc_approx (e : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d) (r M : ℕ) (hM2 : 2 ≤ M)
    (hfree : M + D + β.val + 1 ≤ n) (hsmall : 4 * ((r + D) * M) ≤ n) :
    |Qc (G := G) β J r / Fintype.card (Fin n ≃ G) - (β.val.choose r : ℝ) * ((D : ℝ) ^ r / (n : ℝ) ^ r)|
      ≤ (β.val.choose r : ℝ) * ((D : ℝ) ^ r * epsA n r M)
        + ((r * M * β.val.choose (r - 1) : ℕ) : ℝ)
          * ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M) + 1 / (n : ℝ) ^ r)) := by
  have hD4 : 4 * D ≤ n := by
    have : D ≤ (r + D) * M := le_trans (Nat.le_add_left D r) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  set U : ℝ := 2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M) with hU
  set ε := epsA n r M with hε
  have hε0 : 0 ≤ ε := epsA_nonneg n r M
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ r := by positivity
  rw [Qc_div]
  have hconst : (β.val.choose r : ℝ) * ((D : ℝ) ^ r / (n : ℝ) ^ r)
      = ∑ A ∈ (before β).powersetCard r, ∑ _f : {x // x ∈ (insert β A).erase β} → Fin D,
          1 / (n : ℝ) ^ r := by
    rw [← card_before β, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun A hA => ?_)
    rw [sum_const, card_univ, card_f_type β A (cfg_hyps β A r hA).1, (mem_powersetCard.mp hA).2,
      nsmul_eq_mul]
    push_cast; ring
  rw [hconst, ← sum_sub_distrib]
  -- per configuration
  have hper : ∀ A ∈ (before β).powersetCard r, ∀ f : {x // x ∈ (insert β A).erase β} → Fin D,
      |((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)
          / Fintype.card (Fin n ≃ G) - 1 / (n : ℝ) ^ r|
        ≤ ε + (if Gaps (insert β A) M then 0 else U + 1 / (n : ℝ) ^ r) := by
    intro A hA f
    obtain ⟨hβA, hK, hβK, hβ⟩ := cfg_hyps β A r hA
    by_cases hg : Gaps (insert β A) M
    · rw [if_pos hg, add_zero]
      exact prob_cfg_good e (insert β A) r hK β hβK hβ J hJ hJβ f M hg hfree hD4
    · rw [if_neg hg]
      have hup := prob_cfg_le e (insert β A) r hK β hβK hβ J hJ hJβ f M hM2 hfree hsmall
      have hup' : ((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)
          / Fintype.card (Fin n ≃ G) ≤ U := by rw [hU, hε]; exact hup
      have hP0 : (0 : ℝ) ≤ ((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)
          / Fintype.card (Fin n ≃ G) := by positivity
      rw [abs_le]; constructor <;> linarith
  calc |∑ A ∈ (before β).powersetCard r, (∑ f : {x // x ∈ (insert β A).erase β} → Fin D,
          ((univ.filter (fun σ : Fin n ≃ G => cfgEvent (insert β A) β J f σ)).card : ℝ)
            / Fintype.card (Fin n ≃ G)
        - ∑ _f : {x // x ∈ (insert β A).erase β} → Fin D, 1 / (n : ℝ) ^ r)|
      ≤ ∑ A ∈ (before β).powersetCard r, ∑ _f : {x // x ∈ (insert β A).erase β} → Fin D,
          (ε + (if Gaps (insert β A) M then 0 else U + 1 / (n : ℝ) ^ r)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun A hA => ?_))
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun f _ => hper A hA f))
    _ = ∑ A ∈ (before β).powersetCard r, ((D : ℝ) ^ r * ε
          + (if Gaps (insert β A) M then 0 else (D : ℝ) ^ r * (U + 1 / (n : ℝ) ^ r))) := by
        refine sum_congr rfl (fun A hA => ?_)
        rw [sum_const, card_univ, card_f_type β A (cfg_hyps β A r hA).1, (mem_powersetCard.mp hA).2,
          nsmul_eq_mul]
        push_cast
        split_ifs <;> ring
    _ = (β.val.choose r : ℝ) * ((D : ℝ) ^ r * ε)
          + ((((before β).powersetCard r).filter (fun A => ¬ Gaps (insert β A) M)).card : ℝ)
            * ((D : ℝ) ^ r * (U + 1 / (n : ℝ) ^ r)) := by
        rw [sum_add_distrib, sum_const, card_powersetCard, card_before, nsmul_eq_mul, sum_ite,
          sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_bad β r M

end F2

section F3

/-- Bonferroni for the binomial: partial sums of `(1 - x)^β` alternate around it. -/
theorem binom_bonf (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (β : ℕ) : ∀ R : ℕ,
    0 ≤ (-1 : ℝ) ^ R * ((1 - x) ^ β - ∑ r ∈ range R, (β.choose r : ℝ) * (-x) ^ r) ∧
      (-1 : ℝ) ^ R * ((1 - x) ^ β - ∑ r ∈ range R, (β.choose r : ℝ) * (-x) ^ r)
        ≤ (β.choose R : ℝ) * x ^ R := by
  induction β with
  | zero =>
    intro R
    rcases R with _ | k
    · simp
    · rw [sum_range_succ']
      simp
  | succ β ih =>
    intro R
    rcases R with _ | k
    · simp only [pow_zero, range_zero, sum_empty, sub_zero, one_mul, Nat.choose_zero_right,
        Nat.cast_one]
      exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
    · have e1 : ∀ k, ∑ r ∈ range (k + 1), ((β + 1).choose r : ℝ) * (-x) ^ r
          = ∑ r ∈ range (k + 1), (β.choose r : ℝ) * (-x) ^ r
            + (-x) * ∑ r ∈ range k, (β.choose r : ℝ) * (-x) ^ r := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [sum_range_succ, ihk, sum_range_succ (fun r => (β.choose r : ℝ) * (-x) ^ r) (k + 1),
            sum_range_succ (fun r => (β.choose r : ℝ) * (-x) ^ r) k, Nat.choose_succ_succ]
          push_cast; ring
      obtain ⟨a1, a2⟩ := ih (k + 1)
      obtain ⟨b1, b2⟩ := ih k
      set A := (1 - x) ^ β - ∑ r ∈ range (k + 1), (β.choose r : ℝ) * (-x) ^ r
      set B := (1 - x) ^ β - ∑ r ∈ range k, (β.choose r : ℝ) * (-x) ^ r
      have hid : (-1 : ℝ) ^ (k + 1) * ((1 - x) ^ (β + 1)
          - ∑ r ∈ range (k + 1), ((β + 1).choose r : ℝ) * (-x) ^ r)
          = (-1 : ℝ) ^ (k + 1) * A + x * ((-1 : ℝ) ^ k * B) := by
        rw [e1, pow_succ (1 - x)]
        simp only [A, B]
        ring
      rw [hid, Nat.choose_succ_succ]
      push_cast
      constructor
      · have := mul_nonneg hx0 b1
        linarith
      · have h3 : x * ((-1 : ℝ) ^ k * B) ≤ x * ((β.choose k : ℝ) * x ^ k) :=
          mul_le_mul_of_nonneg_left b2 hx0
        have h4 : x * ((β.choose k : ℝ) * x ^ k) = (β.choose k : ℝ) * x ^ (k + 1) := by ring
        linarith

theorem binom_trunc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (β R : ℕ) :
    |∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((β.choose r : ℝ) * x ^ r) - (1 - x) ^ β|
      ≤ (β.choose (R + 1) : ℝ) * x ^ (R + 1) := by
  obtain ⟨h1, h2⟩ := binom_bonf x hx0 hx1 β (R + 1)
  have he : ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((β.choose r : ℝ) * x ^ r)
      = ∑ r ∈ range (R + 1), (β.choose r : ℝ) * (-x) ^ r := by
    refine sum_congr rfl (fun r _ => ?_)
    rw [neg_pow]; ring
  rw [he, abs_sub_comm]
  have : |(1 - x) ^ β - ∑ r ∈ range (R + 1), (β.choose r : ℝ) * (-x) ^ r|
      = |(-1 : ℝ) ^ (R + 1) * ((1 - x) ^ β - ∑ r ∈ range (R + 1), (β.choose r : ℝ) * (-x) ^ r)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [this, abs_of_nonneg h1]
  exact h2

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

/-- The raw error of the avoidance estimate. -/
noncomputable def errRaw (n b D R M : ℕ) : ℝ :=
  (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * (1 / (n : ℝ) ^ (R + 1) + epsA n (R + 1) M)))
  + ∑ r ∈ range (R + 1), ((b.choose r : ℝ) * ((D : ℝ) ^ r * epsA n r M)
      + ((r * M * b.choose (r - 1) : ℕ) : ℝ)
        * ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M) + 1 / (n : ℝ) ^ r)))
  + (b.choose (R + 1) : ℝ) * ((D : ℝ) / n) ^ (R + 1)

/-- **Avoidance, raw form.** The probability that no time before `β` hits a marked point. -/
theorem avoid_raw (e : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d) (R M : ℕ) (hM2 : 2 ≤ M)
    (hfree : M + D + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + D) * M) ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - (1 - (D : ℝ) / n) ^ β.val| ≤ errRaw n β.val D R M := by
  have hord : (0 : ℝ) < Fintype.card (Fin n ≃ G) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x : ℝ := (D : ℝ) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hn]; exact_mod_cast (show D ≤ n by omega)
  have hB := allNew_bonferroni (G := G) β J hJ R
  have hB' : |((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ) / Fintype.card (Fin n ≃ G)
      - ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * (Qc (G := G) β J r / Fintype.card (Fin n ≃ G))|
      ≤ Qc (G := G) β J (R + 1) / Fintype.card (Fin n ≃ G) := by
    rw [← div_le_div_iff_of_pos_right hord, ← abs_of_pos hord, ← abs_div, abs_of_pos hord] at hB
    convert hB using 2
    rw [sub_div, sum_div]
    congr 1
    exact sum_congr rfl (fun r _ => by ring)
  have hsm : ∀ r ≤ R + 1, 4 * ((r + D) * M) ≤ n := by
    intro r hr
    have : (r + D) * M ≤ (R + 1 + D) * M := Nat.mul_le_mul_right _ (by omega)
    omega
  have hup := Qc_upper e β J hJ hJβ (R + 1) M hM2 hfree (hsm _ le_rfl)
  have happ : ∀ r ∈ range (R + 1),
      |(-1 : ℝ) ^ r * (Qc (G := G) β J r / Fintype.card (Fin n ≃ G))
          - (-1 : ℝ) ^ r * ((β.val.choose r : ℝ) * x ^ r)|
        ≤ (β.val.choose r : ℝ) * ((D : ℝ) ^ r * epsA n r M)
          + ((r * M * β.val.choose (r - 1) : ℕ) : ℝ)
            * ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / (n : ℝ) ^ r + epsA n r M) + 1 / (n : ℝ) ^ r)) := by
    intro r hr
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have := Qc_approx e β J hJ hJβ r M hM2 hfree (hsm r (by simp at hr; omega))
    rwa [show (β.val.choose r : ℝ) * ((D : ℝ) ^ r / (n : ℝ) ^ r) = (β.val.choose r : ℝ) * x ^ r by
      rw [hx, div_pow]] at this
  have hbin := binom_trunc x hx0 hx1 β.val R
  unfold errRaw
  rw [← hx]
  calc _ = |(((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ) / Fintype.card (Fin n ≃ G)
          - ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * (Qc (G := G) β J r / Fintype.card (Fin n ≃ G)))
        + ∑ r ∈ range (R + 1), ((-1 : ℝ) ^ r * (Qc (G := G) β J r / Fintype.card (Fin n ≃ G))
            - (-1 : ℝ) ^ r * ((β.val.choose r : ℝ) * x ^ r))
        + (∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((β.val.choose r : ℝ) * x ^ r) - (1 - x) ^ β.val)| := by
        rw [sum_sub_distrib]; ring_nf
    _ ≤ _ := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hB'.trans hup)
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum happ)))) hbin)

end F3

section F4

/-! ### A uniform form of the error -/

theorem choose_le_div (b m n : ℕ) (hb : b ≤ n) : (b.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  calc (b.choose m : ℝ) ≤ (b : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m b
    _ ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by gcongr

theorem choose_le_pow' (b m n : ℕ) (hb : b ≤ n) : (b.choose m : ℝ) ≤ (n : ℝ) ^ m := by
  have : b.choose m ≤ n ^ m := (Nat.choose_le_pow b m).trans (Nat.pow_le_pow_left hb m)
  exact_mod_cast this

/-- The uniform error: a factorial tail, a term of order `M/n`, and an exponentially small term. -/
noncomputable def errAv (n D R M : ℕ) : ℝ :=
  (2 ^ D * (2 * (D : ℝ)) ^ (R + 1) + (D : ℝ) ^ (R + 1)) / ((R + 1).factorial : ℝ)
  + (M : ℝ) / n * ∑ r ∈ range (R + 1), (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r / ((r - 1).factorial : ℝ)
  + ((R : ℝ) + 2) ^ 2 * (1 + M) * (((n : ℝ) + 1) ^ (2 * R + 3) * ((D : ℝ) + 1) ^ (R + 1)
      * 2 ^ (R + 1 + D) * Real.exp (-((M : ℝ) / 4)))

theorem errRaw_le (n b D R M : ℕ) (hn : 0 < n) (hb : b ≤ n) :
    errRaw n b D R M ≤ errAv n D R M := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (n : ℝ) with hNdef
  set E := Real.exp (-((M : ℝ) / 4)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set Y := (N + 1) ^ (2 * R + 3) * ((D : ℝ) + 1) ^ (R + 1) * 2 ^ (R + 1 + D) * E with hY
  have hY0 : 0 ≤ Y := by positivity
  have hD0 : (0 : ℝ) ≤ D := D.cast_nonneg
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  -- monotonicity helpers
  have hpowN : ∀ i j : ℕ, i ≤ j → N ^ i ≤ (N + 1) ^ j := fun i j hij =>
    (pow_le_pow_left₀ hN.le (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hij)
  have hpowN1 : ∀ i j : ℕ, i ≤ j → (N + 1) ^ i ≤ (N + 1) ^ j := fun i j hij =>
    pow_le_pow_right₀ (by linarith) hij
  have hpowD : ∀ i j : ℕ, i ≤ j → (D : ℝ) ^ i ≤ ((D : ℝ) + 1) ^ j := fun i j hij =>
    (pow_le_pow_left₀ hD0 (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hij)
  have hpow2 : ∀ i j : ℕ, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun i j hij =>
    pow_le_pow_right₀ (by norm_num) hij
  -- an `ε`-type term with at most `R+1` steps is at most `Y`
  have hεterm : ∀ r : ℕ, r ≤ R + 1 →
      N ^ r * ((D : ℝ) ^ r * (2 ^ (r + D) * ((N + 1) ^ (r + 1) * E))) ≤ Y := by
    intro r hr
    have h1 : N ^ r * (N + 1) ^ (r + 1) ≤ (N + 1) ^ (2 * R + 3) := by
      calc N ^ r * (N + 1) ^ (r + 1) ≤ (N + 1) ^ r * (N + 1) ^ (r + 1) := by
            gcongr; linarith
        _ = (N + 1) ^ (r + (r + 1)) := by ring
        _ ≤ _ := hpowN1 _ _ (by omega)
    have h2 := hpowD r (R + 1) hr
    have h3 := hpow2 (r + D) (R + 1 + D) (by omega)
    calc N ^ r * ((D : ℝ) ^ r * (2 ^ (r + D) * ((N + 1) ^ (r + 1) * E)))
        = (N ^ r * (N + 1) ^ (r + 1)) * (D : ℝ) ^ r * 2 ^ (r + D) * E := by ring
      _ ≤ (N + 1) ^ (2 * R + 3) * ((D : ℝ) + 1) ^ (R + 1) * 2 ^ (R + 1 + D) * E := by gcongr
  unfold errRaw errAv epsA
  rw [← hNdef, ← hE]
  -- the top term
  have hT1 : (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D)
      * (1 / N ^ (R + 1) + (N + 1) ^ (R + 1 + 1) * E)))
      ≤ 2 ^ D * (2 * (D : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ) + Y := by
    have hc := choose_le_div b (R + 1) n hb
    have hc' := choose_le_pow' b (R + 1) n hb
    rw [← hNdef] at hc hc'
    have hf : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have ha : (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * (1 / N ^ (R + 1))))
        ≤ 2 ^ D * (2 * (D : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ) := by
      calc _ ≤ N ^ (R + 1) / ((R + 1).factorial : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D)
              * (1 / N ^ (R + 1)))) := by gcongr
        _ = _ := by rw [mul_pow, pow_add]; field_simp; ring
    have hb' : (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * ((N + 1) ^ (R + 1 + 1) * E)))
        ≤ Y := by
      calc _ ≤ N ^ (R + 1) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * ((N + 1) ^ (R + 1 + 1) * E))) := by
            gcongr
        _ ≤ Y := hεterm (R + 1) le_rfl
    have : (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D)
        * (1 / N ^ (R + 1) + (N + 1) ^ (R + 1 + 1) * E)))
        = (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * (1 / N ^ (R + 1))))
          + (b.choose (R + 1) : ℝ) * ((D : ℝ) ^ (R + 1) * (2 ^ (R + 1 + D) * ((N + 1) ^ (R + 1 + 1) * E))) := by
      ring
    linarith
  have hT3 : (b.choose (R + 1) : ℝ) * ((D : ℝ) / N) ^ (R + 1)
      ≤ (D : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ) := by
    have hc := choose_le_div b (R + 1) n hb
    rw [← hNdef] at hc
    calc _ ≤ N ^ (R + 1) / ((R + 1).factorial : ℝ) * ((D : ℝ) / N) ^ (R + 1) := by gcongr
      _ = _ := by rw [div_pow]; field_simp
  -- the middle terms
  have hmid : ∀ r ∈ range (R + 1),
      (b.choose r : ℝ) * ((D : ℝ) ^ r * ((N + 1) ^ (r + 1) * E))
        + ((r * M * b.choose (r - 1) : ℕ) : ℝ)
          * ((D : ℝ) ^ r * (2 ^ (r + D) * (1 / N ^ r + (N + 1) ^ (r + 1) * E) + 1 / N ^ r))
      ≤ (1 + R * M) * Y + (M : ℝ) / N * ((r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r / ((r - 1).factorial : ℝ)) := by
    intro r hr
    have hrR : r ≤ R := by simpa [Nat.lt_succ_iff] using hr
    have hA : (b.choose r : ℝ) * ((D : ℝ) ^ r * ((N + 1) ^ (r + 1) * E)) ≤ Y := by
      have hc' := choose_le_pow' b r n hb
      rw [← hNdef] at hc'
      calc _ ≤ N ^ r * ((D : ℝ) ^ r * (2 ^ (r + D) * ((N + 1) ^ (r + 1) * E))) := by
            have : (D : ℝ) ^ r * ((N + 1) ^ (r + 1) * E) ≤ (D : ℝ) ^ r * (2 ^ (r + D) * ((N + 1) ^ (r + 1) * E)) := by
              have h1 : (1 : ℝ) ≤ 2 ^ (r + D) := one_le_pow₀ (by norm_num)
              have h2 : 0 ≤ (D : ℝ) ^ r * ((N + 1) ^ (r + 1) * E) := by positivity
              nlinarith
            exact mul_le_mul hc' this (by positivity) (by positivity)
        _ ≤ Y := hεterm r (by omega)
    rcases Nat.eq_zero_or_pos r with h0 | hrpos
    · subst h0
      simp only [zero_mul, Nat.cast_zero, zero_add, CharP.cast_eq_zero, zero_div, mul_zero, add_zero]
      have : Y ≤ (1 + R * M) * Y := by nlinarith [mul_nonneg (R.cast_nonneg : (0 : ℝ) ≤ R) hM0]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, zero_add] at hA ⊢
      linarith
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hc := choose_le_div b s n hb
      have hc' := choose_le_pow' b s n hb
      rw [← hNdef] at hc hc'
      have hf : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      push_cast
      have hB1 : ((s : ℝ) + 1) * M * (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * (1 / N ^ (s + 1)) + 1 / N ^ (s + 1)))
          ≤ (M : ℝ) / N * (((s : ℝ) + 1) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ (s + 1) / (s.factorial : ℝ)) := by
        have h2 : (D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * (1 / N ^ (s + 1)) + 1 / N ^ (s + 1))
            ≤ (D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D + 1) * (1 / N ^ (s + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (1 : ℝ) ≤ 2 ^ (s + 1 + D) := one_le_pow₀ (by norm_num)
          rw [pow_succ (2 : ℝ) (s + 1 + D)]
          have h0 : (0 : ℝ) ≤ 1 / N ^ (s + 1) := by positivity
          nlinarith
        calc _ ≤ ((s : ℝ) + 1) * M * (N ^ s / (s.factorial : ℝ))
              * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D + 1) * (1 / N ^ (s + 1)))) := by
              apply mul_le_mul _ h2 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hc (by positivity)
          _ = _ := by rw [mul_pow, pow_succ N, pow_add, pow_add]; field_simp; ring
      have hB2 : ((s : ℝ) + 1) * M * (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * ((N + 1) ^ (s + 1 + 1) * E)))
          ≤ R * M * Y := by
        have h1 : (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * ((N + 1) ^ (s + 1 + 1) * E)))
            ≤ Y := by
          calc _ ≤ N ^ (s + 1) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * ((N + 1) ^ (s + 1 + 1) * E))) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact hc'.trans (by
                  have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hn
                  calc N ^ s ≤ N ^ s * N := le_mul_of_one_le_right (by positivity) this
                    _ = N ^ (s + 1) := (pow_succ _ _).symm)
            _ ≤ Y := hεterm (s + 1) (by omega)
        have h2 : ((s : ℝ) + 1) ≤ R := by exact_mod_cast hrR
        calc _ = (((s : ℝ) + 1) * M) * ((b.choose s : ℝ) * ((D : ℝ) ^ (s + 1)
              * (2 ^ (s + 1 + D) * ((N + 1) ^ (s + 1 + 1) * E)))) := by ring
          _ ≤ ((R : ℝ) * M) * Y := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 hM0) h1 (by positivity) (by positivity)
          _ = R * M * Y := by ring
      have hsplit : ((s : ℝ) + 1) * M * (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1)
          * (2 ^ (s + 1 + D) * (1 / N ^ (s + 1) + (N + 1) ^ (s + 1 + 1) * E) + 1 / N ^ (s + 1)))
          = ((s : ℝ) + 1) * M * (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D) * (1 / N ^ (s + 1))
              + 1 / N ^ (s + 1)))
            + ((s : ℝ) + 1) * M * (b.choose s : ℝ) * ((D : ℝ) ^ (s + 1) * (2 ^ (s + 1 + D)
              * ((N + 1) ^ (s + 1 + 1) * E))) := by ring
      have hA' := hA
      linarith [hsplit, hB1, hB2, hA']
  have hsum := sum_le_sum hmid
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  have hcoef : ((R + 1 : ℕ) : ℝ) * ((1 + R * M) * Y) + Y ≤ ((R : ℝ) + 2) ^ 2 * (1 + M) * Y := by
    push_cast
    have hR0 : (0 : ℝ) ≤ R := R.cast_nonneg
    have : ((R : ℝ) + 1) * (1 + R * M) + 1 ≤ ((R : ℝ) + 2) ^ 2 * (1 + M) := by nlinarith
    nlinarith
  have hfin : (2 ^ D * (2 * (D : ℝ)) ^ (R + 1) + (D : ℝ) ^ (R + 1)) / ((R + 1).factorial : ℝ)
      = 2 ^ D * (2 * (D : ℝ)) ^ (R + 1) / ((R + 1).factorial : ℝ)
        + (D : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ) := by rw [add_div]
  rw [hfin, ← hY, sum_add_distrib]
  linarith [hT1, hT3, hsum, hcoef]

end F4

section F5

/-- The separation parameter `M = ⌈4(2R+5) log(n+1)⌉ + 2`. -/
noncomputable def Mpar (R n : ℕ) : ℕ := ⌈4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1)⌉₊ + 2

theorem Mpar_ge (R n : ℕ) : 4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1) ≤ Mpar R n := by
  unfold Mpar
  push_cast
  linarith [Nat.le_ceil (4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1))]

theorem Mpar_le (R n : ℕ) : (Mpar R n : ℝ) ≤ 4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1) + 3 := by
  unfold Mpar
  have h0 : 0 ≤ 4 * (2 * (R : ℝ) + 5) * Real.log ((n : ℝ) + 1) := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    positivity
  push_cast
  linarith [Nat.ceil_lt_add_one h0]

theorem exp_Mpar (R n : ℕ) :
    Real.exp (-((Mpar R n : ℝ) / 4)) ≤ 1 / ((n : ℝ) + 1) ^ (2 * R + 5) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : Real.exp (-((Mpar R n : ℝ) / 4)) ≤ Real.exp (-(((2 * R + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have := Mpar_ge R n
    push_cast
    linarith
  have h2 : Real.exp (-(((2 * R + 5 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1)))
      = 1 / ((n : ℝ) + 1) ^ (2 * R + 5) := by
    rw [← Real.log_pow, Real.exp_neg, Real.exp_log (by positivity), one_div]
  exact h1.trans h2.le

noncomputable def cA1 (R D : ℕ) : ℝ :=
  (2 ^ D * (2 * (D : ℝ)) ^ (R + 1) + (D : ℝ) ^ (R + 1)) / ((R + 1).factorial : ℝ)

noncomputable def cA2 (R D : ℕ) : ℝ :=
  ∑ r ∈ range (R + 1), (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r / ((r - 1).factorial : ℝ)
    + ((R : ℝ) + 2) ^ 2 * ((D : ℝ) + 1) ^ (R + 1) * 2 ^ (R + 1 + D)

theorem cA2_nonneg (R D : ℕ) : 0 ≤ cA2 R D := by
  unfold cA2
  apply add_nonneg _ (by positivity)
  exact sum_nonneg (fun r _ => by positivity)

theorem errAv_Mpar (n D R : ℕ) (hn : 0 < n) :
    errAv n D R (Mpar R n) ≤ cA1 R D + cA2 R D * ((Mpar R n : ℝ) + 1) / n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hE := exp_Mpar R n
  set M := Mpar R n
  set E := Real.exp (-((M : ℝ) / 4))
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold errAv cA1 cA2
  set c2 := ∑ r ∈ range (R + 1), (r : ℝ) * 2 ^ (D + 1) * (2 * (D : ℝ)) ^ r / ((r - 1).factorial : ℝ)
  set c3 := ((R : ℝ) + 2) ^ 2 * ((D : ℝ) + 1) ^ (R + 1) * 2 ^ (R + 1 + D)
  have hc2 : 0 ≤ c2 := sum_nonneg (fun r _ => by positivity)
  have hc3 : 0 ≤ c3 := by positivity
  have h1 : (M : ℝ) / n * c2 ≤ c2 * ((M : ℝ) + 1) / n := by
    rw [div_mul_eq_mul_div, mul_comm]
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  have h2 : ((R : ℝ) + 2) ^ 2 * (1 + M) * (((n : ℝ) + 1) ^ (2 * R + 3) * ((D : ℝ) + 1) ^ (R + 1)
      * 2 ^ (R + 1 + D) * E) ≤ c3 * ((M : ℝ) + 1) / n := by
    have hE' : ((n : ℝ) + 1) ^ (2 * R + 3) * E ≤ 1 / n := by
      calc ((n : ℝ) + 1) ^ (2 * R + 3) * E ≤ ((n : ℝ) + 1) ^ (2 * R + 3) * (1 / ((n : ℝ) + 1) ^ (2 * R + 5)) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ = 1 / ((n : ℝ) + 1) ^ 2 := by
            field_simp; ring
        _ ≤ 1 / n := by
            apply one_div_le_one_div_of_le hN
            nlinarith
    calc _ = c3 * (1 + M) * (((n : ℝ) + 1) ^ (2 * R + 3) * E) := by simp only [c3]; ring
      _ ≤ c3 * (1 + M) * (1 / n) := mul_le_mul_of_nonneg_left hE' (by positivity)
      _ = _ := by ring
  have : (c2 + c3) * ((M : ℝ) + 1) / n = c2 * ((M : ℝ) + 1) / n + c3 * ((M : ℝ) + 1) / n := by ring
  rw [this]
  linarith

/-- **Avoidance (explicit, uniform in `β`).** With `x = D/n`, the probability that no time
before `β` hits one of the `D` marked points is `(1-x)^β` up to `c₁(R) + c₂(R) · O(log n)/n`. -/
theorem avoid_explicit {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (e : Fin n ≃ G) (β : Fin n) {D : ℕ} (J : Fin D → Fin n)
    (hJ : Function.Injective J) (hJβ : ∀ d, β < J d) (R : ℕ)
    (hfree : Mpar R n + D + β.val + 1 ≤ n) (hsmall : 4 * ((R + 1 + D) * Mpar R n) ≤ n) :
    |((univ.filter (fun σ : Fin n ≃ G => hitSet β J σ = ∅)).card : ℝ) / Fintype.card (Fin n ≃ G)
        - (1 - (D : ℝ) / n) ^ β.val|
      ≤ cA1 R D + cA2 R D * ((Mpar R n : ℝ) + 1) / n := by
  have hM2 : 2 ≤ Mpar R n := by unfold Mpar; omega
  have hn : 0 < n := by omega
  exact (avoid_raw e β J hJ hJβ R (Mpar R n) hM2 hfree hsmall).trans
    ((errRaw_le n β.val D R (Mpar R n) hn (by omega)).trans (errAv_Mpar n D R hn))

end F5

end CLT
end LevConjecture

#print axioms LevConjecture.CLT.avoid_explicit
