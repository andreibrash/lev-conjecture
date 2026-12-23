import LevConjecture.CLT.TwoTime.Shift

/-!
# Two-time estimate, part 12: uniform upper bounds with a constant per atom

`small_block_bound_gen`: fixed (not necessarily zero) block targets have probability `≤ 2^(k+1)/n^k` for
ANY type with positive classes. Hence `prob_atoms_crude`: `P(atomSums ∈ H) ≤ |H| 2^(k+1)/n^k`. The constant
`2^(k+1)` is harmless after summing over configurations (it is absorbed by the `1/a!` of the family sums).
-/

open Finset

set_option linter.unusedSectionVars false

namespace LevConjecture
namespace CLT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}

theorem event_iff_free_gen {m k : ℕ} (g : Fin m → G) (c : Fin m → Fin (k + 1)) (p : Fin (k + 1))
    (y : Fin k → G) :
    (∀ i : Fin k, blockSum g c i.succ = y i) ↔
      (∀ i, i ≠ p → blockSum g c i = (Fin.cons (∑ x, g x - ∑ i, y i) y : Fin (k + 1) → G) i) := by
  have htot := sum_blockSum g c
  rw [Fin.sum_univ_succ] at htot
  constructor
  · intro h i _
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero]
      have : ∑ i : Fin k, blockSum g c i.succ = ∑ i, y i := Finset.sum_congr rfl (fun i _ => h i)
      rw [this] at htot
      rw [← htot]; abel
    · simp only [Fin.cons_succ]; exact h i'
  · intro h i
    by_cases hip : i.succ = p
    · have h0 : blockSum g c 0 = ∑ x, g x - ∑ i, y i := by
        have := h 0 (by rw [← hip]; exact (Fin.succ_ne_zero i).symm)
        simpa using this
      have hs : ∑ i' : Fin k, blockSum g c i'.succ = ∑ i, y i := by
        rw [h0] at htot
        have := congrArg (fun t => t - (∑ x, g x - ∑ i, y i)) htot
        simp only [add_sub_cancel_left] at this
        rw [this]; abel
      have hrest : ∀ b : Fin k, b ≠ i → blockSum g c b.succ = y b := by
        intro b hb
        have := h b.succ (by rw [← hip]; exact fun hh => hb (Fin.succ_injective _ hh))
        simpa using this
      rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i),
        Finset.sum_congr rfl (fun b hb => hrest b (Finset.ne_of_mem_erase hb))] at hs
      exact add_right_cancel hs
    · have := h i.succ (fun hh => hip hh)
      simpa using this

theorem small_block_bound_gen {n k L : ℕ}
    (e : Fin n ≃ G) (w : Fin (k + 1) → ℕ) (hw : ∑ i, w i = n) (hpos : ∀ i, 0 < w i)
    (hn : 4 * ((k + 1) * (L + 1)) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ L) (y : Fin k → G) :
    (((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = y i)).card : ℝ)
      ≤ (cnt n (k + 1) w : ℝ) * (2 ^ (k + 1) / (n : ℝ) ^ k) := by
  classical
  have ha1 : 1 ≤ (k + 1) * (L + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn4 : 4 ≤ n := by omega
  obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image (univ : Finset (Fin (k + 1))) w ⟨0, Finset.mem_univ _⟩
  have hwp : n ≤ (k + 1) * w p := by
    rw [← hw]
    calc ∑ i, w i ≤ ∑ _i : Fin (k + 1), w p := Finset.sum_le_sum (fun i _ => hpmax i (Finset.mem_univ _))
      _ = (k + 1) * w p := by simp
  have hLp : L ≤ w p := by
    by_contra hcon
    push Not at hcon
    have : (k + 1) * w p < (k + 1) * L := Nat.mul_lt_mul_of_pos_left hcon (Nat.succ_pos k)
    nlinarith
  set S := univ.filter (fun i : Fin (k + 1) => w i < L) with hSdef
  have hp : p ∉ S := by simp [hSdef]; omega
  have hpc : p ∈ Sᶜ := Finset.mem_compl.mpr hp
  set j := Sᶜ.card - 1 with hjdef
  have hj : Sᶜ.card = j + 1 := by
    have := Finset.card_pos.mpr ⟨p, hpc⟩; omega
  obtain ⟨m', hm'⟩ : ∃ m', m' = ∑ i ∈ Sᶜ, w i := ⟨_, rfl⟩
  have hsplit : ∑ i ∈ S, w i + m' = n := by rw [hm', Finset.sum_add_sum_compl, hw]
  have hScard : S.card ≤ k + 1 := by
    calc S.card ≤ (univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
      _ = k + 1 := by simp
  have hSsum : ∑ i ∈ S, w i ≤ (k + 1) * L := by
    calc ∑ i ∈ S, w i ≤ ∑ _i ∈ S, L := Finset.sum_le_sum (fun i hi => by
            simp [hSdef] at hi; omega)
      _ = S.card * L := by simp
      _ ≤ (k + 1) * L := Nat.mul_le_mul_right _ hScard
  have h4s : 4 * (n - m') ≤ n := by
    have : n - m' = ∑ i ∈ S, w i := by omega
    rw [this]; nlinarith
  have hm0 : 0 < m' := by omega
  have hs : n - m' ≤ m' := by omega
  have hM : ∀ i, i ∉ S → L ≤ w i := by
    intro i hi; simp [hSdef] at hi; exact hi
  have CB := cond_bound e w hw S p hp (fun i _ => hpos i) hj L hM m' hm' hm0 hs
    (Fin.cons (∑ x, e x - ∑ i, y i) y)
  have hcard_eq : ((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w)).filter
        (fun c => ∀ i : Fin k, blockSum e c i.succ = y i))
      = univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = w ∧
          ∀ i, i ≠ p → blockSum e c i = (Fin.cons (∑ x, e x - ∑ i, y i) y : Fin (k + 1) → G) i) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun c _ => and_congr_right (fun _ => event_iff_free_gen e c p y))
  rw [hcard_eq]
  refine le_trans CB ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- real arithmetic
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hxpos : (0 : ℝ) < n := by linarith
  have hmR : (3 : ℝ) * n ≤ 4 * m' := by
    have : 3 * n ≤ 4 * m' := by omega
    exact_mod_cast this
  have hmle : (m' : ℝ) ≤ n := by exact_mod_cast (show m' ≤ n by omega)
  have hmpos : (0 : ℝ) < m' := by exact_mod_cast hm0
  have hsub : ((n - m' : ℕ) : ℝ) = n - m' := by rw [Nat.cast_sub (by omega)]
  have hSj : S.card + j = k := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this; omega
  have hjk : j ≤ k := by omega
  -- the factor for the small classes
  have hf1 : (1 / (m' : ℝ)) ^ S.card ≤ (2 / (n : ℝ)) ^ S.card := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hmpos hxpos]; linarith
  -- the Lemma 2 error
  set B : ℝ := ((m' : ℝ) + 1) ^ (j + 1) *
      Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2) with hB
  have hexp : Real.exp (-((L : ℝ) / m' * ((m' : ℝ) - ((n - m' : ℕ) : ℝ))) / 2)
      ≤ 1 / ((n : ℝ) + 1) ^ (2 * (k + 1)) := by
    rw [hsub]
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have h1 : (L : ℝ) / 3 ≤ (L : ℝ) / m' * ((m' : ℝ) - (n - m')) / 2 := by
      have : (L : ℝ) / m' * ((m' : ℝ) - (n - m')) = L * ((2 * m' - n) / m') := by
        field_simp; ring
      rw [this]
      have h2 : (2 : ℝ) / 3 ≤ (2 * m' - n) / m' := by
        rw [le_div_iff₀ hmpos]; linarith
      nlinarith
    have hlog : 2 * (((k + 1 : ℕ) : ℝ)) * Real.log ((n : ℝ) + 1) ≤ (L : ℝ) / 3 := by
      push_cast; linarith
    rw [← exp_neg_nat_mul_log (2 * (k + 1)) (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply Real.exp_le_exp.mpr
    push_cast at hlog ⊢
    linarith
  have hB1 : B ≤ 1 / (n : ℝ) ^ j := by
    have hA : ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (k + 1) := by
      calc ((m' : ℝ) + 1) ^ (j + 1) ≤ ((n : ℝ) + 1) ^ (j + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc B ≤ ((n : ℝ) + 1) ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (2 * (k + 1))) := by
          rw [hB]; exact mul_le_mul hA hexp (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) + 1) ^ (k + 1) := by
          have hne : ((n : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
          rw [show ((n : ℝ) + 1) ^ (2 * (k + 1)) = ((n : ℝ) + 1) ^ (k + 1) * ((n : ℝ) + 1) ^ (k + 1) by
            rw [← pow_add]; ring_nf]
          field_simp
      _ ≤ 1 / (n : ℝ) ^ j := by
          apply one_div_le_one_div_of_le (by positivity)
          calc (n : ℝ) ^ j ≤ (n : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ ((n : ℝ) + 1) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hsum2 : 1 / (n : ℝ) ^ j + B ≤ 2 / (n : ℝ) ^ j := by
    have : (2 : ℝ) / (n : ℝ) ^ j = 1 / (n : ℝ) ^ j + 1 / (n : ℝ) ^ j := by ring
    rw [this]; linarith
  calc (1 / (m' : ℝ)) ^ S.card * (1 / (n : ℝ) ^ j + B)
      ≤ (2 / (n : ℝ)) ^ S.card * (2 / (n : ℝ) ^ j) :=
        mul_le_mul hf1 hsum2 (by positivity) (by positivity)
    _ = 2 ^ (S.card + 1) / (n : ℝ) ^ k := by
        have hk : (n : ℝ) ^ k = (n : ℝ) ^ S.card * (n : ℝ) ^ j := by rw [← pow_add, hSj]
        rw [hk, div_pow, pow_succ]; ring
    _ ≤ 2 ^ (k + 1) / (n : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)


/-- **Crude atom-event bound**: `P(atomSums ∈ H) ≤ |H| · 2^(k+1) / n^k` when all classes are nonempty. -/
theorem prob_atoms_crude (e : Fin n ≃ G) {k Lp : ℕ} (L : Fin n → Fin (k + 1))
    (hpos : ∀ i, 0 < typeOf L i)
    (hn : 4 * ((k + 1) * (Lp + 1)) ≤ n) (hL : 6 * ((k : ℝ) + 1) * Real.log (n + 1) ≤ Lp)
    (H : Finset (Fin k → G)) :
    ((univ.filter (fun σ : Fin n ≃ G => atomSums L σ ∈ H)).card : ℝ) / Fintype.card (Fin n ≃ G)
      ≤ H.card * (2 ^ (k + 1) / (n : ℝ) ^ k) := by
  rw [prob_atoms_eq e L H]
  have hcnt : (0 : ℝ) < cnt n (k + 1) (typeOf L) := by
    have : 0 < cnt n (k + 1) (typeOf L) := Finset.card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    exact_mod_cast this
  rw [div_le_iff₀ hcnt]
  have hsub : univ.filter (fun c : Fin n → Fin (k + 1) =>
      typeOf c = typeOf L ∧ (fun i : Fin k => blockSum e c i.succ) ∈ H)
      ⊆ H.biUnion (fun y => (univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf L)).filter
          (fun c => ∀ i : Fin k, blockSum e c i.succ = y i)) := by
    intro c hc
    rw [mem_filter] at hc
    rw [mem_biUnion]
    exact ⟨_, hc.2.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc.2.1⟩, fun i => rfl⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := H) (t := fun y => (univ.filter (fun c : Fin n → Fin (k + 1) =>
      typeOf c = typeOf L)).filter (fun c => ∀ i : Fin k, blockSum e c i.succ = y i))
  have h3 : ∀ y ∈ H, ((((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf L)).filter
      (fun c => ∀ i : Fin k, blockSum e c i.succ = y i)).card : ℕ) : ℝ)
      ≤ (cnt n (k + 1) (typeOf L) : ℝ) * (2 ^ (k + 1) / (n : ℝ) ^ k) :=
    fun y _ => small_block_bound_gen e (typeOf L) (typeOf_sum L) hpos hn hL y
  calc (((univ.filter (fun c : Fin n → Fin (k + 1) =>
        typeOf c = typeOf L ∧ (fun i : Fin k => blockSum e c i.succ) ∈ H)).card : ℕ) : ℝ)
      ≤ ∑ y ∈ H, ((((univ.filter (fun c : Fin n → Fin (k + 1) => typeOf c = typeOf L)).filter
          (fun c => ∀ i : Fin k, blockSum e c i.succ = y i)).card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ _y ∈ H, (cnt n (k + 1) (typeOf L) : ℝ) * (2 ^ (k + 1) / (n : ℝ) ^ k) := sum_le_sum h3
    _ = H.card * (2 ^ (k + 1) / (n : ℝ) ^ k) * cnt n (k + 1) (typeOf L) := by
        rw [sum_const, nsmul_eq_mul]; ring

end CLT
end LevConjecture
