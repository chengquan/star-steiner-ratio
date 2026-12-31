/-
SumC.lean: the loop invariant
-/
import SumB

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-! ### the invariant -/
structure Inv (L : List (ℕ × ℕ)) (W : Fin 4) (s : SS5) : Prop where
  k1 : 1 ≤ s.k
  ps : PsOk s.k L s.ps
  a1 : ∑ i ∈ range (s.k - 1), FF L (i + 1) ^ 2 * Vk W (i + 1) ≤ (s.a1 : ℝ) / 10 ^ 12
  a2 : ∑ i ∈ range (s.k - 1), FF L (i + 1) * lk W (i + 1) ≤ (s.a2 : ℝ) / 10 ^ 18
  a3 : ∀ i ∈ range (s.k - 1), FF L (i + 1) * Vk W (i + 1) ≤ (s.a3 : ℝ) / 10 ^ 21
  a4 : ∑ i ∈ range (s.k - 1), FF L (i + 1) * lk W (i + 1) ^ 2 ≤ (s.a4 : ℝ) / 10 ^ 18

lemma adv_ok {L : List (ℕ × ℕ)} {W : Fin 4} {s : SS5} (h : Inv L W s) {x V l : ℕ}
    (hV : Vk W s.k ≤ (V : ℝ) / 1000) (hl : lk W s.k ≤ (l : ℝ) / 10 ^ 15) : Inv L W (adv L s x V l) := by
  obtain ⟨k1, ps, a1, a2, a3, a4⟩ := h
  obtain ⟨f0, f1⟩ := FF_le ps
  set f := fI L s.ps / 10 ^ 9 + 1 with hf
  have hff : FF L s.k ≤ (f : ℝ) / 10 ^ 18 := by
    refine f1.trans ?_
    have := nat_div_up (fI L s.ps) (10 ^ 9) (by norm_num)
    rw [← hf, Nat.cast_pow, Nat.cast_ofNat] at this
    calc (fI L s.ps : ℝ) / 10 ^ 27 = (fI L s.ps : ℝ) / 10 ^ 9 / 10 ^ 18 := by rw [div_div]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right this (by norm_num)
  have hV0 := Vk_nonneg tkPos W s.k
  have hl0 := lk_nonneg W s.k
  have hk : s.k + 1 - 1 = (s.k - 1) + 1 := by omega
  have hk2 : s.k - 1 + 1 = s.k := by omega
  have hfn : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have m1 : FF L s.k * Vk W s.k ≤ ((f * V : ℕ) : ℝ) / 10 ^ 21 := by
    refine (mul_le_mul hff hV hV0 (by positivity)).trans (le_of_eq ?_); push_cast; ring
  refine ⟨by show 1 ≤ s.k + 1; omega, pU_ok ps, ?_, ?_, ?_, ?_⟩
  · show ∑ i ∈ range (s.k + 1 - 1), _ ≤ ((s.a1 + f * f * V / 10 ^ 27 + 1 : ℕ) : ℝ) / 10 ^ 12
    rw [hk, sum_range_succ, hk2, add_assoc s.a1, Nat.cast_add, add_div]
    refine add_le_add a1 ?_
    have c := nat_div_up (f * f * V) (10 ^ 27) (by norm_num)
    refine le_trans ?_ (div_le_div_of_nonneg_right c (by norm_num))
    refine (mul_le_mul (pow_le_pow_left₀ f0 hff 2) hV hV0 (by positivity)).trans (le_of_eq ?_)
    push_cast; ring
  · show ∑ i ∈ range (s.k + 1 - 1), _ ≤ ((s.a2 + f * l / 10 ^ 15 + 1 : ℕ) : ℝ) / 10 ^ 18
    rw [hk, sum_range_succ, hk2, add_assoc s.a2, Nat.cast_add, add_div]
    refine add_le_add a2 ?_
    have c := nat_div_up (f * l) (10 ^ 15) (by norm_num)
    refine le_trans ?_ (div_le_div_of_nonneg_right c (by norm_num))
    refine (mul_le_mul hff hl hl0 (by positivity)).trans (le_of_eq ?_)
    push_cast; ring
  · show ∀ i ∈ range (s.k + 1 - 1), _ ≤ ((max s.a3 (f * V) : ℕ) : ℝ) / 10 ^ 21
    intro i hi
    rw [hk, mem_range, Nat.lt_succ_iff_lt_or_eq] at hi
    rcases hi with hi | hi
    · refine (a3 i (mem_range.2 hi)).trans ?_
      gcongr; exact le_max_left _ _
    · rw [hi, hk2]; refine m1.trans ?_
      gcongr; exact le_max_right _ _
  · show ∑ i ∈ range (s.k + 1 - 1), _ ≤ ((s.a4 + f * l * l / 10 ^ 30 + 1 : ℕ) : ℝ) / 10 ^ 18
    rw [hk, sum_range_succ, hk2, add_assoc s.a4, Nat.cast_add, add_div]
    refine add_le_add a4 ?_
    have c := nat_div_up (f * l * l) (10 ^ 30) (by norm_num)
    refine le_trans ?_ (div_le_div_of_nonneg_right c (by norm_num))
    refine (mul_le_mul hff (pow_le_pow_left₀ hl0 hl 2) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    push_cast; ring

/-- a step keeps the invariant, or gives the zero state, which stays at `k ≤ 60` with empty list -/
lemma step_ok {L : List (ℕ × ℕ)} {W : Fin 4} {e : ℕ} (hW : WinE W e) {s : SS5} (h : Inv L W s) :
    Inv L W (stepS L e s) ∨ (stepS L e s).ps = [] := by
  unfold stepS
  split_ifs with h1
  · left
    rw [Nat.ble_eq] at h1
    refine adv_ok h ((Vk_le_vb W h.k1 h1).trans (le_of_eq ?_)) (le_of_eq ?_)
    · unfold vb; push_cast; ring
    · unfold lk Asp; rw [if_pos h1]; push_cast; norm_num
  · rw [Nat.ble_eq] at h1
    simp only []
    split_ifs with h2
    · left
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      obtain ⟨⟨h3, h4⟩, h5⟩ := h2
      have := V3_le' hW (by omega) (by omega) h4 h5
      exact adv_ok h this.2 (l_le hW (by omega) this.1)
    · right; rfl
lemma pU_nil (L : List (ℕ × ℕ)) : pU L [] = [] := by cases L <;> rfl
lemma step_nil {L : List (ℕ × ℕ)} {e : ℕ} {s : SS5} (h : s.ps = []) : (stepS L e s).ps = [] := by
  unfold stepS adv; simp only []
  split_ifs <;> simp [h, pU_nil]
lemma run_nil {L : List (ℕ × ℕ)} {e : ℕ} : ∀ {f : ℕ} {s : SS5}, s.ps = [] → (runS L e f s).ps = []
  | 0, s, h => h
  | f + 1, s, h => by rw [runS]; exact run_nil (step_nil h)
lemma run_ok {L : List (ℕ × ℕ)} {W : Fin 4} {e : ℕ} (hW : WinE W e) : ∀ {f : ℕ} {s t : SS5}, Inv L W s →
    runS L e f s = t → t.ps ≠ [] → Inv L W t
  | 0, s, t, h, ht, _ => by have : s = t := ht; rwa [← this]
  | f + 1, s, t, h, ht, hn => by
    rw [runS] at ht
    rcases step_ok hW h with h1 | h1
    · exact run_ok hW h1 ht hn
    · exact absurd (ht ▸ run_nil h1) hn

end Hub

#print axioms Hub.run_ok
