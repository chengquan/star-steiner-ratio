/-
VCellB.lean: the run over many cells is sound
-/
import VCellA

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

lemma nU_ok {a s eU : ℕ} (h : exp (-((a : ℝ) / CM)) * CM ≤ eU) : exp (-(((a + s : ℕ) : ℝ) / CM)) * CM ≤ nU s eU := by
  have hC := CM_pos
  have e : exp (-(((a + s : ℕ) : ℝ) / CM)) = exp (-((a : ℝ) / CM)) * exp (-((s : ℝ) / CM)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have hs0 : (0 : ℝ) ≤ (s : ℝ) / CM := by positivity
  rw [e]; unfold nU; split_ifs with h1
  · rw [Nat.ble_eq] at h1
    have g1 : exp (-((s : ℝ) / CM)) * CM ≤ ((CM - s + s * s / (2 * CM) + 1 : ℕ) : ℝ) := by
      have g2 : ((s * s : ℕ) : ℝ) / ((2 * CM : ℕ) : ℝ) ≤ ((s * s / (2 * CM) + 1 : ℕ) : ℝ) := by
        have hB : 0 < 2 * CM := by unfold CM; norm_num
        rw [div_le_iff₀ (by exact_mod_cast hB)]
        exact_mod_cast (Nat.lt_div_mul_add (a := s * s) hB).le.trans (le_of_eq (by ring))
      have g3 : exp (-((s : ℝ) / CM)) ≤ 1 - (s : ℝ) / CM + ((s : ℝ) / CM) ^ 2 / 2 := by
        generalize (s : ℝ) / CM = x at hs0
        rw [Real.exp_neg, inv_le_comm₀ (exp_pos x) (by nlinarith [sq_nonneg (x - 1)])]
        refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hs0)
        rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
        nlinarith [sq_nonneg (x ^ 2)]
      have g4 := mul_le_mul_of_nonneg_right g3 hC.le
      have g5 : (1 - (s : ℝ) / CM + ((s : ℝ) / CM) ^ 2 / 2) * CM = CM - s + (s : ℝ) * s / (2 * CM) := by field_simp; ring
      push_cast [Nat.cast_sub h1] at g2 ⊢; linarith
    have hB : 0 < CM := by unfold CM; norm_num
    set Y := CM - s + s * s / (2 * CM) + 1
    have g6 : ((eU * Y : ℕ) : ℝ) / CM ≤ ((eU * Y / CM + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hC]
      exact_mod_cast (Nat.lt_div_mul_add (a := eU * Y) hB).le.trans (le_of_eq (by ring))
    refine le_trans ?_ g6
    rw [le_div_iff₀ hC, Nat.cast_mul]
    exact (le_of_eq (by ring)).trans (mul_le_mul h g1 (by positivity) (Nat.cast_nonneg eU))
  · refine le_trans ?_ h
    have : exp (-((s : ℝ) / CM)) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have := mul_le_mul_of_nonneg_left this (mul_pos (exp_pos (-((a : ℝ) / CM))) hC).le
    linarith
lemma nL_ok {a s eL : ℕ} (h : (eL : ℝ) ≤ exp (-((a : ℝ) / CM)) * CM) : (nL s eL : ℝ) ≤ exp (-(((a + s : ℕ) : ℝ) / CM)) * CM := by
  have hC := CM_pos
  have e : exp (-(((a + s : ℕ) : ℝ) / CM)) = exp (-((a : ℝ) / CM)) * exp (-((s : ℝ) / CM)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have g1 : ((CM - s : ℕ) : ℝ) ≤ exp (-((s : ℝ) / CM)) * CM := by
    rcases le_total s CM with h1 | h1
    · have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((s : ℝ) / CM))) hC.le
      have g5 : (-((s : ℝ) / CM) + 1) * CM = CM - s := by field_simp; ring
      rw [Nat.cast_sub h1]; linarith
    · rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero]; positivity
  rw [e]; unfold nL
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ hC, Nat.cast_mul]
  exact (mul_le_mul h g1 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma runC_cov {d : CD} (hok : okD d = true) : ∀ {f : ℕ} {x y : ℕ × ℕ × ℕ}, StC x → runC d f x = y → 0 < y.1 →
    CovC d x.1 y.1 ∧ StC y
  | 0, x, y, hs, h, _ => by
    have : x = y := h
    subst this
    exact ⟨fun w _ h1 h2 => absurd h2 (not_lt.2 h1), hs⟩
  | f + 1, (a, eU, eL), y, hs, h, hy => by
    rw [runC] at h
    split_ifs at h with h1
    · have hL := nL_ok (s := a / d.dv + d.s0) hs.2
      have hU := nU_ok (s := a / d.dv + d.s0) hs.1
      have c1 := cellC_ok hok h1 hs.1 hL
      have c2 := runC_cov hok (x := (_, _, _)) ⟨hU, hL⟩ h hy
      exact ⟨c1.trans c2.1, c2.2⟩
    · rw [← h] at hy; exact absurd hy (lt_irrefl 0)
lemma st0 (d : CD) : StC (0, 1000000000000, 1000000000000) := by
  constructor <;> simp [CM]

end Hub

#print axioms Hub.runC_cov
