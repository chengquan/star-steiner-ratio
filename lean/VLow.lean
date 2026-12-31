/-
VLow.lean: the bound `V_int` for `V_k`, `k ≥ 6`, from VLowA.lean.
-/
import VLowA

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

/-! ### `V_k` -/
noncomputable def Pi1 (k m : ℕ) : ℝ := MR m ((k : ℝ) - 29 / 10) 1 * MR m ((k : ℝ) + 19 / 10) 1
noncomputable def Sg (k m : ℕ) : ℝ := SR m ((k : ℝ) - 29 / 10) + SR m ((k : ℝ) + 19 / 10)
noncomputable def tauR (k m : ℕ) : ℝ := (Sg k m + 65 / 100 * akR (((k : ℝ) - 29 / 10) / 2) ^ 2) / 4

lemma T_low4 {k : ℕ} (hk : 6 ≤ k) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    16 ≤ Tk k w ^ 4 * (Pi1 k m * exp (4 * tauR k m * w ^ 2 - Sg k m)) := by
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 0 < w / 2 := by linarith
  set x := ((k : ℝ) - 29 / 10) / 2 with hx
  have hx1 : 1.55 ≤ x := by rw [hx]; norm_num; linarith
  have ex : ((k : ℝ) - 1 / 2 - 2.4) / 2 = x := by rw [hx]; norm_num; ring
  set x' := ((k : ℝ) + 19 / 10) / 2 with hx'
  have ex' : ((k : ℝ) - 1 / 2 + 2.4) / 2 = x' := by rw [hx']; norm_num; ring
  have hA0 := AA_nonneg hy x; have hA1 := AA_le_077 hy hx1
  have hpi := Real.pi_gt_three
  have hr := re_Sz_mul hy (by linarith : -1 < x) (x' := x') (by rw [hx, hx']; linarith)
    (by rw [hx, hx']; linarith) (by rw [hx, hx']; linarith) (by linarith : AA (w / 2) x ≤ π)
  have i1 : (z1 k 2.4 w).im ≠ 0 := hy.ne'
  have i2 : (z2 k 2.4 w).im ≠ 0 := by show -(w / 2) ≠ 0; linarith
  have hT : Tk k w = 1 / π * (Sz ⟨x, w / 2⟩ * Sz ⟨x', -(w / 2)⟩).re := by
    rw [Tk_eq_TT, TT_eq (by omega) (NP_of_im i1) (NP_of_im i2)]; unfold z1 z2; rw [ex, ex']
  have hc := cos_exp hA0 hA1
  have hAy : AA (w / 2) x ^ 2 ≤ akR x ^ 2 * w ^ 2 / 4 := by
    have := pow_le_pow_left₀ hA0 (AA_le_y hy (by linarith : 0 < x)) 2
    calc _ ≤ _ := this
      _ = _ := by ring
  have hc2 : exp (-(0.65 * (akR x ^ 2 * w ^ 2 / 4))) ≤ cos (AA (w / 2) x) := le_trans (exp_le_exp.2 (by linarith)) hc
  have s1 := sz_low m (x := x) (y := w / 2) (by linarith)
  have s2 := sz_low m (x := x') (y := -(w / 2)) (by rw [hx']; linarith)
  rw [show 4 * (w / 2) ^ 2 = w ^ 2 by ring] at s1
  rw [show 4 * (-(w / 2)) ^ 2 = w ^ 2 by ring] at s2
  have t1 : 2 * x = (k : ℝ) - 29 / 10 := by rw [hx]; ring
  have t2 : 2 * x' = (k : ℝ) + 19 / 10 := by rw [hx']; ring
  rw [t1] at s1; rw [t2] at s2
  have m1 := MR_exp m (by linarith : 0 < (k : ℝ) - 29 / 10) (sq_nonneg w)
  have m2 := MR_exp m (by linarith : 0 < (k : ℝ) + 19 / 10) (sq_nonneg w)
  set a := ‖Sz ⟨x, w / 2⟩‖
  set b := ‖Sz ⟨x', -(w / 2)⟩‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  set E := exp (-(0.65 * (akR x ^ 2 * w ^ 2 / 4))) with hE
  have hE0 : 0 < E := exp_pos _
  have h1 : E * (a * b) ≤ π * Tk k w := by
    have e : π * Tk k w = (Sz ⟨x, w / 2⟩ * Sz ⟨x', -(w / 2)⟩).re := by
      rw [hT, ← mul_assoc, mul_one_div_cancel Real.pi_pos.ne', one_mul]
    rw [e]
    exact (mul_le_mul_of_nonneg_right hc2 (by positivity)).trans hr
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  have s1' := s1.trans (mul_le_mul_of_nonneg_left m1 (by positivity))
  have s2' := s2.trans (mul_le_mul_of_nonneg_left m2 (by positivity))
  have h3 := mul_le_mul s1' s2' (by positivity) (by
    exact mul_nonneg (by positivity) (mul_nonneg (MR_pos m (by linarith) zero_le_one).le (exp_pos _).le))
  set F := exp ((w ^ 2 - 1) * SR m ((k : ℝ) - 29 / 10)) with hF
  set G := exp ((w ^ 2 - 1) * SR m ((k : ℝ) + 19 / 10)) with hG
  have hP : 0 < Pi1 k m := mul_pos (MR_pos m (by linarith) zero_le_one) (MR_pos m (by linarith) zero_le_one)
  have h4 : π ^ 4 * 16 ≤ (a * b) ^ 4 * (Pi1 k m * (F * G)) := by
    unfold Pi1; refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring
  have e1 : exp (4 * tauR k m * w ^ 2 - Sg k m) * E ^ 4 = F * G := by
    rw [hE, hF, hG, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1
    unfold tauR Sg; rw [← hx]; push_cast; ring
  have h5 : (E * (a * b)) ^ 4 * (Pi1 k m * exp (4 * tauR k m * w ^ 2 - Sg k m))
      = (a * b) ^ 4 * (Pi1 k m * (F * G)) := by rw [← e1]; ring
  have h6 := mul_le_mul_of_nonneg_right h2 (mul_pos hP (exp_pos (4 * tauR k m * w ^ 2 - Sg k m))).le
  rw [h5] at h6
  have h7 : π ^ 4 * 16 ≤ π ^ 4 * (Tk k w ^ 4 * (Pi1 k m * exp (4 * tauR k m * w ^ 2 - Sg k m))) := by
    refine h4.trans (h6.trans (le_of_eq ?_)); ring
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- the bound for the integral -/
lemma V_int {k : ℕ} (hk : 6 ≤ k) (m : ℕ) {v : ℝ} (hv : 0 ≤ v) (hS : 0 ≤ Sg k m) (hτ : tauR k m < 1 / 2)
    (h : Pi1 k m / 256 * 3.141593 ^ 2 ≤ v ^ 4 * ((1 / 2 - tauR k m) ^ 2
      * (1 + Sg k m + Sg k m ^ 2 / 2 + Sg k m ^ 3 / 6))) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) / Tk k x ≤ v := by
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < Pi1 k m := mul_pos (MR_pos m (by linarith) zero_le_one) (MR_pos m (by linarith) zero_le_one)
  set S := Sg k m
  set τ := tauR k m
  set K := √√(Pi1 k m / 16 * exp (-S)) with hK
  have hK4 : K ^ 4 = Pi1 k m / 16 * exp (-S) := by
    rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, hK, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hb : 0 < 1 / 2 - τ := by linarith
  have pt : ∀ x ∈ Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) / Tk k x ≤ K * exp (-(1 / 2 - τ) * x ^ 2) := by
    intro x hx
    have hT : 0 < Tk k x := by rw [Tk_eq_TT]; exact TT_pos (by omega) hx
    have h1 := T_low4 hk m hx
    have h2 : 1 ≤ Tk k x * (K * exp (τ * x ^ 2)) := by
      refine (one_le_pow_iff_of_nonneg (n := 4) (by positivity) (by norm_num)).1 ?_
      have : (Tk k x * (K * exp (τ * x ^ 2))) ^ 4
          = Tk k x ^ 4 * (Pi1 k m * exp (4 * τ * x ^ 2 - S)) / 16 := by
        rw [mul_pow, mul_pow, hK4, ← exp_nat_mul, sub_eq_add_neg, exp_add]; push_cast
        rw [show 4 * (τ * x ^ 2) = 4 * τ * x ^ 2 by ring]; ring
      rw [this, le_div_iff₀ (by norm_num), one_mul]; exact h1
    rw [div_le_iff₀ hT]
    calc Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-x ^ 2 / 2) * (Tk k x * (K * exp (τ * x ^ 2))) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = K * (Real.exp (-x ^ 2 / 2) * exp (τ * x ^ 2)) * Tk k x := by ring
      _ = _ := by rw [← exp_add]; congr 3; ring
  have hint : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) / Tk k x
      ≤ ∫ x in Set.Ioi (0 : ℝ), K * exp (-(1 / 2 - τ) * x ^ 2) := by
    refine integral_mono_of_nonneg ?_ ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul K) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hT : 0 < Tk k x := by rw [Tk_eq_TT]; exact TT_pos (by omega) hx
      exact (div_pos (exp_pos _) hT).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using pt x hx
  refine hint.trans ?_
  rw [integral_mul_left, integral_gaussian_Ioi]
  refine (pow_le_pow_iff_left₀ (by positivity) hv (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have e : (K * (√(π / (1 / 2 - τ)) / 2)) ^ 4 = Pi1 k m / 256 * π ^ 2 * exp (-S) / (1 / 2 - τ) ^ 2 := by
    have := Real.sq_sqrt (div_pos Real.pi_pos hb).le
    rw [mul_pow, hK4, div_pow, show √(π / (1 / 2 - τ)) ^ 4 = (√(π / (1 / 2 - τ)) ^ 2) ^ 2 by ring, this]
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 := exp_neg_le4 hS
  have hpi : π ^ 2 ≤ 3.141593 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  have hQ : 0 < 1 + S + S ^ 2 / 2 + S ^ 3 / 6 := by positivity
  calc _ ≤ Pi1 k m / 256 * 3.141593 ^ 2 * (1 / (1 + S + S ^ 2 / 2 + S ^ 3 / 6)) := by gcongr
    _ ≤ _ := by
      rw [mul_one_div, div_le_iff₀ hQ]
      refine h.trans (le_of_eq ?_); ring

end Hub

#print axioms Hub.V_int
