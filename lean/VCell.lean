/-
VCell.lean: `V_3 ≤ 70.21`, `V_4 ≤ 33.37`, `V_5 ≤ 62.35`.
`1/T_k(w) ≤ P(w²)` with `P(u) = c₀ + c₁u + c₂u² + e^{-u}(r u² - p - q u)` is checked on cells in `u = w²` with integers
(series of `T_k` cut at 30 terms, tail bounded) and for large `w` with Lemma lem:size; `P` has a closed Gaussian integral.
-/
import VCellB
import VCellC

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

/-! ### the integral -/
lemma half_int {b : ℝ} (n : ℕ) : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n) * exp (-b * x ^ 2)
    = (∫ x : ℝ, x ^ (2 * n) * exp (-b * x ^ 2)) / 2 := by
  have h := integral_comp_abs (f := fun x => x ^ (2 * n) * Real.exp (-b * x ^ 2))
  have e : ∀ x : ℝ, |x| ^ (2 * n) * Real.exp (-b * |x| ^ 2) = x ^ (2 * n) * Real.exp (-b * x ^ 2) := fun x => by
    rw [pow_mul, sq_abs, ← pow_mul]
  simp_rw [e] at h; rw [h]; ring

lemma V_of_cov (d : CD) (hk : 3 ≤ d.k) (h : ∀ w : ℝ, 0 < w → 1 ≤ Tk d.k w * Pol d (w ^ 2)) (hpq : (d.r : ℝ) / 3 ≤ d.p + d.q / 3) :
    ∫ x in Set.Ioi (0 : ℝ), exp (-x ^ 2 / 2) / Tk d.k x
      ≤ (1.2533142 * (d.a0 + d.a1 + 3 * d.a2) - 0.7236012 * (d.p + d.q / 3 - d.r / 3)) / 10 ^ 6 := by
  have hb1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb2 : (0 : ℝ) < 3 / 2 := by norm_num
  have ii : ∀ (b : ℝ), 0 < b → ∀ (n : ℕ) (c : ℝ), IntegrableOn (fun x : ℝ => c * (x ^ (2 * n) * exp (-b * x ^ 2))) (Set.Ioi 0) :=
    fun b hb n c => ((moment_int hb (2 * n)).const_mul c).integrableOn
  set g : ℝ → ℝ := fun x => ((d.a0 / 10 ^ 6 : ℝ) * (x ^ (2 * 0) * exp (-(1 / 2) * x ^ 2)) + (d.a1 / 10 ^ 6 : ℝ) * (x ^ (2 * 1) * exp (-(1 / 2) * x ^ 2))
    + (d.a2 / 10 ^ 6 : ℝ) * (x ^ (2 * 2) * exp (-(1 / 2) * x ^ 2))) + ((-d.p / 10 ^ 6 : ℝ) * (x ^ (2 * 0) * exp (-(3 / 2) * x ^ 2))
    + (-d.q / 10 ^ 6 : ℝ) * (x ^ (2 * 1) * exp (-(3 / 2) * x ^ 2)) + (d.r / 10 ^ 6 : ℝ) * (x ^ (2 * 2) * exp (-(3 / 2) * x ^ 2))) with hg
  have hgi1 := ((ii _ hb1 0 (d.a0 / 10 ^ 6)).add (ii _ hb1 1 (d.a1 / 10 ^ 6))).add (ii _ hb1 2 (d.a2 / 10 ^ 6))
  have hgi2 := ((ii _ hb2 0 (-d.p / 10 ^ 6)).add (ii _ hb2 1 (-d.q / 10 ^ 6))).add (ii _ hb2 2 (d.r / 10 ^ 6))
  have hgi : IntegrableOn g (Set.Ioi 0) := hgi1.add hgi2
  have hge : ∀ x : ℝ, g x = exp (-x ^ 2 / 2) * Pol d (x ^ 2) := fun x => by
    have e : exp (-(3 / 2) * x ^ 2) = exp (-x ^ 2 / 2) * exp (-x ^ 2) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (-(1 / 2) * x ^ 2) = exp (-x ^ 2 / 2) := by congr 1; ring
    rw [hg]; simp only []; rw [e, e2]; unfold Pol; ring
  have hle : ∫ x in Set.Ioi (0 : ℝ), exp (-x ^ 2 / 2) / Tk d.k x ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hT : 0 < Tk d.k x := by rw [Tk_eq_TT]; exact TT_pos hk hx
      exact (div_pos (exp_pos _) hT).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hT : 0 < Tk d.k x := by rw [Tk_eq_TT]; exact TT_pos hk hx
      show exp (-x ^ 2 / 2) / Tk d.k x ≤ g x
      rw [hge, div_le_iff₀ hT]
      have := mul_le_mul_of_nonneg_left (h x hx) (exp_pos (-x ^ 2 / 2)).le
      linarith
  refine hle.trans ?_
  have m0 : ∀ {b : ℝ}, 0 < b → ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 0) * exp (-b * x ^ 2) = √(π / b) / 2 := fun {b} hb => by
    simp only [mul_zero, pow_zero, one_mul]; exact integral_gaussian_Ioi b
  have m2' : ∀ {b : ℝ}, 0 < b → ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 1) * exp (-b * x ^ 2) = √(π / b) * (1 / (2 * b)) / 2 := fun {b} hb => by
    rw [half_int]; congr 1; exact m2 hb
  have m4' : ∀ {b : ℝ}, 0 < b → ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 2) * exp (-b * x ^ 2) = √(π / b) * (3 / (4 * b ^ 2)) / 2 := fun {b} hb => by
    rw [half_int]; congr 1; exact m4 hb
  have hval : ∫ x in Set.Ioi (0 : ℝ), g x = √(π / (1 / 2)) / 2 * ((d.a0 + d.a1 + 3 * d.a2) / 10 ^ 6)
      - √(π / (3 / 2)) / 2 * ((d.p + d.q / 3 - d.r / 3) / 10 ^ 6) := by
    have i1 := integral_add hgi1 hgi2
    have i2 := integral_add ((ii _ hb1 0 (d.a0 / 10 ^ 6)).add (ii _ hb1 1 (d.a1 / 10 ^ 6))) (ii _ hb1 2 (d.a2 / 10 ^ 6))
    have i3 := integral_add (ii _ hb1 0 (d.a0 / 10 ^ 6)) (ii _ hb1 1 (d.a1 / 10 ^ 6))
    have i4 := integral_add ((ii _ hb2 0 (-d.p / 10 ^ 6)).add (ii _ hb2 1 (-d.q / 10 ^ 6))) (ii _ hb2 2 (d.r / 10 ^ 6))
    have i5 := integral_add (ii _ hb2 0 (-d.p / 10 ^ 6)) (ii _ hb2 1 (-d.q / 10 ^ 6))
    simp only [Pi.add_apply] at i1 i2 i3 i4 i5
    rw [hg]; refine i1.trans ?_
    rw [i2, i3, i4, i5]
    simp only [integral_mul_left]
    rw [m0 hb1, m2' hb1, m4' hb1, m0 hb2, m2' hb2, m4' hb2]; ring
  rw [hval]
  have hp1 := Real.pi_lt_d20; have hp2 := Real.pi_gt_d20
  have s1 : √(π / (1 / 2)) ≤ 2 * 1.2533142 := by
    apply Real.sqrt_le_iff.2; constructor
    · norm_num
    · rw [div_le_iff₀ hb1]; norm_num at hp1 ⊢; linarith
  have s2 : 2 * 0.7236012 ≤ √(π / (3 / 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hb2]; norm_num at hp2 ⊢; linarith
  have n1 : (0 : ℝ) ≤ (d.a0 + d.a1 + 3 * d.a2) / 10 ^ 6 := by positivity
  have n2 : (0 : ℝ) ≤ (d.p + d.q / 3 - d.r / 3) / 10 ^ 6 := div_nonneg (by linarith) (by norm_num)
  have t1 := mul_le_mul_of_nonneg_right (by linarith : √(π / (1 / 2)) / 2 ≤ 1.2533142) n1
  have t2 := mul_le_mul_of_nonneg_right (by linarith : 0.7236012 ≤ √(π / (3 / 2)) / 2) n2
  refine (sub_le_sub t1 t2).trans (le_of_eq ?_); ring

/-! ### the three cases -/

lemma glue {d : CD} {b : ℕ} {U : ℝ} (hU : U * CM ≤ b) (h1 : CovC d 0 b)
    (h2 : ∀ w : ℝ, 0 < w → U ≤ w ^ 2 → 1 ≤ Tk d.k w * Pol d (w ^ 2)) : ∀ w : ℝ, 0 < w → 1 ≤ Tk d.k w * Pol d (w ^ 2) := by
  intro w hw
  rcases lt_or_le (w ^ 2) U with h | h
  · refine h1 w hw (by rw [Nat.cast_zero, zero_div]; exact sq_nonneg w) ?_
    rw [lt_div_iff₀ CM_pos]; exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h CM_pos) hU
  · exact h2 w hw h

end Hub

#print axioms Hub.V_of_cov
#print axioms Hub.glue
