/-
Fourier.lean: proof of eq:N, `|1 - e^{iφ}| = c - ∑_{k≥1} d_k cos kφ`, so that `EqN` is no
hypothesis any more.
-/
import Conclusion
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.PSeries

open Finset MeasureTheory
open scoped Real

namespace Hub
attribute [local instance] Real.fact_zero_lt_one

noncomputable def fs (x : ℝ) : ℂ := 2 * Complex.sin (π * x)

lemma fs_cont : Continuous fs := by unfold fs; fun_prop
lemma fs_zero : fs 0 = 0 := by simp [fs]
lemma fs_one : fs 1 = 0 := by simp [fs]

noncomputable def gs : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 fs, AddCircle.liftIco_zero_continuous (by rw [fs_zero, fs_one])
    fs_cont.continuousOn⟩

lemma gs_coe {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : gs (x : AddCircle (1 : ℝ)) = fs x := by
  have key : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 → gs (t : AddCircle (1 : ℝ)) = fs t := fun t ht =>
    AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := fs) (x := t) ht
  rcases hx.2.eq_or_lt with h | h
  · have h1 : ((x : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [h, AddCircle.coe_period]; rfl
    rw [h1, h, fs_one, ← fs_zero]
    exact key 0 ⟨le_refl _, one_pos⟩
  · exact key x ⟨hx.1, h⟩

lemma exp_odd (n : ℤ) : Complex.exp (-(2 * n + 1) * π * Complex.I) = -1 := by
  have : (-(2 * n + 1) * π * Complex.I : ℂ)
      = ((-n - 1 : ℤ) : ℂ) * (2 * π * Complex.I) + π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

lemma odd_ne (n : ℤ) : (2 * n + 1 : ℂ) ≠ 0 := by
  have : (2 * n + 1 : ℤ) ≠ 0 := by omega
  exact_mod_cast this

lemma int_exp_odd (n : ℤ) : ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * n + 1) * π * Complex.I * x)
    = 2 / ((2 * n + 1) * π * Complex.I) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 := odd_ne n
  have hc : (-(2 * n + 1) * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h0) hpi) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [exp_odd]
  rw [div_eq_div_iff hc (mul_ne_zero (mul_ne_zero h0 hpi) Complex.I_ne_zero)]; ring

lemma coeff (n : ℤ) : fourierCoeff gs n = -(4 / π) / (4 * (n : ℂ) ^ 2 - 1) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ∀ x ∈ Set.uIcc (0 : ℝ) (0 + 1), fourier (-n) (x : AddCircle (1 : ℝ)) • gs x
      = Complex.I * Complex.exp (-(2 * n + 1) * π * Complex.I * x)
        - Complex.I * Complex.exp (-(2 * ((n - 1 : ℤ) : ℂ) + 1) * π * Complex.I * x) := by
    intro x hx
    rw [zero_add, Set.uIcc_of_le zero_le_one] at hx
    rw [gs_coe hx, fourier_coe_apply, smul_eq_mul]
    unfold fs Complex.sin
    have e1 : Complex.exp (-(2 * n + 1) * π * Complex.I * x)
        = Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * x / ((1 : ℝ) : ℂ))
          * Complex.exp (-(π * x) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (-(2 * ((n - 1 : ℤ) : ℂ) + 1) * π * Complex.I * x)
        = Complex.exp (2 * π * Complex.I * ((-n : ℤ) : ℂ) * x / ((1 : ℝ) : ℂ))
          * Complex.exp (π * x * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  rw [intervalIntegral.integral_congr h1, zero_add,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_exp_odd, int_exp_odd]
  have h2 := odd_ne n
  have h3 : (2 * (n : ℂ) - 1) ≠ 0 := by
    have := odd_ne (n - 1); push_cast at this
    intro h; apply this; linear_combination h
  have h4 : (4 * (n : ℂ) ^ 2 - 1) ≠ 0 := by
    rw [show (4 * (n : ℂ) ^ 2 - 1) = (2 * n + 1) * (2 * n - 1) by ring]; exact mul_ne_zero h2 h3
  have h5 : (2 * ((n - 1 : ℤ) : ℂ) + 1) = 2 * n - 1 := by push_cast; ring
  rw [h5]
  have hI := Complex.I_ne_zero
  rw [div_one, one_smul]
  field_simp
  ring

lemma coeff_summable : Summable (fourierCoeff gs) := by
  have h : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 * (4 / π) :=
    (Real.summable_one_div_int_pow.2 (by norm_num)).mul_right _
  refine Summable.of_norm_bounded_eventually _ h ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra h0
  apply hn
  have hn0 : n ≠ 0 := h0
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ n ^ 2 := by have := sq_nonneg n; have := pow_ne_zero 2 hn0; omega
    exact_mod_cast this
  have h2 : fourierCoeff gs n = ((-(4 / π) / (4 * (n : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    rw [coeff]; push_cast; ring
  have hp := Real.pi_pos
  rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity),
    abs_of_pos (by linarith), div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith))
    (by positivity)

/-- eq:N -/
theorem eqN : EqN := by
  intro z hz
  -- z = exp(2πi x), 0 ≤ x < 1
  obtain ⟨x, hx, hzx⟩ : ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 ∧ z = Complex.exp (2 * π * Complex.I * x) := by
    refine ⟨Int.fract (z.arg / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : z = Complex.exp (z.arg * Complex.I) := by
      have := Complex.abs_mul_exp_arg_mul_I z
      rw [← Complex.norm_eq_abs, hz] at this; simpa using this.symm
    conv_lhs => rw [h1]
    unfold Int.fract
    have h2 : (2 * π * Complex.I * ((z.arg / (2 * π) - ⌊z.arg / (2 * π)⌋ : ℝ) : ℂ))
        = z.arg * Complex.I + ((-⌊z.arg / (2 * π)⌋ : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; field_simp; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hs := has_pointwise_sum_fourier_series_of_summable coeff_summable (x : AddCircle (1 : ℝ))
  rw [gs_coe hx] at hs
  have h1 := Complex.hasSum_re hs.nat_add_neg
  have hsin : 0 ≤ Real.sin (π * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; have := hx.1; positivity)
      (by nlinarith [Real.pi_pos, hx.2])
  have hf : ∀ m : ℤ, fourierCoeff gs m • fourier m (x : AddCircle (1 : ℝ))
      = ((-(4 / π) / (4 * (m : ℝ) ^ 2 - 1) : ℝ) : ℂ) * z ^ m := fun m => by
    rw [coeff, fourier_coe_apply, smul_eq_mul, hzx, ← Complex.exp_int_mul]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  have hconj : ∀ n : ℕ, (z ^ (-(n : ℤ))).re = (z ^ n).re := fun n => by
    have : z⁻¹ = (starRingEnd ℂ) z := by
      rw [Complex.inv_def, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hz]; simp
    rw [zpow_neg, zpow_natCast, ← inv_pow, this, ← map_pow, Complex.conj_re]
  have h2 : HasSum (fun n : ℕ => -(dk n * (z ^ n).re)) (2 * Real.sin (π * x) + cc) := by
    convert h1 using 1
    · funext n
      rw [hf, hf, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hconj,
        zpow_natCast]
      unfold dk; push_cast; ring
    · have e1 : fs x = ((2 * Real.sin (π * x) : ℝ) : ℂ) := by unfold fs; push_cast; rfl
      rw [hf, e1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      unfold cc; simp
  have h3 := ((hasSum_nat_add_iff' 1).2 h2).neg
  have hnorm : ‖1 - z‖ = 2 * Real.sin (π * x) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have hzr : z.re = Real.cos (2 * (π * x)) := by
      rw [hzx, show (2 * π * Complex.I * x : ℂ) = ((2 * (π * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have h5 := norm_sq_eq z
    rw [hz] at h5
    rw [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rw [Real.cos_two_mul] at hzr
    have h6 := Real.sin_sq_add_cos_sq (π * x)
    linear_combination (-1) * h5 - 2 * hzr - 4 * h6
  rw [hnorm]
  convert h3 using 1
  · funext k; rw [neg_neg]
  · simp only [sum_range_one, pow_zero, Complex.one_re]; unfold dk cc; push_cast; ring

/-- The main theorem from `RingReduction` alone. -/
theorem mainTheorem_of_ringReduction' (hR : RingReduction) : MainTheorem :=
  mainTheorem_of_ringReduction eqN hR

end Hub

#print axioms Hub.eqN
#print axioms Hub.mainTheorem_of_ringReduction'
