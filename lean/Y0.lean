/-
Y0.lean: Section 8.1, the functions (y⁰)², 4y⁰, (2-d₁N)y⁰ with y⁰ = max{0, 2-κN}: absolutely
convergent Fourier series, their means, and |f_k| ≤ C_f/k² with the printed constants C_f.
All three are P + Q sin(φ/2) + R sin²(φ/2) on [0,φ₀] and 0 on [φ₀,π], φ₀ = 1.67.
-/
import Averages
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals

open Finset MeasureTheory
set_option linter.unusedVariables false

namespace Hub

noncomputable instance : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section
variable (P Q R : ℝ)
noncomputable def gq (φ : ℝ) : ℝ := P + Q * Real.sin (φ / 2) + R * Real.sin (φ / 2) ^ 2
noncomputable def gq1 (φ : ℝ) : ℝ :=
  Q / 2 * Real.cos (φ / 2) + R * (Real.sin (φ / 2) * Real.cos (φ / 2))
noncomputable def gq2 (φ : ℝ) : ℝ :=
  -(Q / 4) * Real.sin (φ / 2) + R / 2 * (Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2)

lemma d_sin (φ : ℝ) : HasDerivAt (fun x => Real.sin (x / 2)) (Real.cos (φ / 2) / 2) φ := by
  have := (Real.hasDerivAt_sin (φ / 2)).comp φ ((hasDerivAt_id φ).div_const 2)
  convert this using 1; ring
lemma d_cos (φ : ℝ) : HasDerivAt (fun x => Real.cos (x / 2)) (-Real.sin (φ / 2) / 2) φ := by
  have := (Real.hasDerivAt_cos (φ / 2)).comp φ ((hasDerivAt_id φ).div_const 2)
  convert this using 1; ring
lemma gq_deriv (φ : ℝ) : HasDerivAt (gq P Q R) (gq1 Q R φ) φ := by
  have h := (((d_sin φ).const_mul Q).const_add P).add (((d_sin φ).pow 2).const_mul R)
  convert h using 1; unfold gq1; push_cast; ring
lemma gq1_deriv (φ : ℝ) : HasDerivAt (gq1 Q R) (gq2 Q R φ) φ := by
  have h := ((d_cos φ).const_mul (Q / 2)).add (((d_sin φ).mul (d_cos φ)).const_mul R)
  convert h using 1; unfold gq2; ring
lemma gq_cont : Continuous (gq P Q R) := by unfold gq; fun_prop
lemma gq1_cont : Continuous (gq1 Q R) := by unfold gq1; fun_prop
lemma gq2_cont : Continuous (gq2 Q R) := by unfold gq2; fun_prop

/-- the cosine integral -/
noncomputable def cI (φ0 : ℝ) (k : ℕ) : ℝ := ∫ φ in (0 : ℝ)..φ0, gq P Q R φ * Real.cos (k * φ)

lemma cI_zero (φ0 : ℝ) : cI P Q R φ0 0
    = P * φ0 + 2 * Q * (1 - Real.cos (φ0 / 2)) + R * (φ0 - Real.sin φ0) / 2 := by
  unfold cI
  have h : ∀ φ ∈ Set.uIcc 0 φ0, HasDerivAt
      (fun x => P * x + -(2 * Q) * Real.cos (x / 2) + R / 2 * (x - Real.sin x))
      (gq P Q R φ * Real.cos ((0 : ℕ) * φ)) φ := fun φ _ => by
    have h1 := (((hasDerivAt_id φ).const_mul P).add ((d_cos φ).const_mul (-(2 * Q)))).add
      (((hasDerivAt_id φ).sub (Real.hasDerivAt_sin φ)).const_mul (R / 2))
    convert h1 using 1
    have h2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at this
      have := Real.sin_sq_add_cos_sq (φ / 2); linarith
    rw [h2]; unfold gq; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable ((gq_cont P Q R).mul (by fun_prop)) _ _)]
  simp; ring

/-- two integrations by parts -/
lemma cI_le {φ0 B : ℝ} (h0 : 0 ≤ φ0) (hz : gq P Q R φ0 = 0)
    (hB : ∀ φ ∈ Set.Icc 0 φ0, |gq2 Q R φ| ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    |cI P Q R φ0 k| ≤ (|gq1 Q R 0| + |gq1 Q R φ0| + φ0 * B) / (k : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn := hk0.ne'
  have h : ∀ φ ∈ Set.uIcc 0 φ0, HasDerivAt
      (fun x => gq P Q R x * (Real.sin (k * x) / k) + gq1 Q R x * (Real.cos (k * x) / (k : ℝ) ^ 2))
      (gq P Q R φ * Real.cos (k * φ) + gq2 Q R φ * Real.cos (k * φ) / (k : ℝ) ^ 2) φ := fun φ _ => by
    have hl : HasDerivAt (fun x : ℝ => (k : ℝ) * x) k φ := by
      simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
    have s1 := ((Real.hasDerivAt_sin (k * φ)).comp φ hl).div_const (k : ℝ)
    have c1 := ((Real.hasDerivAt_cos (k * φ)).comp φ hl).div_const ((k : ℝ) ^ 2)
    have h1 := ((gq_deriv P Q R φ).mul s1).add ((gq1_deriv Q R φ).mul c1)
    convert h1 using 1
    simp only [Function.comp]; field_simp; ring
  have ci : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 φ0 :=
    fun f hf => hf.intervalIntegrable _ _
  have c0 := gq_cont P Q R; have c2 := gq2_cont Q R
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt h (ci _ (by fun_prop))
  rw [intervalIntegral.integral_add (ci _ (by fun_prop)) (ci _ (by fun_prop)),
    intervalIntegral.integral_div, hz] at hI
  have hJ : |∫ φ in (0 : ℝ)..φ0, gq2 Q R φ * Real.cos (k * φ)| ≤ B * φ0 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := φ0) (C := B)
      (f := fun φ => gq2 Q R φ * Real.cos (k * φ)) fun φ hφ => by
        rw [Set.uIoc_of_le h0] at hφ
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
          (hB φ ⟨hφ.1.le, hφ.2⟩)
    rwa [sub_zero, abs_of_nonneg h0, Real.norm_eq_abs] at this
  have e : cI P Q R φ0 k = (gq1 Q R φ0 * Real.cos (k * φ0) - gq1 Q R 0
      - ∫ φ in (0 : ℝ)..φ0, gq2 Q R φ * Real.cos (k * φ)) / (k : ℝ) ^ 2 := by
    unfold cI
    simp only [mul_zero, Real.sin_zero, zero_div, Real.cos_zero, zero_add, zero_mul] at hI
    field_simp at hI ⊢; linarith
  rw [e, abs_div, abs_of_pos (pow_pos hk0 2)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hk0 2).le
  have h1 : |gq1 Q R φ0 * Real.cos (k * φ0)| ≤ |gq1 Q R φ0| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 := abs_sub (gq1 Q R φ0 * Real.cos (k * φ0) - gq1 Q R 0)
    (∫ φ in (0 : ℝ)..φ0, gq2 Q R φ * Real.cos (k * φ))
  have h3 := abs_sub (gq1 Q R φ0 * Real.cos (k * φ0)) (gq1 Q R 0)
  linarith

variable {P Q R}
variable {G : ℝ → ℝ} (hG : Continuous G) {φ0 : ℝ} (h0 : 0 ≤ φ0) (hπ : φ0 ≤ Real.pi)
  (hin : ∀ φ ∈ Set.Icc 0 φ0, G (2 * Real.sin (φ / 2)) = gq P Q R φ)
  (hout : ∀ φ ∈ Set.Icc φ0 Real.pi, G (2 * Real.sin (φ / 2)) = 0)

/-- the function on the circle of length `2π` -/
noncomputable def GF (G : ℝ → ℝ) (hG : Continuous G) : C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun x => ((G ‖1 - fourier 1 x‖ : ℝ) : ℂ), by
    have : Continuous fun x : AddCircle (2 * Real.pi) => fourier 1 x := (fourier 1).continuous
    fun_prop⟩

lemma fourier_exp (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * Real.pi)) = Complex.exp ((n * θ : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; ring

lemma exp_pow_re (n : ℕ) (θ : ℝ) :
    (Complex.exp ((θ : ℝ) * Complex.I) ^ n).re = Real.cos (n * θ) := by
  rw [← Complex.exp_nat_mul,
    show ((n : ℕ) : ℂ) * ((θ : ℝ) * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma norm_exp_dist (θ : ℝ) : ‖1 - Complex.exp ((θ : ℝ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, mul_pow, sq_abs]
  have h1 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  have h3 := Real.sin_sq_add_cos_sq θ
  linear_combination h3 - 2 * h1 - 4 * h2

lemma GF_apply (θ : ℝ) : GF G hG (θ : AddCircle (2 * Real.pi)) = ((G (2 * |Real.sin (θ / 2)|) : ℝ) : ℂ) := by
  show ((G ‖1 - fourier 1 (θ : AddCircle (2 * Real.pi))‖ : ℝ) : ℂ) = _
  rw [fourier_exp, Int.cast_one, one_mul, norm_exp_dist]

include h0 hπ hin hout in
lemma GF_coeff (n : ℤ) : fourierCoeff (GF G hG) n = ((cI P Q R φ0 n.natAbs / Real.pi : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  rw [fourierCoeff_eq_intervalIntegral _ n (-Real.pi)]
  set H : ℝ → ℝ := fun φ => G (2 * |Real.sin (φ / 2)|) with hH
  have hHc : Continuous H := by simp only [hH]; fun_prop
  have hHe : ∀ φ, H (-φ) = H φ := fun φ => by
    simp only [hH]; rw [neg_div, Real.sin_neg, abs_neg]
  have e1 : ∀ φ : ℝ, fourier (-n) (φ : AddCircle (2 * Real.pi)) • GF G hG φ
      = Complex.exp ((-(n * φ) : ℝ) * Complex.I) * (H φ : ℂ) := fun φ => by
    rw [GF_apply, fourier_exp, smul_eq_mul,
      show (((-n : ℤ) : ℝ) * φ) = -(n * φ) by push_cast; ring]
  simp only [e1]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set K : ℝ → ℂ := fun φ => Complex.exp ((-(n * φ) : ℝ) * Complex.I) * (H φ : ℂ) with hK
  have hKc : Continuous K := by simp only [hK]; fun_prop
  have s1 : ∫ φ in (-Real.pi)..Real.pi, K φ = ∫ φ in (0 : ℝ)..Real.pi, (K (-φ) + K φ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)]
    have ad := intervalIntegral.integral_add (μ := volume) (a := 0) (b := Real.pi)
      (f := fun φ => K (-φ)) (g := K) ((hKc.comp continuous_neg).intervalIntegrable _ _)
      (hKc.intervalIntegrable _ _)
    rw [ad]
    congr 1
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) K
    rw [this, neg_zero]
  have e2 : ∀ φ, K (-φ) + K φ = ((2 * (H φ * Real.cos (n.natAbs * φ)) : ℝ) : ℂ) := fun φ => by
    simp only [hK]; rw [hHe]
    have hc : Real.cos (n.natAbs * φ) = Real.cos (n * φ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice (n : ℝ) with h | h
      · rw [h]
      · rw [h, ← Real.cos_neg]; congr 1; ring
    rw [hc]
    push_cast
    rw [Complex.cos]
    rw [show (-(n * -φ) : ℂ) * Complex.I = n * φ * Complex.I by ring]; ring
  rw [s1]; simp only [e2]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hsin : ∀ φ ∈ Set.Icc 0 Real.pi, |Real.sin (φ / 2)| = Real.sin (φ / 2) := fun φ h =>
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith [h.1, h.2]))
  have cm : Continuous fun φ => H φ * Real.cos (n.natAbs * φ) := by fun_prop
  have s2 : ∫ φ in (0 : ℝ)..Real.pi, H φ * Real.cos (n.natAbs * φ) = cI P Q R φ0 n.natAbs := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := φ0)
      (cm.intervalIntegrable _ _) (cm.intervalIntegrable _ _)]
    have z : ∫ φ in φ0..Real.pi, H φ * Real.cos (n.natAbs * φ) = ∫ φ in φ0..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun φ hφ => ?_
      rw [Set.uIcc_of_le hπ] at hφ
      simp only [hH]; rw [hsin φ ⟨h0.trans hφ.1, hφ.2⟩, hout φ hφ, zero_mul]
    rw [z, intervalIntegral.integral_zero, add_zero]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [Set.uIcc_of_le h0] at hφ
    simp only [hH]; rw [hsin φ ⟨hφ.1, hφ.2.trans hπ⟩, hin φ hφ]
  rw [s2, Complex.real_smul, ← Complex.ofReal_mul]; congr 1
  field_simp; ring

lemma sq_summ : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))

include h0 hπ hin hout in
lemma GF_summable {C : ℝ} (hb : ∀ k : ℕ, 1 ≤ k → |cI P Q R φ0 k| ≤ C / (k : ℝ) ^ 2) :
    Summable (fourierCoeff (GF G hG)) := by
  have hpi := Real.pi_pos
  have hZ : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 * (C / Real.pi) :=
    (Real.summable_one_div_int_pow.2 (by norm_num)).mul_right _
  refine Summable.of_norm_bounded_eventually _ hZ ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra hn0
  apply hn
  have h1 := hb n.natAbs (Int.natAbs_pos.2 hn0)
  have h2 : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [h2] at h1
  rw [GF_coeff hG h0 hπ hin hout, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpi]
  refine (div_le_div_of_nonneg_right h1 hpi.le).trans (le_of_eq ?_); ring

include h0 hπ hin hout in
lemma GF_term (n : ℤ) (θ : ℝ) :
    (fourierCoeff (GF G hG) n • fourier n (θ : AddCircle (2 * Real.pi))).re
      = cI P Q R φ0 n.natAbs / Real.pi * Real.cos (n * θ) := by
  rw [GF_coeff hG h0 hπ hin hout, fourier_exp, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

include h0 hπ hin hout in
lemma GF_hasSum (hcs : Summable (fourierCoeff (GF G hG))) (θ : ℝ) :
    HasSum (fun n : ℕ => 2 / Real.pi * cI P Q R φ0 n * Real.cos (n * θ))
      (G (2 * |Real.sin (θ / 2)|) + cI P Q R φ0 0 / Real.pi) := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℂ, a = fun n =>
    fourierCoeff (GF G hG) n • fourier n (θ : AddCircle (2 * Real.pi)) := ⟨_, rfl⟩
  have hre : ∀ n, (a n).re = cI P Q R φ0 n.natAbs / Real.pi * Real.cos (n * θ) := fun n => by
    rw [ha]; exact GF_term hG h0 hπ hin hout n θ
  have hs : HasSum a (GF G hG (θ : AddCircle (2 * Real.pi))) := by
    rw [ha]; exact has_pointwise_sum_fourier_series_of_summable hcs _
  rw [GF_apply] at hs
  have h1 := Complex.hasSum_re hs.nat_add_neg
  rw [Complex.add_re, Complex.ofReal_re, hre] at h1
  have e : (fun n : ℕ => (a n + a (-n)).re)
      = fun n : ℕ => 2 / Real.pi * cI P Q R φ0 n * Real.cos (n * θ) := by
    funext n
    have hneg : Real.cos (((-(n : ℤ) : ℤ) : ℝ) * θ) = Real.cos (n * θ) := by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [Complex.add_re, hre, hre, hneg, Int.natAbs_neg, Int.natAbs_ofNat, Int.cast_natCast]; ring
  rw [e] at h1
  simpa only [Int.natAbs_zero, Int.cast_zero, zero_mul, Real.cos_zero, mul_one] using h1

include hG h0 hπ hin hout in
/-- Fourier series with coefficients `O(1/k²)` -/
theorem ser_G {B : ℝ} (hz : gq P Q R φ0 = 0) (hB : ∀ φ ∈ Set.Icc 0 φ0, |gq2 Q R φ| ≤ B) :
    Ser (fun u => G ‖1 - u‖) (cI P Q R φ0 0 / Real.pi) (fun k => 2 / Real.pi * cI P Q R φ0 k) ∧
    ∀ k : ℕ, |2 / Real.pi * cI P Q R φ0 (k + 1)|
      ≤ 2 / Real.pi * (|gq1 Q R 0| + |gq1 Q R φ0| + φ0 * B) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ : ∃ C, C = |gq1 Q R 0| + |gq1 Q R φ0| + φ0 * B := ⟨_, rfl⟩
  have hb : ∀ k : ℕ, 1 ≤ k → |cI P Q R φ0 k| ≤ C / (k : ℝ) ^ 2 := fun k hk => by
    rw [hC]; exact cI_le P Q R h0 hz hB hk
  rw [← hC]
  have hb2 : ∀ k : ℕ, |2 / Real.pi * cI P Q R φ0 (k + 1)|
      ≤ 2 / Real.pi * C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have := mul_le_mul_of_nonneg_left (hb (k + 1) (by omega)) (by positivity : 0 ≤ 2 / Real.pi)
    refine this.trans (le_of_eq ?_); ring
  refine ⟨⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb2 (sq_summ.mul_left _),
    fun u hu => ?_⟩, hb2⟩
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, u = Complex.exp ((θ : ℝ) * Complex.I) := ⟨u.arg, by
    have := Complex.abs_mul_exp_arg_mul_I u
    rw [← Complex.norm_eq_abs, hu] at this; simpa using this.symm⟩
  have h2 := GF_hasSum hG h0 hπ hin hout (GF_summable hG h0 hπ hin hout hb) θ
  have h3 := (hasSum_nat_add_iff' 1).2 h2
  simp only [exp_pow_re, norm_exp_dist]
  convert h3 using 1
  simp only [sum_range_one, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]; ring

end
end Hub

#print axioms Hub.cI_zero
#print axioms Hub.ser_G
