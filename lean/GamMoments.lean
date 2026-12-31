/-
GamMoments.lean: eq:moments with the numbers V_k, ℓ_k of Averages.lean.  For k ≥ 3 without any computation,
for k = 1, 2 from eq:C3.  Gaussian windows, and Hölder's inequality in the form of Bernoulli's inequality.
-/
import GamTrans
import Averages
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma

open Finset MeasureTheory Filter
open scoped Real Topology

namespace Hub

lemma Tk_eq_TT (k : ℕ) (w : ℝ) : Tk k w = TT k 2.4 w := by unfold Tk TT px; rfl

/-- `TkPos` of Averages.lean holds: the computation eq:C4 is not needed. -/
theorem tkPos : TkPos := fun k hk _ w hw => by rw [Tk_eq_TT]; exact TT_pos hk hw

/-! ### Gaussian integrals -/

lemma sqrt_div' {b : ℝ} (_hb : 0 < b) : √(π / b) = √π / √b := Real.sqrt_div Real.pi_pos.le b

theorem gauss_tr {a : ℝ} (ha : 0 < a) :
    HasTr (fun t => Real.exp (-(a * t ^ 2))) (fun w => √(π / a) * Real.exp (-(1 / (4 * a)) * w ^ 2)) := by
  have hb : 0 < 1 / (4 * a) := by positivity
  have hpi := Real.pi_pos
  refine ⟨(integrable_exp_neg_mul_sq hb).const_mul _, fun t => ?_⟩
  have h := fourierIntegral_gaussian (b := ((1 / (4 * a) : ℝ) : ℂ)) (by rwa [Complex.ofReal_re]) t
  have hr : ∀ x : ℝ, Complex.exp (Complex.I * t * x) * Complex.exp (-((1 / (4 * a) : ℝ) : ℂ) * x ^ 2)
      = ((Real.exp (-(1 / (4 * a)) * x ^ 2) : ℝ) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) := fun x => by
    push_cast; rw [mul_comm]; congr 2; ring
  simp_rw [hr] at h
  have hi : Integrable fun x : ℝ => ((Real.exp (-(1 / (4 * a)) * x ^ 2) : ℝ) : ℂ)
      * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) := by
    refine (integrable_exp_neg_mul_sq hb).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have h2 : ∫ x : ℝ, Real.exp (-(1 / (4 * a)) * x ^ 2) * Real.cos (x * t)
      = √(π / (1 / (4 * a))) * Real.exp (-(a * t ^ 2)) := by
    have h3 := congrArg Complex.re h
    have h4 := integral_re hi
    have h5 : ((π : ℂ) / ((1 / (4 * a) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / (4 * ((1 / (4 * a) : ℝ) : ℂ)))
        = ((√(π / (1 / (4 * a))) * Real.exp (-(a * t ^ 2)) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
      congr 1
      · push_cast; rfl
      · congr 1; push_cast
        have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        field_simp; ring
    rw [h5, Complex.ofReal_re] at h3
    rw [← h3]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h4
    show _ = (((Real.exp (-(1 / (4 * a)) * x ^ 2) : ℝ) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)).re
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [mul_assoc]
  rw [integral_mul_left, h2]
  have h6 : √(π / a) * √(π / (1 / (4 * a))) = 2 * π := by
    rw [← Real.sqrt_mul (by positivity), show π / a * (π / (1 / (4 * a))) = (2 * π) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  calc _ = 1 / (2 * π) * (2 * π) * Real.exp (-(a * t ^ 2)) := by field_simp
    _ = _ := by rw [← h6]; ring

lemma half_moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x ^ 2)
      = b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := b) two_pos
    (by have : (0 : ℝ) ≤ n := by positivity
        linarith) hb
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]

lemma even_moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-b * x ^ 2)
      = b ^ (-(((2 * n : ℕ) : ℝ) + 1) / 2) * Real.Gamma ((((2 * n : ℕ) : ℝ) + 1) / 2) := by
  have h := integral_comp_abs (f := fun x => x ^ (2 * n) * Real.exp (-b * x ^ 2))
  rw [half_moment hb] at h
  have e : ∀ x : ℝ, |x| ^ (2 * n) * Real.exp (-b * |x| ^ 2) = x ^ (2 * n) * Real.exp (-b * x ^ 2) := fun x => by
    rw [pow_mul, sq_abs, ← pow_mul]
  simp_rw [e] at h; rw [h]; ring

lemma moment_int {b : ℝ} (hb : 0 < b) (n : ℕ) : Integrable fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := n) (by
    have : (0 : ℝ) ≤ n := by positivity
    linarith)
  simpa only [Real.rpow_natCast] using this

lemma m2 {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(π / b) * (1 / (2 * b)) := by
  have h := even_moment hb 1
  have hs := Real.sqrt_pos.2 hb
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : b ^ (-(3 / 2) : ℝ) = 1 / (b * √b) := by
    rw [Real.rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      ← Real.sqrt_eq_rpow]; exact (one_div _).symm
  norm_num at h
  rw [h1, h2] at h
  norm_num at h ⊢
  rw [h, sqrt_div' hb]; field_simp; left; ring

lemma m4 {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) = √(π / b) * (3 / (4 * b ^ 2)) := by
  have h := even_moment hb 2
  have hs := Real.sqrt_pos.2 hb
  have h1 : Real.Gamma (5 / 2) = 3 / 4 * √π := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have h2 : b ^ (-(5 / 2) : ℝ) = 1 / (b ^ 2 * √b) := by
    rw [Real.rpow_neg hb.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_two,
      ← Real.sqrt_eq_rpow]; exact (one_div _).symm
  norm_num at h
  rw [h1, h2] at h
  norm_num at h ⊢
  rw [h, sqrt_div' hb]; field_simp; ring

/-! ### Windows -/
section
variable {ι : Type} [Fintype ι]

lemma window_of_le {K T χ X g : ℝ → ℝ} (h : HasTr K T) (hχ : HasTr χ X) (hT : ∀ᵐ w, 0 < T w)
    (hg : Integrable g) (hle : ∀ᵐ w, X w ^ 2 / T w ≤ g w) {V : ℝ} (hV : 1 / (2 * π) * ∫ w, g w ≤ V)
    (v t : ι → ℝ) (u : ι → ℂ) :
    ‖∑ i, ((v i * χ (t i) : ℝ) : ℂ) * u i‖ ^ 2 ≤ V * QF K v t u := by
  have hi : Integrable fun w => X w ^ 2 / T w := by
    refine hg.mono' ((hχ.int.1.aemeasurable.pow_const 2).div h.int.1.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hT, hle] with w h1 h2
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (window h hχ hT hi v t u).trans (mul_le_mul_of_nonneg_right ?_ (QF_nonneg h (hT.mono fun _ h => h.le) v t u))
  exact (mul_le_mul_of_nonneg_left (integral_mono_ae hi hg hle) (by positivity)).trans hV

/-- `k = 1, 2`: `V_k = 50` from eq:C3 -/
theorem window_low {P T : ℝ → ℝ} (h : HasTr P T) (hC : ∀ᵐ w, 0.02 * √π * Real.exp (-w ^ 2 / 4) < T w)
    (v t : ι → ℝ) (u : ι → ℂ) :
    ‖∑ i, ((v i * Real.exp (-(1 * t i ^ 2)) : ℝ) : ℂ) * u i‖ ^ 2 ≤ 50 * QF P v t u := by
  have hG := gauss_tr one_pos
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hT : ∀ᵐ w, 0 < T w := hC.mono fun w hw => lt_trans (by positivity) hw
  refine window_of_le h hG hT (hG.int.const_mul 50) ?_ ?_ v t u
  · filter_upwards [hC, hT] with w h1 h2
    rw [div_le_iff₀ h2, div_one]
    have e : -(1 / (4 * 1)) * w ^ 2 = -w ^ 2 / 4 := by ring
    rw [e]
    have h3 : 0 < √π * Real.exp (-w ^ 2 / 4) := by positivity
    nlinarith
  · have h0 := hG.eq 0
    have e : ∀ w : ℝ, √(π / 1) * Real.exp (-(1 / (4 * 1)) * w ^ 2) * Real.cos (w * 0)
        = √(π / 1) * Real.exp (-(1 / (4 * 1)) * w ^ 2) := fun w => by rw [mul_zero, Real.cos_zero, mul_one]
    simp_rw [e] at h0
    rw [integral_mul_left, mul_left_comm, ← h0]; norm_num

lemma ae_even {p : ℝ → Prop} (h : ∀ w, 0 < w → p w) (he : ∀ w, p (-w) → p w) : ∀ᵐ w : ℝ, p w := by
  have h0 : ∀ᵐ w : ℝ, w ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with w hw
  rcases lt_or_gt_of_ne hw with h1 | h1
  · exact he w (h _ (by linarith))
  · exact h w h1

lemma K_tr {k : ℕ} (hk : 3 ≤ k) : HasTr (fun t => Bk k t * Real.cosh (2.4 * t)) (TT k 2.4) := by
  have hk1 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact gamma_lt k (by omega) (by norm_num) (by linarith)

/-- `k > 60`: `V_k` as printed in the paper, for every width `s` -/
theorem window_large {k : ℕ} (hk : 61 ≤ k) {s : ℝ} (hs : 0 < s) (v t : ι → ℝ) (u : ι → ℂ) :
    ‖∑ i, ((v i * Real.exp (-(1 / (2 * s ^ 2) * t i ^ 2)) : ℝ) : ℂ) * u i‖ ^ 2
      ≤ √π * s / (2 * Real.cos 0.0841) * (((k : ℝ) + 3 / 2 + 2.4) ^ 4 + ((k : ℝ) + 3 / 2 + 2.4) ^ 2 / s ^ 2
        + 3 / (4 * s ^ 4)) ^ (3 / 4 : ℝ) * QF (fun t => Bk k t * Real.cosh (2.4 * t)) v t u := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hc0 : 0 < Real.cos 0.0841 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set c := Real.cos 0.0841
  set S : ℝ := (k : ℝ) + 3 / 2 + 2.4 with hS
  have hSp : 0 < S := by positivity
  set A : ℝ := S ^ 4 + S ^ 2 / s ^ 2 + 3 / (4 * s ^ 4) with hA
  have hAp : 0 < A := by positivity
  have hG := gauss_tr (a := 1 / (2 * s ^ 2)) (by positivity)
  have hb : 0 < s ^ 2 := by positivity
  set E : ℝ → ℝ := fun w => Real.exp (-s ^ 2 * w ^ 2) with hE
  have i0 : Integrable E := integrable_exp_neg_mul_sq hb
  have i2 : Integrable fun w => w ^ 2 * E w := moment_int hb 2
  have i4 : Integrable fun w => w ^ 4 * E w := moment_int hb 4
  have hX : ∀ w : ℝ, (√(π / (1 / (2 * s ^ 2))) * Real.exp (-(1 / (4 * (1 / (2 * s ^ 2)))) * w ^ 2)) ^ 2
      = 2 * π * s ^ 2 * E w := fun w => by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, hE]
    congr 1
    · field_simp; ring
    · congr 1; push_cast; field_simp; ring
  -- Bernoulli
  have bern : ∀ w : ℝ, (S ^ 2 + w ^ 2) ^ (3 / 2 : ℝ) ≤ A ^ (3 / 4 : ℝ) * (1 / 4 + 3 / 4 * ((S ^ 2 + w ^ 2) ^ 2 / A)) := by
    intro w
    have h1 := rpow_one_add_le_one_add_mul_self (s := (S ^ 2 + w ^ 2) ^ 2 / A - 1) (p := 3 / 4)
      (by have : 0 ≤ (S ^ 2 + w ^ 2) ^ 2 / A := by positivity
          linarith) (by norm_num) (by norm_num)
    rw [add_sub_cancel, Real.div_rpow (by positivity) hAp.le, div_le_iff₀ (Real.rpow_pos_of_pos hAp _)] at h1
    have h2 : ((S ^ 2 + w ^ 2) ^ 2) ^ (3 / 4 : ℝ) = (S ^ 2 + w ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (S ^ 2 + w ^ 2) 2, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h2] at h1; refine h1.trans (le_of_eq ?_); ring
  set D : ℝ := 2 * π * s ^ 2 / (2 * c) * A ^ (3 / 4 : ℝ) with hD
  set g : ℝ → ℝ := fun w => D * ((1 / 4 + 3 / 4 * (S ^ 4 / A)) * E w + 3 / 4 * (2 * S ^ 2 / A) * (w ^ 2 * E w)
      + 3 / 4 * (1 / A) * (w ^ 4 * E w)) with hg
  have ig : Integrable g := (((i0.const_mul _).add (i2.const_mul _)).add (i4.const_mul _)).const_mul _
  refine window_of_le (K_tr (by omega)) hG (TT_pos' (by omega)) ig ?_ ?_ v t u
  · refine ae_even (fun w hw => ?_) (fun w hw => ?_)
    · rw [hX, div_le_iff₀ (TT_pos (by omega) hw)]
      have hT := TT_ge_large hk hw
      rw [← hS] at hT
      have hB : 0 < S ^ 2 + w ^ 2 := by positivity
      have hBr : 0 < (S ^ 2 + w ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hB _
      rw [Real.rpow_neg hB.le, ← div_eq_mul_inv, div_le_iff₀ hBr] at hT
      have hE0 : 0 < E w := Real.exp_pos _
      have hTp := TT_pos (k := k) (by omega) hw
      have eg : g w = 2 * π * s ^ 2 * E w / (2 * c)
          * (A ^ (3 / 4 : ℝ) * (1 / 4 + 3 / 4 * ((S ^ 2 + w ^ 2) ^ 2 / A))) := by
        simp only [hg, hD]; field_simp; ring
      rw [eg]
      calc 2 * π * s ^ 2 * E w = 2 * π * s ^ 2 * E w / (2 * c) * (2 * c) := by field_simp
        _ ≤ 2 * π * s ^ 2 * E w / (2 * c) * (TT k 2.4 w * (S ^ 2 + w ^ 2) ^ (3 / 2 : ℝ)) := by gcongr
        _ ≤ 2 * π * s ^ 2 * E w / (2 * c) * (TT k 2.4 w * (A ^ (3 / 4 : ℝ) * (1 / 4 + 3 / 4 * ((S ^ 2 + w ^ 2) ^ 2 / A)))) := by
            gcongr; exact bern w
        _ = _ := by ring
    · simp only [hg, hE, TT_even, neg_sq, (by decide : Even 4).neg_pow] at hw ⊢; exact hw
  · have e0 : ∫ w, E w = √(π / s ^ 2) := integral_gaussian _
    have e2 : ∫ w, w ^ 2 * E w = _ := m2 hb
    have e4 : ∫ w, w ^ 4 * E w = _ := m4 hb
    have lin : ∀ a b d : ℝ, ∫ w, (a * E w + b * (w ^ 2 * E w) + d * (w ^ 4 * E w))
        = a * (∫ w, E w) + b * (∫ w, w ^ 2 * E w) + d * ∫ w, w ^ 4 * E w := fun a b d => by
      rw [integral_add (f := fun w => a * E w + b * (w ^ 2 * E w)) ((i0.const_mul a).add (i2.const_mul b))
        (i4.const_mul d), integral_add (i0.const_mul a) (i2.const_mul b), integral_mul_left, integral_mul_left,
        integral_mul_left]
    rw [hg, integral_mul_left, lin, e0, e2, e4, Real.sqrt_div hpi.le, Real.sqrt_sq hs.le, hD]
    have hsum : (1 / 4 + 3 / 4 * (S ^ 4 / A)) + 3 / 4 * (2 * S ^ 2 / A) * (1 / (2 * s ^ 2))
        + 3 / 4 * (1 / A) * (3 / (4 * (s ^ 2) ^ 2)) = 1 := by
      have : S ^ 4 / A + S ^ 2 / s ^ 2 / A + 3 / (4 * s ^ 4) / A = 1 := by
        rw [← add_div, ← add_div]; exact div_self hAp.ne'
      have e : (1 / 4 + 3 / 4 * (S ^ 4 / A)) + 3 / 4 * (2 * S ^ 2 / A) * (1 / (2 * s ^ 2))
        + 3 / 4 * (1 / A) * (3 / (4 * (s ^ 2) ^ 2)) = 1 / 4 + 3 / 4 * (S ^ 4 / A + S ^ 2 / s ^ 2 / A + 3 / (4 * s ^ 4) / A) := by
        generalize A = A' at *; field_simp; ring
      rw [e, this]; norm_num
    generalize A ^ (3 / 4 : ℝ) = R
    refine le_of_eq ?_
    calc _ = 1 / (2 * π) * (2 * π * s ^ 2 / (2 * c) * R * (√π / s * ((1 / 4 + 3 / 4 * (S ^ 4 / A))
          + 3 / 4 * (2 * S ^ 2 / A) * (1 / (2 * s ^ 2)) + 3 / 4 * (1 / A) * (3 / (4 * (s ^ 2) ^ 2))))) := by ring
      _ = _ := by rw [hsum]; field_simp; ring

/-- `3 ≤ k ≤ 60`: `V_k = ∫₀^∞ e^{-w²/2}/T_k(w) dw`, window `e^{-t²}` -/
theorem window_mid {k : ℕ} (hk : 3 ≤ k) (v t : ι → ℝ) (u : ι → ℂ) :
    ‖∑ i, ((v i * Real.exp (-(1 * t i ^ 2)) : ℝ) : ℂ) * u i‖ ^ 2
      ≤ (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2 / 2) / Tk k w)
        * QF (fun t => Bk k t * Real.cosh (2.4 * t)) v t u := by
  have hpi := Real.pi_pos
  have hG := gauss_tr one_pos
  have hT := TT_pos' hk
  set S : ℝ := (k : ℝ) + 3 / 2 + 2.4 with hS
  have hS1 : 1 ≤ S := by have : (0 : ℝ) ≤ k := by positivity
                         rw [hS]; linarith
  have hX : ∀ w : ℝ, (√(π / 1) * Real.exp (-(1 / (4 * 1)) * w ^ 2)) ^ 2 = π * Real.exp (-w ^ 2 / 2) := fun w => by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, div_one]
    congr 2; push_cast; ring
  have ib : Integrable fun w : ℝ => π / 0.08 * (S ^ 4 * Real.exp (-(1 / 2) * w ^ 2)
      + 2 * S ^ 2 * (w ^ 2 * Real.exp (-(1 / 2) * w ^ 2)) + w ^ 4 * Real.exp (-(1 / 2) * w ^ 2)) :=
    ((((integrable_exp_neg_mul_sq (by norm_num)).const_mul _).add ((moment_int (by norm_num) 2).const_mul _)).add
      (moment_int (by norm_num) 4)).const_mul _
  have ig : Integrable fun w => π * Real.exp (-w ^ 2 / 2) / TT k 2.4 w := by
    refine ib.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).aemeasurable.div
      (K_tr hk).int.1.aemeasurable).aestronglyMeasurable ?_
    refine ae_even (fun w hw => ?_) (fun w hw => ?_)
    · have hTp := TT_pos hk hw
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hTp]
      have hT := TT_ge_three hk hw
      rw [← hS] at hT
      have hB : 1 ≤ S ^ 2 + w ^ 2 := by nlinarith [sq_nonneg w]
      have hB0 : 0 < S ^ 2 + w ^ 2 := by linarith
      rw [Real.rpow_neg hB0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hB0 _)] at hT
      have h2 : (S ^ 2 + w ^ 2) ^ (3 / 2 : ℝ) ≤ (S ^ 2 + w ^ 2) ^ 2 := by
        rw [← Real.rpow_natCast (S ^ 2 + w ^ 2) 2]
        exact Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      have h3 : 0.08 ≤ TT k 2.4 w * (S ^ 2 + w ^ 2) ^ 2 := hT.trans (by gcongr)
      have e : -(1 / 2) * w ^ 2 = -w ^ 2 / 2 := by ring
      rw [e]
      calc π * Real.exp (-w ^ 2 / 2) = π / 0.08 * Real.exp (-w ^ 2 / 2) * 0.08 := by ring
        _ ≤ π / 0.08 * Real.exp (-w ^ 2 / 2) * (TT k 2.4 w * (S ^ 2 + w ^ 2) ^ 2) := by gcongr
        _ = _ := by ring
    · simpa only [TT_even, neg_sq, (by decide : Even 4).neg_pow] using hw
  refine window_of_le (K_tr hk) hG hT ig (Eventually.of_forall fun w => by rw [hX]) (le_of_eq ?_) v t u
  have h := integral_comp_abs (f := fun w => π * Real.exp (-w ^ 2 / 2) / TT k 2.4 w)
  have e : ∀ w : ℝ, π * Real.exp (-|w| ^ 2 / 2) / TT k 2.4 |w| = π * Real.exp (-w ^ 2 / 2) / TT k 2.4 w := fun w => by
    rcases abs_choice w with h | h <;> rw [h]
    rw [TT_even, neg_sq]
  simp_rw [e] at h
  rw [h]
  have e2 : ∀ w : ℝ, π * Real.exp (-w ^ 2 / 2) / TT k 2.4 w = π * (Real.exp (-w ^ 2 / 2) / Tk k w) := fun w => by
    rw [Tk_eq_TT]; ring
  simp_rw [e2]
  rw [integral_mul_left]; field_simp; ring

/-! ### eq:moments -/

lemma window_loss {x t : ι → ℝ} {e : ι → ℂ} (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (hs : ∑ i, x i * min (t i ^ 2) 0.01 ≤ Asp) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ‖∑ i, x i • e i ^ k‖ ≤ ‖∑ i, ((x i * Real.exp (-(a * t i ^ 2)) : ℝ) : ℂ) * e i ^ k‖
      + min 1 (Asp * max 100 a) := by
  have h1 : ∑ i, x i • e i ^ k = ∑ i, ((x i * Real.exp (-(a * t i ^ 2)) : ℝ) : ℂ) * e i ^ k
      + ∑ i, ((x i * (1 - Real.exp (-(a * t i ^ 2))) : ℝ) : ℂ) * e i ^ k := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]; push_cast; ring
  have hE : ∀ i, 0 ≤ 1 - Real.exp (-(a * t i ^ 2)) := fun i => by
    rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by have : 0 ≤ a * t i ^ 2 := by positivity
                                                     linarith)
  have h2 : ‖∑ i, ((x i * (1 - Real.exp (-(a * t i ^ 2))) : ℝ) : ℂ) * e i ^ k‖
      ≤ ∑ i, x i * (1 - Real.exp (-(a * t i ^ 2))) := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [norm_mul, norm_pow, he, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hx i) (hE i))]
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add_left (h2.trans (le_min ?_ ?_)) _)
  · rw [← hx1]; refine sum_le_sum fun i _ => mul_le_of_le_one_right (hx i) ?_
    linarith [Real.exp_pos (-(a * t i ^ 2))]
  · calc _ ≤ ∑ i, x i * min (t i ^ 2) 0.01 * max 100 a := by
          refine sum_le_sum fun i _ => ?_
          rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hx i)
          rcases le_total (t i ^ 2) 0.01 with h | h
          · rw [min_eq_left h]
            have h3 := Real.add_one_le_exp (-(a * t i ^ 2))
            have h4 : t i ^ 2 * a ≤ t i ^ 2 * max 100 a := by gcongr; exact le_max_right _ _
            linarith
          · rw [min_eq_right h]
            have h4 : (100 : ℝ) ≤ max 100 a := le_max_left _ _
            linarith [Real.exp_pos (-(a * t i ^ 2))]
      _ ≤ Asp * max 100 a := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs (le_max_of_le_left (by norm_num))

/-- eq:moments for `k ≥ 3`: only eq:spread is used. -/
theorem moments_high (r : Fin 4) {k : ℕ} (hk : 3 ≤ k) {x t : ι → ℝ} {e : ι → ℂ} (hx : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1) (hs : ∑ i, x i * min (t i ^ 2) 0.01 ≤ Asp) :
    ‖∑ i, x i • e i ^ k‖ ≤ √(Vk r k * QF (fun t => Bk k t * Real.cosh (px * t)) x t (fun i => e i ^ k)) + lk r k := by
  have hpx : px = 2.4 := rfl
  rw [hpx]
  by_cases h60 : k ≤ 60
  · have h1 := window_loss hx hx1 he hs one_pos k
    have h2 := window_mid hk x t (fun i => e i ^ k)
    have hV : Vk r k = ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2 / 2) / Tk k w := by
      unfold Vk; rw [if_neg (by omega), if_pos h60]
    have hl : lk r k = 100 * Asp := by unfold lk; rw [if_pos h60]
    rw [hV, hl]
    refine h1.trans (add_le_add (Real.le_sqrt_of_sq_le h2) ((min_le_right _ _).trans (le_of_eq ?_)))
    rw [max_eq_left (by norm_num)]; ring
  · have hsk : 0 < sk r k := mul_pos (wins_pos r) (Real.rpow_pos_of_pos (by
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity) _)
    have h1 := window_loss hx hx1 he hs (a := 1 / (2 * sk r k ^ 2)) (by positivity) k
    have h2 := window_large (k := k) (by omega) hsk x t (fun i => e i ^ k)
    have hV : Vk r k = √π * sk r k / (2 * Real.cos 0.0841) * (((k : ℝ) + 3 / 2 + 2.4) ^ 4
        + ((k : ℝ) + 3 / 2 + 2.4) ^ 2 / sk r k ^ 2 + 3 / (4 * sk r k ^ 4)) ^ (3 / 4 : ℝ) := by
      unfold Vk; rw [if_neg (by omega), if_neg h60, hpx]
    have hl : lk r k = min 1 (Asp * max 100 (1 / (2 * sk r k ^ 2))) := by unfold lk; rw [if_neg h60]
    rw [hV, hl]
    exact h1.trans (add_le_add_right (Real.le_sqrt_of_sq_le h2) _)

/-- eq:moments for `k = 1, 2`, from eq:C3 for the transform `T` of `P_k`. -/
theorem moments_low (r : Fin 4) {k : ℕ} (hk : k ≤ 2) {P T : ℝ → ℝ} (h : HasTr P T)
    (hC : ∀ᵐ w, 0.02 * √π * Real.exp (-w ^ 2 / 4) < T w) {x t : ι → ℝ} {e : ι → ℂ} (hx : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1) (hs : ∑ i, x i * min (t i ^ 2) 0.01 ≤ Asp) :
    ‖∑ i, x i • e i ^ k‖ ≤ √(Vk r k * QF P x t (fun i => e i ^ k)) + lk r k := by
  have h1 := window_loss hx hx1 he hs one_pos k
  have h2 := window_low h hC x t (fun i => e i ^ k)
  have hV : Vk r k = 50 := by unfold Vk; rw [if_pos hk]
  have hl : lk r k = 100 * Asp := by unfold lk; rw [if_pos (by omega)]
  rw [hV, hl]
  refine h1.trans (add_le_add (Real.le_sqrt_of_sq_le h2) ((min_le_right _ _).trans (le_of_eq ?_)))
  rw [max_eq_left (by norm_num)]; ring

end

end Hub

#print axioms Hub.tkPos
#print axioms Hub.window_large
#print axioms Hub.moments_high
#print axioms Hub.moments_low
