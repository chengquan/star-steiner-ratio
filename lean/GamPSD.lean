/-
GamPSD.lean: transforms of e^{-L|t|} and of B_k(t) cosh(pt) (second part of Lemma lem:gamma), and
"nonnegative integrable transform ⇒ positive semidefinite", with the spectral Cauchy–Schwarz inequality.
-/
import Series
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Gamma

open Finset MeasureTheory Filter
open scoped Real Topology FourierTransform

namespace Hub

/-! ### Functions given by an integrable cosine transform -/

/-- `K(t) = (1/2π) ∫ T(w) cos(wt) dw`, `T` integrable: `T` is the transform of the even function `K`. -/
structure HasTr (K T : ℝ → ℝ) : Prop where
  int : Integrable T
  eq : ∀ t, K t = 1 / (2 * π) * ∫ w, T w * Real.cos (w * t)

lemma mul_bdd {T f : ℝ → ℝ} (h : Integrable T) (hf : Continuous f) (c : ℝ) (hc : ∀ x, ‖f x‖ ≤ c)  :
    Integrable fun w => T w * f w :=
  (h.bdd_mul' (f := f) hf.aestronglyMeasurable (Eventually.of_forall hc)).congr
    (Eventually.of_forall fun x => mul_comm _ _)

lemma cos_int {T : ℝ → ℝ} (h : Integrable T) (t : ℝ) : Integrable fun w => T w * Real.cos (w * t) := by
  refine mul_bdd h (by fun_prop) 1 fun w => ?_
  rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

lemma HasTr.add {K K' T T' : ℝ → ℝ} (h : HasTr K T) (h' : HasTr K' T') :
    HasTr (fun t => K t + K' t) (fun w => T w + T' w) := by
  refine ⟨h.int.add h'.int, fun t => ?_⟩
  rw [h.eq, h'.eq, ← mul_add, ← integral_add (cos_int h.int t) (cos_int h'.int t)]
  congr 2; funext w; ring

lemma HasTr.smul {K T : ℝ → ℝ} (h : HasTr K T) (c : ℝ) : HasTr (fun t => c * K t) (fun w => c * T w) := by
  refine ⟨h.int.const_mul c, fun t => ?_⟩
  rw [h.eq]
  have : ∀ w, c * T w * Real.cos (w * t) = c * (T w * Real.cos (w * t)) := fun w => by ring
  simp_rw [this]; rw [integral_mul_left]; ring

/-! ### Forms -/
section Form
variable {ι : Type} [Fintype ι]

/-- `∑ v_i e^{i s t_i} u_i` -/
noncomputable def amp (v t : ι → ℝ) (u : ι → ℂ) (s : ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * Complex.exp ((s * t i : ℝ) * Complex.I) * u i

/-- `G(w) ≥ 0`, the spectral density of the form -/
noncomputable def GG (v t : ι → ℝ) (u : ι → ℂ) (w : ℝ) : ℝ := (‖amp v t u w‖ ^ 2 + ‖amp v t u (-w)‖ ^ 2) / 2

lemma GG_nonneg (v t : ι → ℝ) (u : ι → ℂ) (w : ℝ) : 0 ≤ GG v t u w := by unfold GG; positivity

lemma amp_cont (v t : ι → ℝ) (u : ι → ℂ) : Continuous (amp v t u) := by unfold amp; fun_prop

lemma GG_cont (v t : ι → ℝ) (u : ι → ℂ) : Continuous (GG v t u) := by
  have := amp_cont v t u; unfold GG; fun_prop

lemma sq_amp (v t : ι → ℝ) (u : ι → ℂ) (s : ℝ) : ‖amp v t u s‖ ^ 2
    = ∑ i, ∑ j, v i * v j * (Complex.exp ((s * (t i - t j) : ℝ) * Complex.I) * (u i * (starRingEnd ℂ) (u j))).re := by
  have h : ((‖amp v t u s‖ ^ 2 : ℝ) : ℂ) = amp v t u s * (starRingEnd ℂ) (amp v t u s) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2]; unfold amp
  rw [map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul]; congr 1
  have : Complex.exp ((s * (t i - t j) : ℝ) * Complex.I)
      = Complex.exp ((s * t i : ℝ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((s * t j : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this, map_mul, map_mul, Complex.conj_ofReal]; push_cast; ring

lemma GG_eq (v t : ι → ℝ) (u : ι → ℂ) (w : ℝ) : GG v t u w
    = ∑ i, ∑ j, v i * v j * (Real.cos (w * (t i - t j)) * (u i * (starRingEnd ℂ) (u j)).re) := by
  unfold GG
  rw [sq_amp, sq_amp, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hre : ∀ (a : ℝ) (z : ℂ), (Complex.exp ((a : ℂ) * Complex.I) * z).re
      = Real.cos a * z.re - Real.sin a * z.im := fun a z => by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hre, hre, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

lemma GG_bdd (v t : ι → ℝ) (u : ι → ℂ) (w : ℝ) : ‖GG v t u w‖ ≤ (∑ i, |v i| * ‖u i‖) ^ 2 := by
  have h : ∀ s, ‖amp v t u s‖ ≤ ∑ i, |v i| * ‖u i‖ := fun s => by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_of_nonneg (GG_nonneg _ _ _ _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h w) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h (-w)) 2
  unfold GG; linarith

lemma GG_int {T : ℝ → ℝ} (h : Integrable T) (v t : ι → ℝ) (u : ι → ℂ) : Integrable fun w => T w * GG v t u w :=
  mul_bdd h (GG_cont v t u) _ fun w => GG_bdd v t u w

/-- the form of the kernel `K(t_i - t_j) Re(u_i ū_j)`; with `u_i = e^{ikθ_i}` it is `K(t-t') cos k(θ-θ')` -/
noncomputable def QF (K : ℝ → ℝ) (v t : ι → ℝ) (u : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (K (t i - t j) * (u i * (starRingEnd ℂ) (u j)).re)

theorem QF_eq {K T : ℝ → ℝ} (h : HasTr K T) (v t : ι → ℝ) (u : ι → ℂ) :
    QF K v t u = 1 / (2 * π) * ∫ w, T w * GG v t u w := by
  have e : ∀ w, T w * GG v t u w
      = ∑ i, ∑ j, v i * v j * (u i * (starRingEnd ℂ) (u j)).re * (T w * Real.cos (w * (t i - t j))) := fun w => by
    rw [GG_eq, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (cos_int h.int _).const_mul _, mul_sum]
  unfold QF
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (cos_int h.int _).const_mul _, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_left, h.eq]; ring

/-- A nonnegative integrable transform gives a positive semidefinite form. -/
theorem QF_nonneg {K T : ℝ → ℝ} (h : HasTr K T) (hT : ∀ᵐ w, 0 ≤ T w) (v t : ι → ℝ) (u : ι → ℂ) :
    0 ≤ QF K v t u := by
  rw [QF_eq h]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [hT] with w hw using mul_nonneg hw (GG_nonneg _ _ _ _)

lemma sq_aux {l T : ℝ} (hl : 0 < l) (hT : 0 < T) (A B : ℝ) :
    A * B * 2 ≤ l * (A ^ 2 / T) + T * B ^ 2 / l := by
  have h : l * (A ^ 2 / T) + T * B ^ 2 / l - A * B * 2 = (l * A - T * B) ^ 2 / (l * T) := by
    field_simp; ring
  have : 0 ≤ (l * A - T * B) ^ 2 / (l * T) := by positivity
  linarith

/-- The inequality before eq:moments: `|∑ v_i χ(t_i) u_i|² ≤ 𝒟 · (1/2π) ∫ χ̂²/T`. -/
theorem window {K T χ X : ℝ → ℝ} (h : HasTr K T) (hχ : HasTr χ X) (hT : ∀ᵐ w, 0 < T w)
    (hV : Integrable fun w => X w ^ 2 / T w) (v t : ι → ℝ) (u : ι → ℂ) :
    ‖∑ i, ((v i * χ (t i) : ℝ) : ℂ) * u i‖ ^ 2 ≤ (1 / (2 * π) * ∫ w, X w ^ 2 / T w) * QF K v t u := by
  have hpi := Real.pi_pos
  set M : ℝ := ∑ i, |v i| * ‖u i‖ with hM
  have ab : ∀ s, ‖amp v t u s‖ ≤ M := fun s => by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- the amplitude as an integral
  let H : ℝ → ℂ := fun w => (amp v t u w + amp v t u (-w)) / 2
  have Hc : Continuous H := by
    have := amp_cont v t u; fun_prop
  have Hle : ∀ w, ‖H w‖ ^ 2 ≤ GG v t u w := fun w => by
    have h1 : ‖H w‖ ≤ (‖amp v t u w‖ + ‖amp v t u (-w)‖) / 2 := by
      show ‖(amp v t u w + amp v t u (-w)) / 2‖ ≤ _
      rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    unfold GG; nlinarith [sq_nonneg (‖amp v t u w‖ - ‖amp v t u (-w)‖)]
  have He : ∀ w, H w = ∑ i, ((v i * Real.cos (w * t i) : ℝ) : ℂ) * u i := fun w => by
    show (amp v t u w + amp v t u (-w)) / 2 = _
    unfold amp
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.exp_mul_I, Complex.exp_mul_I, neg_mul]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have key : ∑ i, ((v i * χ (t i) : ℝ) : ℂ) * u i = ((1 / (2 * π) : ℝ) : ℂ) * ∫ w, (X w : ℂ) * H w := by
    have e : ∀ w, (X w : ℂ) * H w = ∑ i, ((X w * Real.cos (w * t i) : ℝ) : ℂ) * ((v i : ℂ) * u i) := fun w => by
      rw [He, mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
    simp_rw [e]
    rw [integral_finset_sum _ fun i _ => ((cos_int hχ.int (t i)).ofReal).mul_const _, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have ho : ∫ w, ((X w * Real.cos (w * t i) : ℝ) : ℂ) = ((∫ w, X w * Real.cos (w * t i) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_mul_right, ho, hχ.eq]; push_cast; ring
  set a := ∫ w, X w ^ 2 / T w with ha
  set b := ∫ w, T w * GG v t u w with hb
  have ha0 : 0 ≤ a := integral_nonneg_of_ae (by filter_upwards [hT] with w hw; positivity)
  have hb0 : 0 ≤ b := integral_nonneg_of_ae (by
    filter_upwards [hT] with w hw using mul_nonneg hw.le (GG_nonneg _ _ _ _))
  have hbi := GG_int h.int v t u
  set S := ‖∫ w, (X w : ℂ) * H w‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  have amgm : ∀ l : ℝ, 0 < l → 2 * S ≤ l * a + b / l := by
    intro l hl
    have h1 : 2 * S ≤ ∫ w, (l * (X w ^ 2 / T w) + (T w * GG v t u w) / l) := by
      have h2 : S ≤ ∫ w, (l * (X w ^ 2 / T w) + (T w * GG v t u w) / l) / 2 := by
        refine norm_integral_le_of_norm_le (((hV.const_mul l).add (hbi.div_const l)).div_const 2) ?_
        filter_upwards [hT] with w hw
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ two_pos]
        have h3 := mul_le_mul_of_nonneg_left (Hle w) hw.le
        have h4 : T w * ‖H w‖ ^ 2 / l ≤ T w * GG v t u w / l := by gcongr
        have h5 := sq_aux hl hw |X w| ‖H w‖
        rw [sq_abs] at h5
        linarith
      rw [integral_div] at h2; linarith
    rwa [integral_add (hV.const_mul l) (hbi.div_const l), integral_mul_left, integral_div] at h1
  have cs : S ^ 2 ≤ a * b := by
    by_contra hn; push_neg at hn
    have hSp : 0 < S := by
      rcases hS0.eq_or_lt with h0 | h0
      · rw [← h0] at hn; nlinarith [mul_nonneg ha0 hb0]
      · exact h0
    have ha1 : 0 < a + b := by
      rcases (add_nonneg ha0 hb0).eq_or_lt with h0 | h0
      · have h1 : a = 0 := by linarith
        have h2 : b = 0 := by linarith
        have := amgm 1 one_pos; rw [h1, h2] at this; norm_num at this; linarith
      · exact h0
    rcases ha0.eq_or_lt with h0 | h0
    · have hbp : 0 < b := by linarith
      have := amgm (b / S) (by positivity)
      rw [← h0, mul_zero, zero_add, div_div_cancel₀ hbp.ne'] at this; linarith
    · have := amgm (S / a) (by positivity)
      rw [div_mul_cancel₀ _ h0.ne', div_div_eq_mul_div] at this
      have h2 : S ≤ b * a / S := by linarith
      rw [le_div_iff₀ hSp] at h2; nlinarith
  rw [key, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), QF_eq h, mul_pow]
  calc _ ≤ (1 / (2 * π)) ^ 2 * (a * b) := by gcongr
    _ = _ := by ring

end Form

/-! ### The transform of `e^{-L|t|}` -/

lemma int_half {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(s * x)) = 1 / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have nrm : ∀ x : ℝ, ‖Complex.exp (-(s * x))‖ = Real.exp (-s.re * x) := fun x => by
    rw [Complex.norm_eq_abs, Complex.abs_exp]; simp
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(Complex.exp (-(s * x)) / s))
      (Complex.exp (-(s * x))) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(s * (x : ℂ))) (-(s * 1)) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s).neg
    have h2 := (h1.cexp.div_const s).neg
    convert h2 using 1; field_simp
  have hi : IntegrableOn (fun x : ℝ => Complex.exp (-(s * x))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ => Real.exp (-s.re * x)) (Set.Ioi 0) := exp_neg_integrableOn_Ioi 0 hs
    exact h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => (nrm x).le)
  have hl : Tendsto (fun x : ℝ => -(Complex.exp (-(s * x)) / s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Complex.exp (-(s * x))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [nrm]
      refine Real.tendsto_exp_atBot.comp ?_
      exact tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (h1.div_const s).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]; simp

lemma exp_int {L : ℝ} (hL : 0 < L) : Integrable fun x : ℝ => Real.exp (-(L * |x|)) := by
  refine (integrable_inv_one_add_sq.const_mul (1 + 2 / L ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ L * |x|)
  have hx : 0 ≤ L * |x| := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _)]
  have h2 : x ^ 2 = (L * |x|) ^ 2 / 2 * (2 / L ^ 2) := by rw [mul_pow, sq_abs]; field_simp
  have h3 : (L * |x|) ^ 2 / 2 * (2 / L ^ 2) ≤ Real.exp (L * |x|) * (2 / L ^ 2) := by gcongr; linarith
  rw [h2]; nlinarith [sq_nonneg (L * |x|)]

lemma fourier_lap {L : ℝ} (hL : 0 < L) (w : ℝ) :
    𝓕 (fun x : ℝ => (Real.exp (-(L * |x|)) : ℂ)) w = ((2 * L / (L ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * w) * Complex.I) • (Real.exp (-(L * |v|)) : ℂ) with hg
  have hgi : Integrable g := by
    refine (exp_int hL).mono' (Continuous.aestronglyMeasurable (by
      simp only [hg, smul_eq_mul]; fun_prop)) (Eventually.of_forall fun v => ?_)
    simp only [hg]
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← intervalIntegral.integral_Iic_add_Ioi hgi.integrableOn hgi.integrableOn (b := 0)]
  have e1 : ∫ v in Set.Ioi (0 : ℝ), g v = 1 / ((L : ℂ) + 2 * π * w * Complex.I) := by
    rw [← int_half (s := (L : ℂ) + 2 * π * w * Complex.I) (by simp [hL])]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    simp only [hg, smul_eq_mul]
    rw [abs_of_pos hv0, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : ∫ v in Set.Iic (0 : ℝ), g v = 1 / ((L : ℂ) - 2 * π * w * Complex.I) := by
    have := integral_comp_neg_Ioi (0 : ℝ) g
    rw [neg_zero] at this
    rw [← this, ← int_half (s := (L : ℂ) - 2 * π * w * Complex.I) (by simp [hL])]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := hv
    simp only [hg, smul_eq_mul]
    rw [abs_neg, abs_of_pos hv0, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  have n1 : (L : ℂ) + 2 * π * w * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; exact hL.ne' this
  have n2 : (L : ℂ) - 2 * π * w * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; exact hL.ne' this
  have n3 : (L : ℂ) ^ 2 + (2 * π * w) ^ 2 = (L + 2 * π * w * Complex.I) * (L - 2 * π * w * Complex.I) := by
    linear_combination ((2 * π * w : ℂ) ^ 2) * Complex.I_sq
  push_cast
  rw [n3]; field_simp; ring

lemma lor_int {L : ℝ} (hL : 0 < L) : Integrable fun w : ℝ => L / (L ^ 2 + w ^ 2) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hL.ne')).const_mul (1 / L)
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only; field_simp; ring

/-- `e^{-L|t|} = (1/2π) ∫ 2L/(L²+w²) cos(wt) dw` -/
theorem exp_tr {L : ℝ} (hL : 0 < L) :
    HasTr (fun t => Real.exp (-(L * |t|))) (fun w => 2 * (L / (L ^ 2 + w ^ 2))) := by
  refine ⟨(lor_int hL).const_mul 2, fun t => ?_⟩
  have h2pi : (2 * π) ≠ 0 := by positivity
  have hF : 𝓕 (fun x : ℝ => (Real.exp (-(L * |x|)) : ℂ))
      = fun w => ((2 * L / (L ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ) := funext fun w => fourier_lap hL w
  have hFr : Integrable fun w : ℝ => 2 * L / (L ^ 2 + (2 * π * w) ^ 2) := by
    refine (((lor_int hL).const_mul 2).comp_mul_left' h2pi).congr (Eventually.of_forall fun w => ?_)
    simp only; ring
  have hinv := Continuous.fourier_inversion (f := fun x : ℝ => (Real.exp (-(L * |x|)) : ℂ)) (by fun_prop)
    (exp_int hL).ofReal (by rw [hF]; exact hFr.ofReal)
  have h := congrFun hinv t
  rw [hF, Real.fourierIntegralInv_eq'] at h
  have hin : ∀ v : ℝ, inner v t = v * t := fun v => by simp [mul_comm]
  simp_rw [hin] at h
  have hr := congrArg Complex.re h
  rw [Complex.ofReal_re] at hr
  rw [← hr]
  have hi : Integrable fun v : ℝ => Complex.exp (((2 * π * (v * t) : ℝ) : ℂ) * Complex.I)
      • ((2 * L / (L ^ 2 + (2 * π * v) ^ 2) : ℝ) : ℂ) := by
    refine hFr.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul hFr.ofReal.1)
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h3 := integral_re hi
  have h4 : (∫ v : ℝ, Complex.exp (((2 * π * (v * t) : ℝ) : ℂ) * Complex.I)
      • ((2 * L / (L ^ 2 + (2 * π * v) ^ 2) : ℝ) : ℂ)).re
      = ∫ v : ℝ, (fun w => 2 * (L / (L ^ 2 + w ^ 2)) * Real.cos (w * t)) (2 * π * v) := by
    refine h3.symm.trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    show (Complex.exp (((2 * π * (v * t) : ℝ) : ℂ) * Complex.I)
      * ((2 * L / (L ^ 2 + (2 * π * v) ^ 2) : ℝ) : ℂ)).re = _
    rw [mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp only; rw [← mul_assoc]; ring
  rw [h4, Measure.integral_comp_mul_left (fun w => 2 * (L / (L ^ 2 + w ^ 2)) * Real.cos (w * t)) (2 * π),
    smul_eq_mul, abs_of_pos (by positivity)]
  ring

end Hub

#print axioms Hub.QF_nonneg
#print axioms Hub.window
#print axioms Hub.exp_tr
