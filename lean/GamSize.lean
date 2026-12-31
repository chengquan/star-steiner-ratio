/-
GamSize.lean: Lemma lem:size (a), in the stronger form |Q(z)| ≥ |z|⁻¹ |z+1|^(-1/2) for all Re z > -1, z ≠ 0.
Proof: Phragmén–Lindelöf for W Γ(W+1/2)²/Γ(W+1)² in the right half plane.
-/
import GamCauchy
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

open Finset Filter Asymptotics
open scoped Real Topology

namespace Hub

/-- `f(W) = W Γ(W+1/2)²/Γ(W+1)²` -/
noncomputable def pf (W : ℂ) : ℂ := W * (Complex.Gamma (W + 1 / 2) / Complex.Gamma (W + 1)) ^ 2

lemma pf_diffCont : DiffContOnCl ℂ pf {z | 0 < z.re} := by
  apply DifferentiableOn.diffContOnCl
  rw [Complex.closure_setOf_lt_re]
  intro W hW
  have hW' : 0 ≤ W.re := hW
  have h1 : DifferentiableAt ℂ (fun W : ℂ => Complex.Gamma (W + 1 / 2)) W := by
    refine DifferentiableAt.comp W (g := Complex.Gamma) (Complex.differentiableAt_Gamma _ fun m h => ?_)
      (by fun_prop)
    have := congrArg Complex.re h; norm_num at this
    have h2 : (0 : ℝ) ≤ m := by positivity
    linarith
  have h2 : DifferentiableAt ℂ (fun W : ℂ => Complex.Gamma (W + 1)) W := by
    refine DifferentiableAt.comp W (g := Complex.Gamma) (Complex.differentiableAt_Gamma _ fun m h => ?_)
      (by fun_prop)
    have := congrArg Complex.re h; simp at this
    have h2 : (0 : ℝ) ≤ m := by positivity
    linarith
  have h3 : Complex.Gamma (W + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact (differentiableAt_id.mul ((h1.div h2 h3).pow 2)).differentiableWithinAt

lemma sqrt_pi_mul : ((√π : ℝ) : ℂ) * (√π : ℝ) = π := by
  exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le

lemma sqrt_pi_ne : ((√π : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'

lemma ratio_eq {W : ℂ} (hW : 0 ≤ W.re) :
    Complex.Gamma (W + 1 / 2) / Complex.Gamma (W + 1) = 2 / (√π : ℝ) * ((W + 1) * Sz (W + 1 / 2)) := by
  have h1 : 0 < (W + 1 / 2).re := by norm_num; linarith
  have h2 : W + 1 / 2 ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h := Sz_Gamma (by linarith : -1 < (W + 1 / 2).re) h2
  have h3 : W + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h4 : Complex.Gamma (W + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [show W + 1 / 2 + 3 / 2 = W + 1 + 1 by ring, Complex.Gamma_add_one _ h3] at h
  have h5 := sqrt_pi_ne
  rw [div_eq_iff h4, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h5]
  push_cast at h ⊢
  linear_combination (-2) * h

lemma Sz_norm_le {v : ℂ} (hv : 1 / 2 ≤ v.re) : ‖Sz v‖ ≤ 2 * ∑' n, |an n| := by
  refine (norm_tsum_le_tsum_norm (Sz_summable v)).trans ?_
  rw [← tsum_mul_left]
  refine tsum_le_tsum (fun n => ?_) (Sz_summable v) (an_summable.mul_left 2)
  have h := Complex.re_le_abs (v + n)
  have h2 : (0 : ℝ) ≤ n := by positivity
  simp only [Complex.add_re, Complex.natCast_re] at h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_eq_abs, div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (an n)]

lemma pf_growth : ∃ c < (2 : ℝ), ∃ B,
    pf =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * Complex.abs z ^ c) := by
  refine ⟨1, by norm_num, 3, ?_⟩
  set K : ℝ := ‖(2 / (√π : ℝ) : ℂ)‖ * (2 * ∑' n, |an n|) with hK
  refine IsBigO.of_bound (K ^ 2) ?_
  refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun W hW => ?_)
  have hW' : 0 < W.re := hW
  have h1 : ‖Complex.Gamma (W + 1 / 2) / Complex.Gamma (W + 1)‖ ≤ K * Real.exp ‖W‖ := by
    rw [ratio_eq hW'.le, norm_mul, norm_mul]
    have h2 : ‖W + 1‖ ≤ Real.exp ‖W‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; exact Real.add_one_le_exp _
    have h3 := Sz_norm_le (v := W + 1 / 2) (by norm_num; linarith)
    calc _ ≤ ‖(2 / (√π : ℝ) : ℂ)‖ * (Real.exp ‖W‖ * (2 * ∑' n, |an n|)) := by gcongr
      _ = _ := by rw [hK]; ring
  have h4 : ‖W‖ ≤ Real.exp ‖W‖ := by linarith [Real.add_one_le_exp ‖W‖]
  rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pf, norm_mul, norm_pow]
  calc _ ≤ Real.exp ‖W‖ * (K * Real.exp ‖W‖) ^ 2 := by gcongr
    _ = K ^ 2 * (Real.exp ‖W‖ * Real.exp ‖W‖ * Real.exp ‖W‖) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Complex.norm_eq_abs]; congr 2; ring

lemma pf_real : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖pf x‖ := by
  refine isBoundedUnder_of_eventually_le (a := 1) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by linarith : 0 < x + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have g1 := Real.Gamma_pos_of_pos hx
  have g2 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
  have g3 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1 / 2)
  rw [show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring, ← Real.mul_rpow g1.le g2.le,
    ← Real.sqrt_eq_rpow] at h1
  have h2 : Real.Gamma (x + 1 / 2) ^ 2 ≤ Real.Gamma x * Real.Gamma (x + 1) := by
    rw [← Real.sq_sqrt (mul_pos g1 g2).le]; gcongr
  have h3 : pf x = ((x * (Real.Gamma (x + 1 / 2) / Real.Gamma (x + 1)) ^ 2 : ℝ) : ℂ) := by
    unfold pf; push_cast [← Complex.Gamma_ofReal]; rfl
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow,
    mul_div_assoc', div_le_one (by positivity)]
  calc _ ≤ x * (Real.Gamma x * Real.Gamma (x + 1)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.Gamma_add_one hx.ne']; ring

lemma norm_mul_conj' (z : ℂ) : ‖z‖ ^ 2 = ‖z * (starRingEnd ℂ) z‖ := by
  rw [norm_mul, RCLike.norm_conj, sq]

lemma pf_imag (x : ℝ) : ‖pf (x * Complex.I)‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [pf]
  have hpi := Real.pi_pos
  have hxI : (x * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hx) Complex.I_ne_zero
  have c1 : (starRingEnd ℂ) (x * Complex.I) = -(x * Complex.I) := by simp
  -- |Γ(1/2+ix)|²
  have a1 : ‖Complex.Gamma (x * Complex.I + 1 / 2)‖ ^ 2 = π / Real.cosh (π * x) := by
    rw [norm_mul_conj', ← Complex.Gamma_conj, map_add, c1,
      show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal],
      show -(x * Complex.I) + 1 / 2 = 1 - (x * Complex.I + 1 / 2 : ℂ) by ring,
      Complex.Gamma_mul_Gamma_one_sub,
      show (π : ℂ) * (x * Complex.I + 1 / 2) = ((π * x : ℝ) : ℂ) * Complex.I + π / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi,
      abs_of_pos (Real.cosh_pos _)]
  have a2 : ‖Complex.Gamma (x * Complex.I + 1)‖ ^ 2 * |Real.sinh (π * x)| = |x| * π := by
    have h1 : Complex.Gamma (x * Complex.I + 1) * Complex.Gamma (1 - x * Complex.I)
        * Complex.sin (π * (x * Complex.I)) = x * Complex.I * π := by
      have hs : Complex.sin (π * (x * Complex.I)) ≠ 0 := by
        rw [show (π : ℂ) * (x * Complex.I) = ((π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.sin_mul_I, ← Complex.ofReal_sinh]
        refine mul_ne_zero ?_ Complex.I_ne_zero
        exact_mod_cast fun h => (mul_ne_zero hpi.ne' hx) (Real.sinh_eq_zero.1 h)
      have := Complex.Gamma_mul_Gamma_one_sub (x * Complex.I)
      rw [Complex.Gamma_add_one _ hxI, mul_assoc (x * Complex.I : ℂ), this]
      field_simp
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul (x * Complex.I : ℂ), norm_mul (x : ℂ), Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi,
      show (π : ℂ) * (x * Complex.I) = ((π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul, norm_mul (((Real.sinh (π * x) : ℝ) : ℂ)),
      Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
    rw [norm_mul_conj', ← Complex.Gamma_conj, map_add, c1, map_one,
      show -(x * Complex.I) + 1 = (1 - x * Complex.I : ℂ) by ring]
    rw [norm_mul]; exact h2
  have h4 : |Real.sinh (π * x)| ≤ Real.cosh (π * x) := by
    rw [abs_le]
    constructor <;> rw [Real.sinh_eq, Real.cosh_eq] <;>
      linarith [Real.exp_pos (π * x), Real.exp_pos (-(π * x))]
  have hc := Real.cosh_pos (π * x)
  have hg : 0 < ‖Complex.Gamma (x * Complex.I + 1)‖ ^ 2 := by
    have : Complex.Gamma (x * Complex.I + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)
    have := norm_pos_iff.2 this; positivity
  rw [pf, norm_mul, norm_pow, norm_div, div_pow, a1, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_div_assoc', div_le_one hg, mul_div_assoc', ← a2,
    div_le_iff₀ hc]
  gcongr

lemma pf_le {W : ℂ} (hW : 0 ≤ W.re) : ‖pf W‖ ≤ 1 :=
  PhragmenLindelof.right_half_plane_of_bounded_on_real pf_diffCont pf_growth pf_real pf_imag hW

/-- Lemma lem:size (a) for `S = (√π/2) Q`, for all `Re z > -1`. -/
theorem Sz_lower {z : ℂ} (hz : -1 < z.re) (h0 : z ≠ 0) :
    √π / 2 ≤ ‖Sz z‖ * (‖z‖ * √‖z + 1‖) := by
  have hW : 0 < (z + 1).re := by simp; linarith
  have h1 := pf_le hW.le
  have h2 := Sz_Gamma hz h0
  have g1 : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hW
  have hp := Real.sqrt_pos.2 Real.pi_pos
  have hw0 : z + 1 ≠ 0 := fun h => by rw [h] at hW; simp at hW
  have g2 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z h0
  rw [pf, Complex.Gamma_add_one _ hw0, show z + 1 + 1 / 2 = z + 3 / 2 by ring] at h1
  set A := ‖Complex.Gamma (z + 3 / 2)‖
  have e1 : ‖Sz z‖ * A * ‖z‖ = √π / 2 * ‖Complex.Gamma (z + 1)‖ := by
    have := congrArg norm h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    rw [g2, norm_mul]; linear_combination ‖z‖ * this
  have p1 : 0 < ‖Complex.Gamma (z + 1)‖ := norm_pos_iff.2 g1
  have p2 : 0 < ‖z + 1‖ := norm_pos_iff.2 hw0
  have e2 : A ≤ ‖Complex.Gamma (z + 1)‖ * √‖z + 1‖ := by
    rw [norm_mul, norm_pow, norm_div, norm_mul, div_pow, mul_div_assoc',
      div_le_one (by positivity)] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt p2.le]
    refine le_of_mul_le_mul_left ?_ p2
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h5 : √π / 2 * ‖Complex.Gamma (z + 1)‖ ≤ ‖Sz z‖ * (‖z‖ * √‖z + 1‖) * ‖Complex.Gamma (z + 1)‖ := by
    rw [← e1]
    calc ‖Sz z‖ * A * ‖z‖ ≤ ‖Sz z‖ * (‖Complex.Gamma (z + 1)‖ * √‖z + 1‖) * ‖z‖ := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h5 p1

end Hub

#print axioms Hub.Sz_lower
