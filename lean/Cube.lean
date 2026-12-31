/-
Cube.lean: Theorem thm:cube of the paper: draw a site with probability proportional to `m_i/|p_i-o|³`, where `o` is a best hub
and not a site; the mean cost of the drawn site is at most `1.2733` times the cost of `o`.
The mean identity eq:mean is proved directly for the sites (without mirror points), with `s_i = log |p_i|`, `y_i = m_i/|p_i|`.
-/
import CubeC1
import CubeC2
import Sec5

open Finset MeasureTheory Filter
open scoped Real

namespace Hub.Cube

/-- `K_k(t) = B_k(t) cosh(3t/2)` -/
noncomputable def Kc (k : ℕ) (t : ℝ) : ℝ := Bk k t * Real.cosh (1.5 * t)
/-- `F(t) = 0.196 e^{-t²/4}` -/
noncomputable def Fc (t : ℝ) : ℝ := 0.196 * Real.exp (-(1 / 4 * t ^ 2))

/-! ### the transforms -/

lemma ae_nonneg {T : ℝ → ℝ} (h : ∀ w, 0 < w → 0 ≤ T w) (he : ∀ w, T (-w) = T w) : ∀ᵐ w : ℝ, 0 ≤ T w :=
  ae_even h fun w hw => by rwa [he] at hw

/-- first bracket: `K_1 - cosh t + F` -/
lemma first_tr : HasTr (fun t => Kc 1 t - Real.cosh t + Fc t) (fun w => TT 1 1.5 w + 0.392 * √π * Real.exp (-w ^ 2)) := by
  have h := (gamma_gt 1 le_rfl (p := 1.5) (by norm_num) (by norm_num)).add
    ((gauss_tr (a := 1 / 4) (by norm_num)).smul 0.196)
  refine h.congr (fun t => ?_) (fun w => ?_)
  · unfold Kc Fc; rw [ck_one, one_mul]; congr 3; norm_num
  · have e1 : √(π / (1 / 4)) = 2 * √π := by
      rw [show π / (1 / 4) = 2 ^ 2 * π by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [e1, show -(1 / (4 * (1 / 4 : ℝ))) * w ^ 2 = -w ^ 2 by ring]; ring

section
variable {ι : Type} [Fintype ι]

lemma QF_first (v t : ι → ℝ) (u : ι → ℂ) : 0 ≤ QF (fun t => Kc 1 t - Real.cosh t + Fc t) v t u :=
  QF_nonneg first_tr (ae_nonneg (fun _ hw => first_nonneg hw) fun w => by rw [TT_even, neg_sq]) v t u

/-- a positive constant is positive definite -/
lemma QF_const {c : ℝ} (hc : 0 ≤ c) (v t : ι → ℝ) (u : ι → ℂ) : 0 ≤ QF (fun _ => c) v t u := by
  have h : QF (fun _ => c) v t u
      = c * ((∑ i, (v i : ℂ) * u i) * (starRingEnd ℂ) (∑ j, (v j : ℂ) * u j)).re := by
    unfold QF; rw [map_sum, sum_mul_sum, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, re_mul4]; ring
  rw [h, Complex.mul_conj, Complex.ofReal_re]
  exact mul_nonneg hc (Complex.normSq_nonneg _)

/-- the waves `k ≥ 2` -/
lemma QF_high {k : ℕ} (hk : 2 ≤ k) (v t : ι → ℝ) (u : ι → ℂ) : 0 ≤ QF (Kc k) v t u := by
  have hT : ∀ᵐ w : ℝ, 0 ≤ TT k 1.5 w := ae_nonneg (fun _ hw => TT2_nonneg hk hw) (TT_even k 1.5)
  rcases hk.eq_or_lt with h | h
  · subst h
    have h1 := gamma_eq 2 (by norm_num)
    have e : ((2 : ℕ) : ℝ) - 1 / 2 = 1.5 := by norm_num
    rw [e] at h1
    have h2 := QF_nonneg h1 hT v t u
    have h3 := QF_const (show (0 : ℝ) ≤ 1 / 8 by norm_num) v t u
    have e2 : Kc 2 = fun t => (Bk 2 t * Real.cosh (1.5 * t) - 1 / 2 * ck 2 0) + 1 / 8 := by
      funext t; unfold Kc; rw [ck_two]; ring
    rw [e2, QF_add]; exact add_nonneg h2 h3
  · have hk1 : (3 : ℝ) ≤ k := by exact_mod_cast h
    exact QF_nonneg (gamma_lt k (by omega) (by norm_num) (by linarith)) hT v t u

variable {x t : ι → ℝ} {e : ι → ℂ}

/-- the sum over all waves, eq:pair -/
lemma waves2 (he : ∀ i, ‖e i‖ = 1) : HasSum (fun k : ℕ => QF (Kc (k + 1)) x t (fun i => e i ^ (k + 1)))
    (∑ i, ∑ j, x i * x j * (Real.cosh (1.5 * (t i - t j))
      * (EE (t i - t j) - Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))))) := by
  unfold QF
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  have h := (pair_series (t i - t j) (unit_mul5 he i j)).mul_left (x i * x j * Real.cosh (1.5 * (t i - t j)))
  convert h using 1
  · funext k; unfold Kc; rw [map_pow, ← mul_pow]; ring
  · ring

lemma numC2' (d : ℝ) : 0.196 * Real.cosh d - Fc d ≤ 1.2733 * Real.cosh (2 * d) - EE d * Real.cosh (1.5 * d) := by
  have h := numC2 (abs_nonneg d)
  have e1 : EE |d| = EE d := by unfold EE; rw [abs_abs]
  rw [sq_abs, Real.cosh_abs, e1, show 2 * |d| = |2 * d| by rw [abs_mul, abs_two], Real.cosh_abs,
    show 1.5 * |d| = |1.5 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.5)], Real.cosh_abs] at h
  unfold Fc; linarith

lemma second_nonneg (d : ℝ) : 0 ≤ 0.196 * Real.cosh d - Fc d := by
  have h1 := Real.one_le_cosh d
  have h2 : Real.exp (-(1 / 4 * d ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sq_nonneg d])
  unfold Fc; linarith

/-- the form in eq:mean is at most `0` -/
theorem mean_form (hx : ∀ i, 0 ≤ x i) (he : ∀ i, ‖e i‖ = 1) (hf : QF Real.cosh x t e = 0) :
    ∑ i, ∑ j, x i * x j * (Real.cosh (1.5 * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - 1.2733 * Real.cosh (2 * (t i - t j))) ≤ 0 := by
  have hw := waves2 (x := x) (t := t) he
  have h1 := sum_le_hasSum (range 1) (fun k hk => QF_high (k := k + 1) (by
    have := mt mem_range.2 hk; omega) x t (fun i => e i ^ (k + 1))) hw
  simp only [sum_range_one, zero_add, pow_one] at h1
  have e1 : Kc 1 = fun d => (Kc 1 d - Real.cosh d + Fc d) + (0.804 * Real.cosh d + (0.196 * Real.cosh d - Fc d)) := by
    funext d; ring
  have h2 : QF (Kc 1) x t e = QF (fun d => Kc 1 d - Real.cosh d + Fc d) x t e
      + (0.804 * QF Real.cosh x t e + QF (fun d => 0.196 * Real.cosh d - Fc d) x t e) := by
    conv_lhs => rw [e1]
    rw [QF_add (fun d => Kc 1 d - Real.cosh d + Fc d) (fun d => 0.804 * Real.cosh d + (0.196 * Real.cosh d - Fc d)),
      QF_add (fun d => 0.804 * Real.cosh d) (fun d => 0.196 * Real.cosh d - Fc d), QF_smul 0.804 Real.cosh]
  rw [hf, mul_zero, zero_add] at h2
  have h3 := QF_first x t e
  have h4 := QF_abs (t := t) hx he (fun d => 0.196 * Real.cosh d - Fc d) 1
  simp only [pow_one] at h4
  have h5 : DS x t (fun d => |0.196 * Real.cosh d - Fc d|)
      ≤ DS x t (fun d => 1.2733 * Real.cosh (2 * d) - EE d * Real.cosh (1.5 * d)) :=
    DS_mono hx fun d => by rw [abs_of_nonneg (second_nonneg d)]; exact numC2' d
  have h6 : ∑ i, ∑ j, x i * x j * (Real.cosh (1.5 * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - 1.2733 * Real.cosh (2 * (t i - t j)))
      = -DS x t (fun d => 1.2733 * Real.cosh (2 * d) - EE d * Real.cosh (1.5 * d))
        - ∑ i, ∑ j, x i * x j * (Real.cosh (1.5 * (t i - t j))
          * (EE (t i - t j) - Wd (t i - t j) (e i * (starRingEnd ℂ) (e j)))) := by
    unfold DS; rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith

/-! ### the sites -/

/-- the case `o = 0` -/
theorem cube_zero {P : ι → ℂ} {m : ι → ℝ} (hm : ∀ i, 0 < m i) (hP : ∀ i, P i ≠ 0)
    (hub : ∑ i, (m i / ‖P i‖ : ℝ) • P i = 0) :
    ∑ i, m i / ‖P i‖ ^ 3 * (cost P m (P i) - 1.2733 * cost P m 0) ≤ 0 := by
  have hr : ∀ i, 0 < ‖P i‖ := fun i => norm_pos_iff.2 (hP i)
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, ∀ i, ‖P i‖ = Real.exp (s i) := ⟨fun i => Real.log ‖P i‖, fun i => (Real.exp_log (hr i)).symm⟩
  obtain ⟨e, he, hX⟩ : ∃ e : ι → ℂ, (∀ i, ‖e i‖ = 1) ∧ ∀ i, P i = (Real.exp (s i) : ℂ) * e i := by
    refine ⟨fun i => P i / (‖P i‖ : ℝ), fun i => ?_, fun i => ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (hr i).ne']
    · have h0 : ((‖P i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
      rw [← hs]; exact (mul_div_cancel₀ _ h0).symm
  set x : ι → ℝ := fun i => m i * Real.exp (-s i) with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => (mul_pos (hm i) (Real.exp_pos _)).le
  have hf : QF Real.cosh x s e = 0 := by
    have h1 : ∑ i, ((x i * Real.exp (s i) : ℝ) : ℂ) * e i = 0 := by
      rw [← hub]; refine sum_congr rfl fun i _ => ?_
      rw [hs, Complex.real_smul, hX i, ← mul_assoc, ← Complex.ofReal_mul]; congr 2
      simp only [hx]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    have h2 : ∑ i, ∑ j, x i * x j * (Real.exp (s i - s j) * (e i * (starRingEnd ℂ) (e j)).re) = 0 := by
      have h3 := congrArg Complex.re (congrArg (fun z : ℂ => z *
        (starRingEnd ℂ) (∑ j, ((x j * Real.exp (-s j) : ℝ) : ℂ) * e j)) h1)
      simp only [zero_mul, Complex.zero_re] at h3
      rw [← h3, map_sum, sum_mul_sum, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, re_mul4, sub_eq_add_neg, Real.exp_add]; ring
    rw [← h2, sum_symm (fun i j => x i * x j * (Real.exp (s i - s j) * (e i * (starRingEnd ℂ) (e j)).re))]
    unfold QF
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h4 : (e j * (starRingEnd ℂ) (e i)).re = (e i * (starRingEnd ℂ) (e j)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [h4, Real.cosh_eq, neg_sub]; ring
  refine le_trans (le_of_eq ?_) (mean_form hx0 he hf)
  have h1 : ∀ i, m i / ‖P i‖ ^ 3 * (cost P m (P i) - 1.2733 * cost P m 0) = ∑ j, x i * x j
      * (Real.exp (-(1.5 * (s i - s j))) * Wd (s i - s j) (e i * (starRingEnd ℂ) (e j))
        - 1.2733 * Real.exp (-(2 * (s i - s j)))) := fun i => by
    unfold cost
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e0 : m i / ‖P i‖ ^ 3 = m i * Real.exp (-(3 * s i)) := by
      rw [hs, ← Real.exp_nat_mul, Real.exp_neg, div_eq_mul_inv]; norm_num
    have e1 : Real.exp (-(3 * s i)) * Real.exp ((s i + s j) / 2)
        = Real.exp (-s i) * Real.exp (-s j) * Real.exp (-(1.5 * (s i - s j))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(3 * s i)) * Real.exp (s j)
        = Real.exp (-s i) * Real.exp (-s j) * Real.exp (-(2 * (s i - s j))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e0, sub_zero, hs j, hX i, hX j, pair_eq (s i) (s j) (he i) (he j)]
    simp only [hx]
    linear_combination (m i * m j * Wd (s i - s j) (e i * (starRingEnd ℂ) (e j))) * e1 - (m i * m j * 1.2733) * e2
  simp only [h1]
  rw [sum_symm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h3 := Wd_symm (s i - s j) (e i) (e j)
  rw [neg_sub] at h3
  rw [h3, Real.cosh_eq, Real.cosh_eq, show -(1.5 * (s j - s i)) = 1.5 * (s i - s j) by ring,
    show -(2 * (s j - s i)) = 2 * (s i - s j) by ring]
  ring

end

end Hub.Cube

/-- **Theorem thm:cube.** The sites need not be distinct. -/
theorem Hub.cubeRule {ι : Type} [Fintype ι] (p : ι → ℂ) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (o : ℂ) (ho : ∀ y, cost p m o ≤ cost p m y) (hs : ∀ i, p i ≠ o) :
    (∑ i, m i / ‖p i - o‖ ^ 3 * cost p m (p i)) / (∑ i, m i / ‖p i - o‖ ^ 3) ≤ 1.2733 * cost p m o := by
  have h0 : ∀ i, p i - o ≠ 0 := fun i => sub_ne_zero.2 (hs i)
  have h := Hub.Cube.cube_zero hm h0 (balance_of_bestHub _ m hm h0 fun y => by
    rw [cost_translate, cost_translate, zero_add]; exact ho _)
  simp only [cost_translate, zero_add, sub_add_cancel] at h
  refine div_le_of_le_mul₀ (sum_nonneg fun i _ => div_nonneg (hm i).le (by positivity))
    (mul_nonneg (by norm_num) (cost_nonneg p m hm o)) ?_
  rw [mul_sum, ← sub_nonpos, ← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  ring

#print axioms Hub.cubeRule
