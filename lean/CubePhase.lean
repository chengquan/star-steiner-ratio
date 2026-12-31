/-
CubePhase.lean: `T_k ≥ 0` for `p = 3/2` (Theorem thm:cube): all `w > 0` if `k ≥ 2`, and `w² ≥ 8` if `k = 1`.
As `2p = 3 ≤ 4`, the angles telescope after two steps: `0 ≤ α ≤ h(x₁) + h(x₁+1)`.
-/
import GamLower

open Finset Filter
open scoped Real Topology

namespace Hub

/-- the bound for `α` if `x₂ ≤ x₁ + 2` -/
noncomputable def A2 (y x : ℝ) : ℝ := hh y x + hh y (x + 1)

lemma phase_sum2 {y : ℝ} (hy : 0 < y) {x x' : ℝ} (h1 : x ≤ x') (h2 : x' ≤ x + 2) (h3 : -(3 / 2) ≤ x + x')
    (N : ℕ) : 0 ≤ ∑ j ∈ range N, (hh y (x + j) - hh y (x' + j)) ∧
      ∑ j ∈ range N, (hh y (x + j) - hh y (x' + j)) ≤ A2 y x := by
  constructor
  · refine sum_nonneg fun j _ => sub_nonneg.2 (hh_anti hy ?_)
    have : (0 : ℝ) ≤ j := by positivity
    rw [abs_of_nonneg (by linarith : 0 ≤ x' + j + 3 / 4), abs_le]; constructor <;> linarith
  · have hs : ∑ j ∈ range N, (hh y (x + j) - hh y (x + j + 2))
        = A2 y x - (hh y (x + N) + hh y (x + N + 1)) := by
      induction N with
      | zero => simp [A2]
      | succ N ih =>
        rw [sum_range_succ, ih]; push_cast
        rw [show x + ((N : ℝ) + 1) = x + N + 1 by ring, show x + (N : ℝ) + 1 + 1 = x + N + 2 by ring]; ring
    calc _ ≤ ∑ j ∈ range N, (hh y (x + j) - hh y (x + j + 2)) := by
          refine sum_le_sum fun j _ => sub_le_sub_left (hh_anti hy ?_) _
          have : (0 : ℝ) ≤ j := by positivity
          rw [abs_of_nonneg (by linarith : 0 ≤ x + j + 2 + 3 / 4), abs_le]; constructor <;> linarith
      _ ≤ A2 y x := by
          rw [hs]; linarith [hh_nonneg hy (x + N), hh_nonneg hy (x + N + 1)]

/-- the real part is nonnegative if the angle bound is at most `π/2` -/
theorem re_Sz_nonneg {x x' y : ℝ} (hy : 0 < y) (hx : -1 < x) (h1 : x ≤ x') (h2 : x' ≤ x + 2)
    (h3 : -(3 / 2) ≤ x + x') (hA : A2 y x ≤ π / 2) : 0 ≤ (Sz ⟨x, y⟩ * Sz ⟨x', -y⟩).re := by
  have n1 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  have n2 : (⟨x', -y⟩ : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  have l := (Sz_lim (z := ⟨x, y⟩) hx n1).mul (Sz_lim (z := ⟨x', -y⟩) (hx.trans_le h1) n2)
  have l1 := (Complex.continuous_re.tendsto _).comp l
  refine ge_of_tendsto' l1 fun n => ?_
  simp only [Function.comp]
  set r : ℝ := √π / 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨θ0, θ1⟩ := phase_sum2 hy h1 h2 h3 (n + 1)
  set θ := ∑ j ∈ range (n + 1), (hh y (x + j) - hh y (x' + j))
  have hp : pr ⟨x, y⟩ n * pr ⟨x', -y⟩ n
      = ((∏ j ∈ range (n + 1), ‖(⟨x + j + 3 / 2, y⟩ / ⟨x + j, y⟩ : ℂ)‖
          * ‖(⟨x' + j + 3 / 2, -y⟩ / ⟨x' + j, -y⟩ : ℂ)‖ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I) := by
    have hθ : (((-θ : ℝ) : ℂ) * Complex.I)
        = ∑ j ∈ range (n + 1), (((-hh y (x + j) : ℝ) : ℂ) * Complex.I + ((hh y (x' + j) : ℝ) : ℂ) * Complex.I) := by
      rw [← sum_neg_distrib, Complex.ofReal_sum, sum_mul]
      exact sum_congr rfl fun j _ => by push_cast; ring
    rw [hθ, Complex.exp_sum, Complex.ofReal_prod, ← prod_mul_distrib, pr, pr, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have a1 : (⟨x, y⟩ : ℂ) + j = ⟨x + j, y⟩ := by apply Complex.ext <;> simp
    have a2 : (⟨x', -y⟩ : ℂ) + j = ⟨x' + j, -y⟩ := by apply Complex.ext <;> simp
    have a3 : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) + 3 / 2 = ⟨a + 3 / 2, b⟩ := fun a b => by
      apply Complex.ext <;> norm_num
    rw [a1, a2, a3, a3, Complex.exp_add]
    conv_lhs => rw [factor_up hy, factor_down hy]
    push_cast; ring
  have hq : ((r : ℂ) * pr ⟨x, y⟩ n) * ((r : ℂ) * pr ⟨x', -y⟩ n)
      = ((r * r * ∏ j ∈ range (n + 1), ‖(⟨x + j + 3 / 2, y⟩ / ⟨x + j, y⟩ : ℂ)‖
          * ‖(⟨x' + j + 3 / 2, -y⟩ / ⟨x' + j, -y⟩ : ℂ)‖ : ℝ) : ℂ) * Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_mul (r * r)]; push_cast at hp ⊢; linear_combination (r : ℂ) * r * hp
  have hR : 0 ≤ r * r * ∏ j ∈ range (n + 1), ‖(⟨x + j + 3 / 2, y⟩ / ⟨x + j, y⟩ : ℂ)‖
          * ‖(⟨x' + j + 3 / 2, -y⟩ / ⟨x' + j, -y⟩ : ℂ)‖ :=
    mul_nonneg (mul_nonneg hr0 hr0) (prod_nonneg fun j _ => by positivity)
  rw [hq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  exact mul_nonneg hR (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], θ1.trans hA⟩)

/-- the angle bound is at most `π/2` if the real part `P` of the two factors is nonnegative -/
lemma A2_le {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : -(1 / 2) ≤ x)
    (hP : 0 ≤ (x * (x + 3 / 2) + y ^ 2) * ((x + 1) * (x + 1 + 3 / 2) + y ^ 2) - 9 / 4 * y ^ 2) :
    A2 y x ≤ π / 2 := by
  have hn : ∀ a : ℝ, 0 < ‖(⟨a, y⟩ : ℂ)‖ := fun a => norm_pos_iff.2 (im_ne hy)
  have h := congrArg Complex.re (congrArg₂ (· * ·) (conj_prod hy x) (conj_prod hy (x + 1)))
  simp only at h
  have e : ∀ (a b s t : ℝ), ((a : ℂ) * Complex.exp ((s : ℂ) * Complex.I) * ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      = ((a * b : ℝ) : ℂ) * Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) := fun a b s t => by
    push_cast; rw [add_mul, Complex.exp_add]; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, show -hh y x + -hh y (x + 1) = -A2 y x by unfold A2; ring,
    Real.cos_neg] at h
  have h1 : 0 ≤ Real.cos (A2 y x) := by
    have p1 := hn (x + 3 / 2); have p2 := hn x; have p3 := hn (x + 1 + 3 / 2); have p4 := hn (x + 1)
    refine nonneg_of_mul_nonneg_right (a := ‖(⟨x + 3 / 2, y⟩ : ℂ)‖ * ‖(⟨x, y⟩ : ℂ)‖
      * (‖(⟨x + 1 + 3 / 2, y⟩ : ℂ)‖ * ‖(⟨x + 1, y⟩ : ℂ)‖)) ?_ (by positivity)
    rw [← h]; refine hP.trans (le_of_eq ?_)
    simp only [Complex.mul_re]; ring
  by_contra hc
  push_neg at hc
  have b1 : hh y x < π := by
    unfold hh; linarith [Real.arctan_lt_pi_div_two ((x + 3 / 2) / y), Real.neg_pi_div_two_lt_arctan (x / y)]
  have b2 : hh y (x + 1) < π / 2 := by
    unfold hh
    have : 0 ≤ Real.arctan ((x + 1) / y) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (div_nonneg (by linarith) hy.le)
    linarith [Real.arctan_lt_pi_div_two ((x + 1 + 3 / 2) / y)]
  have := Real.cos_neg_of_pi_div_two_lt_of_lt hc (by unfold A2; linarith)
  linarith

lemma A2_ge2 {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 0 ≤ x) : A2 y x ≤ π / 2 := by
  refine le_trans ?_ (A2_le hy (x := 0) (by norm_num) (by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]))
  unfold A2
  exact add_le_add (hh_anti hy (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith))
    (hh_anti hy (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith))

lemma TT_of_A2 {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : 0 < w) (hA : A2 (w / 2) (((k : ℝ) - 1 / 2 - 1.5) / 2) ≤ π / 2) :
    0 ≤ TT k 1.5 w := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 0 < w / 2 := by linarith
  have i1 : (z1 k 1.5 w).im ≠ 0 := hy.ne'
  have i2 : (z2 k 1.5 w).im ≠ 0 := by show -(w / 2) ≠ 0; linarith
  rw [TT_eq hk (NP_of_im i1) (NP_of_im i2)]
  refine mul_nonneg (by have := Real.pi_pos; positivity) ?_
  exact re_Sz_nonneg hy (by linarith) (by linarith) (by linarith) (by linarith) hA

/-- waves `k ≥ 2` -/
theorem TT2_nonneg {k : ℕ} (hk : 2 ≤ k) {w : ℝ} (hw : 0 < w) : 0 ≤ TT k 1.5 w := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact TT_of_A2 (by omega) hw (A2_ge2 (by linarith) (by linarith))

/-- the wave `k = 1` for `w² ≥ 8` (paper: `w² ≥ 6`) -/
theorem TT1_nonneg {w : ℝ} (hw : 0 < w) (h8 : 8 ≤ w ^ 2) : 0 ≤ TT 1 1.5 w := by
  refine TT_of_A2 le_rfl hw ?_
  rw [show (((1 : ℕ) : ℝ) - 1 / 2 - 1.5) / 2 = -(1 / 2) by norm_num]
  refine A2_le (by linarith) le_rfl ?_
  have e : (-(1 / 2) * (-(1 / 2) + 3 / 2) + (w / 2) ^ 2) * ((-(1 / 2) + 1) * (-(1 / 2) + 1 + 3 / 2) + (w / 2) ^ 2)
      - 9 / 4 * (w / 2) ^ 2 = (w ^ 2 - 8) * (w ^ 2 + 1) / 16 := by ring
  rw [e]
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)

end Hub

#print axioms Hub.TT2_nonneg
#print axioms Hub.TT1_nonneg
