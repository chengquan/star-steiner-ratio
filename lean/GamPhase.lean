/-
GamPhase.lean: the angle α of eq:alpha without continuous branches, and lower bounds for T_k.
S(z) is the limit of products of (z+j+3/2)/(z+j); each factor has the angle -h(x+j, y).
For p ≤ 3 the sum of the angles telescopes: 0 ≤ α ≤ h(x₁) + h(x₁+1) + h(x₁+2).
-/
import GamSize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Finset Filter
open scoped Real Topology

namespace Hub

/-- angle of `(x+iy)/(x+3/2+iy)`, `y > 0` -/
noncomputable def hh (y x : ℝ) : ℝ := Real.arctan ((x + 3 / 2) / y) - Real.arctan (x / y)

lemma polar {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (⟨x, y⟩ : ℂ) = ‖(⟨x, y⟩ : ℂ)‖ * Complex.exp (((π / 2 - Real.arctan (x / y) : ℝ) : ℂ) * Complex.I) := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = y * √(1 + (x / y) ^ 2) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  have hs : √(1 + (x / y) ^ 2) ≠ 0 := by positivity
  rw [hn]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub, Real.sin_arctan]
    field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub, Real.cos_arctan]
    field_simp

lemma factor_up {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (⟨x + 3 / 2, y⟩ / ⟨x, y⟩ : ℂ)
      = ‖(⟨x + 3 / 2, y⟩ / ⟨x, y⟩ : ℂ)‖ * Complex.exp (((-hh y x : ℝ) : ℂ) * Complex.I) := by
  have h1 : ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; exact hy.ne' this
  rw [norm_div]
  conv_lhs => rw [polar hy (x + 3 / 2), polar hy x]
  have h2 : (((-hh y x : ℝ) : ℂ) * Complex.I) = ((π / 2 - Real.arctan ((x + 3 / 2) / y) : ℝ) : ℂ) * Complex.I
      - ((π / 2 - Real.arctan (x / y) : ℝ) : ℂ) * Complex.I := by unfold hh; push_cast; ring
  rw [h2, Complex.exp_sub]
  have h3 : ((‖(⟨x, y⟩ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
  have h4 := Complex.exp_ne_zero (((π / 2 - Real.arctan (x / y) : ℝ) : ℂ) * Complex.I)
  push_cast
  field_simp

lemma factor_down {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (⟨x + 3 / 2, -y⟩ / ⟨x, -y⟩ : ℂ)
      = ‖(⟨x + 3 / 2, -y⟩ / ⟨x, -y⟩ : ℂ)‖ * Complex.exp (((hh y x : ℝ) : ℂ) * Complex.I) := by
  have h := congrArg (starRingEnd ℂ) (factor_up hy x)
  have e : ∀ a : ℝ, (starRingEnd ℂ) (⟨a, y⟩ : ℂ) = ⟨a, -y⟩ := fun a => rfl
  have e2 : (⟨x + 3 / 2, -y⟩ / ⟨x, -y⟩ : ℂ) = (starRingEnd ℂ) (⟨x + 3 / 2, y⟩ / ⟨x, y⟩ : ℂ) := by
    rw [map_div₀, e, e]
  rw [e2, RCLike.norm_conj, h, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

/-! ### `h` depends on `|x + 3/4|` only and decreases -/

lemma hh_anti0 {y : ℝ} (hy : 0 < y) {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') :
    hh y (c' - 3 / 4) ≤ hh y (c - 3 / 4) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun c => hh y (c - 3 / 4))
      (1 / (1 + ((x + 3 / 4) / y) ^ 2) * (1 / y) - 1 / (1 + ((x - 3 / 4) / y) ^ 2) * (1 / y)) x := by
    intro x
    have h1 : HasDerivAt (fun c : ℝ => (c + 3 / 4) / y) (1 / y) x :=
      ((hasDerivAt_id x).add_const _).div_const y
    have h2 : HasDerivAt (fun c : ℝ => (c - 3 / 4) / y) (1 / y) x :=
      ((hasDerivAt_id x).sub_const _).div_const y
    have := h1.arctan.sub h2.arctan
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_)
    simp only [hh, Pi.sub_apply]; congr 3; ring
  have := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) (f := fun c => hh y (c - 3 / 4))
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      rw [(hd x).deriv, sub_nonpos]
      refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
      rw [div_pow, div_pow]
      have : (x - 3 / 4) ^ 2 / y ^ 2 ≤ (x + 3 / 4) ^ 2 / y ^ 2 := by
        gcongr ?_ / _; nlinarith
      linarith)
  exact this hc (hc.trans h) h

lemma hh_even (y c : ℝ) : hh y (-c - 3 / 4) = hh y (c - 3 / 4) := by
  unfold hh
  rw [show (-c - 3 / 4 + 3 / 2) / y = -((c - 3 / 4) / y) by ring,
    show (-c - 3 / 4) / y = -((c - 3 / 4 + 3 / 2) / y) by ring, Real.arctan_neg, Real.arctan_neg]
  ring

lemma hh_anti {y : ℝ} (hy : 0 < y) {x x' : ℝ} (h : |x + 3 / 4| ≤ |x' + 3 / 4|) : hh y x' ≤ hh y x := by
  have key : ∀ x, hh y x = hh y (|x + 3 / 4| - 3 / 4) := fun x => by
    rcases abs_choice (x + 3 / 4) with e | e <;> rw [e]
    · congr 1; ring
    · rw [hh_even]; congr 1; ring
  rw [key x, key x']
  exact hh_anti0 hy (abs_nonneg _) h

lemma hh_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 ≤ hh y x := by
  unfold hh; rw [sub_nonneg]
  exact Real.arctan_strictMono.monotone (by gcongr; linarith)

/-- the bound for `α` -/
noncomputable def AA (y x : ℝ) : ℝ := hh y x + hh y (x + 1) + hh y (x + 2)

lemma AA_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 ≤ AA y x :=
  add_nonneg (add_nonneg (hh_nonneg hy _) (hh_nonneg hy _)) (hh_nonneg hy _)

lemma phase_sum {y : ℝ} (hy : 0 < y) {x x' : ℝ} (h1 : x ≤ x') (h2 : x' ≤ x + 3) (h3 : -(3 / 2) ≤ x + x')
    (N : ℕ) : 0 ≤ ∑ j ∈ range N, (hh y (x + j) - hh y (x' + j)) ∧
      ∑ j ∈ range N, (hh y (x + j) - hh y (x' + j)) ≤ AA y x := by
  constructor
  · refine sum_nonneg fun j _ => sub_nonneg.2 (hh_anti hy ?_)
    have : (0 : ℝ) ≤ j := by positivity
    rw [abs_of_nonneg (by linarith : 0 ≤ x' + j + 3 / 4), abs_le]; constructor <;> linarith
  · have hs : ∑ j ∈ range N, (hh y (x + j) - hh y (x + j + 3))
        = AA y x - (hh y (x + N) + hh y (x + N + 1) + hh y (x + N + 2)) := by
      induction N with
      | zero => simp [AA]
      | succ N ih =>
        rw [sum_range_succ, ih]; push_cast
        rw [show x + ((N : ℝ) + 1) = x + N + 1 by ring, show x + (N : ℝ) + 1 + 1 = x + N + 2 by ring,
          show x + (N : ℝ) + 1 + 2 = x + N + 3 by ring]; ring
    calc _ ≤ ∑ j ∈ range N, (hh y (x + j) - hh y (x + j + 3)) := by
          refine sum_le_sum fun j _ => sub_le_sub_left (hh_anti hy ?_) _
          have : (0 : ℝ) ≤ j := by positivity
          rw [abs_of_nonneg (by linarith : 0 ≤ x + j + 3 + 3 / 4), abs_le]; constructor <;> linarith
      _ ≤ AA y x := by
          rw [hs]
          linarith [hh_nonneg hy (x + N), hh_nonneg hy (x + N + 1), hh_nonneg hy (x + N + 2)]

/-! ### Limit of products -/

noncomputable def pr (z : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range (n + 1), (z + j + 3 / 2) / (z + j)

lemma Sz_lim {z : ℂ} (hz : -1 < z.re) (h0 : z ≠ 0) :
    Tendsto (fun n : ℕ => ((√π / 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * pr z n) atTop (𝓝 (Sz z)) := by
  have g : Complex.Gamma (z + 3 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num; linarith)
  have h1 := ((Complex.GammaSeq_tendsto_Gamma z).div (Complex.GammaSeq_tendsto_Gamma (z + 3 / 2)) g).const_mul
    ((√π / 2 : ℝ) : ℂ)
  have h2 : ((√π / 2 : ℝ) : ℂ) * (Complex.Gamma z / Complex.Gamma (z + 3 / 2)) = Sz z := by
    rw [← mul_div_assoc, div_eq_iff g, Sz_Gamma hz h0]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have p1 : ∏ j ∈ range (n + 1), (z + j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => NP_of_re' hz h0 j
  have p2 : ∏ j ∈ range (n + 1), (z + 3 / 2 + j) ≠ 0 := prod_ne_zero_iff.2 fun j _ =>
    NP_of_re (by norm_num; linarith) j
  have e : (((n : ℝ) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) = (n : ℂ) ^ (-(3 / 2) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have e2 : (n : ℂ) ^ (z + 3 / 2) = (n : ℂ) ^ z * (n : ℂ) ^ (3 / 2 : ℂ) := Complex.cpow_add _ _ hn0
  have e3 : (n : ℂ) ^ (-(3 / 2) : ℂ) = ((n : ℂ) ^ (3 / 2 : ℂ))⁻¹ := Complex.cpow_neg _ _
  have c1 : (n : ℂ) ^ z ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn0]
  have c2 : (n : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn0]
  have e4 : pr z n = (∏ j ∈ range (n + 1), (z + 3 / 2 + j)) / ∏ j ∈ range (n + 1), (z + j) := by
    unfold pr; rw [← prod_div_distrib]; exact prod_congr rfl fun j _ => by rw [add_right_comm]
  simp only [Pi.div_apply]
  rw [Complex.GammaSeq, Complex.GammaSeq, Complex.ofReal_mul _ ((n : ℝ) ^ _), e, e2, e3, e4]
  generalize ∏ j ∈ range (n + 1), (z + 3 / 2 + (j : ℂ)) = P2 at p2 ⊢
  generalize ∏ j ∈ range (n + 1), (z + (j : ℂ)) = P1 at p1 ⊢
  generalize (n : ℂ) ^ z = a at c1 ⊢
  generalize (n : ℂ) ^ (3 / 2 : ℂ) = b at c2 ⊢
  generalize ((√π / 2 : ℝ) : ℂ) = c
  field_simp; ring

/-- Lower bound for the real part, all at once: `T_k` in the form of eq:alpha with `0 ≤ α ≤ A`. -/
theorem re_Sz_mul {x x' y : ℝ} (hy : 0 < y) (hx : -1 < x) (h1 : x ≤ x') (h2 : x' ≤ x + 3)
    (h3 : -(3 / 2) ≤ x + x') (hA : AA y x ≤ π) :
    Real.cos (AA y x) * (‖Sz ⟨x, y⟩‖ * ‖Sz ⟨x', -y⟩‖) ≤ (Sz ⟨x, y⟩ * Sz ⟨x', -y⟩).re := by
  have n1 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  have n2 : (⟨x', -y⟩ : ℂ) ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  have l := (Sz_lim (z := ⟨x, y⟩) hx n1).mul (Sz_lim (z := ⟨x', -y⟩) (hx.trans_le h1) n2)
  have l1 := (Complex.continuous_re.tendsto _).comp l
  have l2 := (l.norm).const_mul (Real.cos (AA y x))
  rw [norm_mul] at l2
  refine le_of_tendsto_of_tendsto l2 l1 (Eventually.of_forall fun n => ?_)
  simp only [Function.comp]
  set r : ℝ := √π / 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨θ0, θ1⟩ := phase_sum hy h1 h2 h3 (n + 1)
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
  rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi θ0 hA θ1) hR

end Hub

#print axioms Hub.re_Sz_mul
