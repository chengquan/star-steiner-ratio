/-
VLowA.lean: preparation for the upper bounds for `V_k`, `6 ≤ k ≤ 60` (at most 1.05 times the true value, 1.007 for k ≥ 12).
`|S(z)|` is bounded below by the recurrence `z S(z) = (z+3/2) S(z+1)`, used m times, and Lemma lem:size at `z+m`;
the bound is log-concave in `w²`, so its tangent at `w² = 1` gives a Gaussian integral.
-/
import GamMoments

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

def gR (t u : ℝ) : ℝ := t ^ 2 + u
/-- `64 |z|⁴|z+1|²` after `m` steps, `t = 2 Re z`, `u = 4 (Im z)²` -/
noncomputable def MR : ℕ → ℝ → ℝ → ℝ
  | 0, t, u => gR t u ^ 2 * gR (t + 2) u
  | m + 1, t, u => (gR t u / gR (t + 3) u) ^ 2 * MR m (t + 2) u
/-- logarithmic derivative at `u = 1` -/
noncomputable def SR : ℕ → ℝ → ℝ
  | 0, t => 2 / gR t 1 + 1 / gR (t + 2) 1
  | m + 1, t => 2 / gR t 1 - 2 / gR (t + 3) 1 + SR m (t + 2)

lemma MR_succ (m : ℕ) (t u : ℝ) : MR (m + 1) t u = (gR t u / gR (t + 3) u) ^ 2 * MR m (t + 2) u := rfl
lemma SR_succ (m : ℕ) (t : ℝ) : SR (m + 1) t = 2 / gR t 1 - 2 / gR (t + 3) 1 + SR m (t + 2) := rfl
lemma gR_pos {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : 0 < gR t u := by unfold gR; positivity
lemma MR_pos : ∀ (m : ℕ) {t u : ℝ}, 0 < t → 0 ≤ u → 0 < MR m t u
  | 0, t, u, ht, hu => by
    unfold MR; exact mul_pos (pow_pos (gR_pos ht hu) 2) (gR_pos (by linarith) hu)
  | m + 1, t, u, ht, hu => by
    rw [MR_succ]
    exact mul_pos (pow_pos (div_pos (gR_pos ht hu) (gR_pos (by linarith) hu)) 2) (MR_pos m (by linarith) hu)

lemma normSq4 (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = gR (2 * x) (4 * y ^ 2) / 4 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_mk]; unfold gR; ring

lemma sz_low : ∀ (m : ℕ) {x y : ℝ}, 0 < x →
    (π / 4) ^ 2 * 64 ≤ ‖Sz ⟨x, y⟩‖ ^ 4 * MR m (2 * x) (4 * y ^ 2)
  | 0, x, y, hx => by
    have hne : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hx.ne' (by simpa using congrArg Complex.re h)
    have h := Sz_lower (z := ⟨x, y⟩) (by show -1 < x; linarith) hne
    have h1 := pow_le_pow_left₀ (by positivity) h 4
    have e1 : (√π / 2) ^ 4 = (π / 4) ^ 2 := by
      have := Real.sq_sqrt Real.pi_pos.le
      calc (√π / 2) ^ 4 = (√π ^ 2 / 4) ^ 2 := by ring
        _ = _ := by rw [this]
    have e2 : (⟨x, y⟩ : ℂ) + 1 = ⟨x + 1, y⟩ := by apply Complex.ext <;> simp
    have e3 : (‖Sz ⟨x, y⟩‖ * (‖(⟨x, y⟩ : ℂ)‖ * √‖(⟨x, y⟩ : ℂ) + 1‖)) ^ 4
        = ‖Sz ⟨x, y⟩‖ ^ 4 * ((‖(⟨x, y⟩ : ℂ)‖ ^ 2) ^ 2 * ‖(⟨x + 1, y⟩ : ℂ)‖ ^ 2) := by
      have := Real.sq_sqrt (norm_nonneg (⟨x + 1, y⟩ : ℂ))
      rw [e2]
      calc _ = ‖Sz ⟨x, y⟩‖ ^ 4 * ((‖(⟨x, y⟩ : ℂ)‖ ^ 2) ^ 2 * (√‖(⟨x + 1, y⟩ : ℂ)‖ ^ 2) ^ 2) := by ring
        _ = _ := by rw [this]
    rw [e1, e3, normSq4, normSq4] at h1
    unfold MR
    rw [show 2 * (x + 1) = 2 * x + 2 by ring] at h1
    linarith
  | m + 1, x, y, hx => by
    have ih := sz_low m (x := x + 1) (y := y) (by linarith)
    have hr := Sz_rec (z := ⟨x, y⟩) (NP_of_re hx)
    have e2 : (⟨x, y⟩ : ℂ) + 1 = ⟨x + 1, y⟩ := by apply Complex.ext <;> simp
    have e3 : (⟨x, y⟩ : ℂ) + 3 / 2 = ⟨x + 3 / 2, y⟩ := by apply Complex.ext <;> simp <;> norm_num
    have h1 := congrArg (fun z : ℂ => (‖z‖ ^ 2) ^ 2) hr
    simp only [norm_mul, mul_pow, e2, e3, normSq4] at h1
    have hu : 0 ≤ 4 * y ^ 2 := by positivity
    have p1 := gR_pos (by linarith : 0 < 2 * x + 3) hu
    rw [show 2 * (x + 3 / 2) = 2 * x + 3 by ring] at h1
    rw [show 2 * (x + 1) = 2 * x + 2 by ring] at ih
    rw [MR_succ]
    refine ih.trans (le_of_eq ?_)
    rw [← mul_assoc]; congr 1
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_pos p1 2).ne']
    linear_combination (-16) * h1

lemma gR_exp {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : gR t u ≤ gR t 1 * exp ((u - 1) * (1 / gR t 1)) := by
  have h := gR_pos ht zero_le_one
  have h1 := Real.add_one_le_exp ((u - 1) * (1 / gR t 1))
  calc gR t u = gR t 1 * ((u - 1) * (1 / gR t 1) + 1) := by field_simp; unfold gR; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h.le
lemma ratio_exp {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) : gR t u / gR (t + 3) u
    ≤ gR t 1 / gR (t + 3) 1 * exp ((u - 1) * (1 / gR t 1 - 1 / gR (t + 3) 1)) := by
  have a := gR_pos ht zero_le_one; have b := gR_pos (by linarith : 0 < t + 3) zero_le_one
  have c := gR_pos (by linarith : 0 < t + 3) hu
  have h1 := Real.add_one_le_exp ((u - 1) * (1 / gR t 1 - 1 / gR (t + 3) 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (div_pos a b).le)
  rw [div_le_iff₀ c]
  have e : gR t 1 / gR (t + 3) 1 * ((u - 1) * (1 / gR t 1 - 1 / gR (t + 3) 1) + 1) * gR (t + 3) u - gR t u
      = (u - 1) ^ 2 * (gR (t + 3) 1 - gR t 1) / gR (t + 3) 1 ^ 2 := by
    have : gR (t + 3) u = gR (t + 3) 1 + (u - 1) := by unfold gR; ring
    have h2 : gR t u = gR t 1 + (u - 1) := by unfold gR; ring
    rw [this, h2]; field_simp; ring
  have : 0 ≤ (u - 1) ^ 2 * (gR (t + 3) 1 - gR t 1) / gR (t + 3) 1 ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by unfold gR; nlinarith)) (sq_nonneg _)
  linarith

lemma MR_exp : ∀ (m : ℕ) {t u : ℝ}, 0 < t → 0 ≤ u → MR m t u ≤ MR m t 1 * exp ((u - 1) * SR m t)
  | 0, t, u, ht, hu => by
    have h1 := pow_le_pow_left₀ (gR_pos ht hu).le (gR_exp ht hu) 2
    have h2 := gR_exp (by linarith : 0 < t + 2) hu
    have h3 := mul_le_mul h1 h2 (gR_pos (by linarith) hu).le (by positivity)
    refine h3.trans (le_of_eq ?_)
    unfold MR SR
    rw [show (u - 1) * (2 / gR t 1 + 1 / gR (t + 2) 1) = (u - 1) * (1 / gR t 1) + (u - 1) * (1 / gR t 1)
      + (u - 1) * (1 / gR (t + 2) 1) by ring, exp_add, exp_add]; ring
  | m + 1, t, u, ht, hu => by
    have h1 := pow_le_pow_left₀ (div_pos (gR_pos ht hu) (gR_pos (by linarith) hu)).le (ratio_exp ht hu) 2
    have h2 := MR_exp m (by linarith : 0 < t + 2) hu
    have h3 := mul_le_mul h1 h2 (MR_pos m (by linarith) hu).le (by positivity)
    rw [MR_succ, MR_succ, SR_succ]
    refine h3.trans (le_of_eq ?_)
    rw [show (u - 1) * (2 / gR t 1 - 2 / gR (t + 3) 1 + SR m (t + 2))
      = (u - 1) * (1 / gR t 1 - 1 / gR (t + 3) 1) + (u - 1) * (1 / gR t 1 - 1 / gR (t + 3) 1)
      + (u - 1) * SR m (t + 2) by ring, exp_add, exp_add]; ring

/-! ### the phase -/
lemma hh_le_c {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 0 < x) : hh y x ≤ 3 / 2 * y / (y ^ 2 + x * (x + 3 / 2)) := by
  have h0 : 0 < 1 + (x + 3 / 2) / y * (x / y) := by positivity
  have e : hh y x = arctan (3 / 2 * y / (y ^ 2 + x * (x + 3 / 2))) := by
    unfold hh
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by rw [mul_neg]; linarith)]
    congr 1
    have : 0 < y ^ 2 + x * (x + 3 / 2) := by positivity
    have hy2 : y ^ 2 ≠ 0 := (pow_pos hy 2).ne'
    have h1 : 1 - (x + 3 / 2) / y * -(x / y) = (y ^ 2 + x * (x + 3 / 2)) / y ^ 2 := by
      rw [eq_div_iff hy2]
      have e : (x + 3 / 2) / y * -(x / y) * y ^ 2 = -((x + 3 / 2) * x) := by
        rw [mul_neg, div_mul_div_comm, ← sq, neg_mul, div_mul_cancel₀ _ hy2]
      rw [sub_mul, e]; ring
    have h2 : (x + 3 / 2) / y + -(x / y) = 3 / 2 * y / y ^ 2 := by
      rw [eq_div_iff hy2]
      have e : (x + 3 / 2) / y * y = x + 3 / 2 := div_mul_cancel₀ _ hy.ne'
      have e' : x / y * y = x := div_mul_cancel₀ _ hy.ne'
      linear_combination y * e - y * e'
    rw [h1, h2, div_div_div_cancel_right₀ hy2]
  have h1 := arctan_sub_le (a := 0) (b := 3 / 2 * y / (y ^ 2 + x * (x + 3 / 2))) (C := 1) (by positivity)
    (fun u _ => by rw [div_le_one (by positivity)]; linarith [sq_nonneg u])
  rw [Real.arctan_zero, sub_zero, sub_zero, one_mul] at h1
  rw [e]; exact h1

/-- `A ≤ a y`, with this `a` -/
noncomputable def akR (x : ℝ) : ℝ :=
  3 / 2 / (x * (x + 3 / 2)) + 3 / 2 / ((x + 1) * (x + 1 + 3 / 2)) + 3 / 2 / ((x + 2) * (x + 2 + 3 / 2))

lemma hh_le_y {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 0 < x) : hh y x ≤ 3 / 2 / (x * (x + 3 / 2)) * y := by
  refine (hh_le_c hy hx).trans ?_
  rw [show 3 / 2 / (x * (x + 3 / 2)) * y = 3 / 2 * y / (x * (x + 3 / 2)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg y])
lemma hh_le_s {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 1.5 ≤ x) : hh y x ≤ 3 / 4 / (x + 0.6) := by
  refine (hh_le_c hy (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have e : 3 / 4 * (y ^ 2 + x * (x + 3 / 2)) - 3 / 2 * y * (x + 0.6) = 3 / 4 * (y - (x + 0.6)) ^ 2 + 3 / 4 * (0.3 * x - 0.36) := by ring
  have := sq_nonneg (y - (x + 0.6))
  linarith

lemma AA_le_y {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 0 < x) : AA y x ≤ akR x * y := by
  have h1 := hh_le_y hy (x := x + 1) (by linarith)
  have h2 := hh_le_y hy (x := x + 2) (by linarith)
  unfold AA akR; rw [add_mul, add_mul]
  exact add_le_add (add_le_add (hh_le_y hy hx) h1) h2
lemma dq {x b c : ℝ} (hb : b ≤ x) (h0 : 0 < b) (hc : 0 ≤ c) (h : 3 / 4 ≤ c * b) : 3 / 4 / x ≤ c :=
  (div_le_iff₀ (h0.trans_le hb)).2 (h.trans (mul_le_mul_of_nonneg_left hb hc))
lemma AA_le_077 {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : 1.55 ≤ x) : AA y x ≤ 0.77 := by
  have x0 : 1.5 ≤ x := by linarith
  have x1 : 1.5 ≤ x + 1 := by linarith
  have x2 : 1.5 ≤ x + 2 := by linarith
  have b0 : 2.15 ≤ x + 0.6 := by linarith
  have b1 : 3.15 ≤ x + 1 + 0.6 := by linarith
  have b2 : 4.15 ≤ x + 2 + 0.6 := by linarith
  have a0 : 3 / 4 / (x + 0.6) ≤ 0.349 := dq b0 (by norm_num) (by norm_num) (by norm_num)
  have a1 : 3 / 4 / (x + 1 + 0.6) ≤ 0.239 := dq b1 (by norm_num) (by norm_num) (by norm_num)
  have a2 : 3 / 4 / (x + 2 + 0.6) ≤ 0.181 := dq b2 (by norm_num) (by norm_num) (by norm_num)
  have n : (0.349 : ℝ) + 0.239 + 0.181 ≤ 0.77 := by norm_num
  have s := add_le_add (add_le_add ((hh_le_s hy x0).trans a0) ((hh_le_s hy x1).trans a1)) ((hh_le_s hy x2).trans a2)
  unfold AA; exact s.trans n

lemma exp_neg_le4 {q : ℝ} (hq : 0 ≤ q) : exp (-q) ≤ 1 / (1 + q + q ^ 2 / 2 + q ^ 3 / 6) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by
    have := Real.sum_le_exp_of_nonneg hq 4
    simpa [sum_range_succ, Nat.factorial] using this)
lemma cos_exp {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 0.77) : exp (-(0.65 * A ^ 2)) ≤ cos A := by
  have hs : A ^ 2 ≤ 0.6 := by nlinarith
  have hs0 := sq_nonneg A
  refine (exp_neg_le4 (by positivity)).trans (le_trans ?_ (Real.one_sub_sq_div_two_le_cos))
  generalize A ^ 2 = s at hs hs0
  rw [div_le_iff₀ (by positivity)]
  have a1 : 0 ≤ (1 - s / 2) * ((0.65 * s) ^ 3 / 6) := mul_nonneg (by linarith) (by positivity)
  have a2 : s * s ≤ 0.6 * 0.6 := mul_le_mul hs hs hs0 (by norm_num)
  have a3 : 0 ≤ s * (0.15 - 0.11375 * s - 0.105625 * (s * s)) := mul_nonneg hs0 (by norm_num at hs a2 ⊢; linarith)
  have e : (1 - s / 2) * (1 + 0.65 * s + (0.65 * s) ^ 2 / 2 + (0.65 * s) ^ 3 / 6)
      = 1 + s * (0.15 - 0.11375 * s - 0.105625 * (s * s)) + (1 - s / 2) * ((0.65 * s) ^ 3 / 6) := by ring
  rw [e]; linarith

end Hub

#print axioms Hub.MR_exp
#print axioms Hub.AA_le_077
