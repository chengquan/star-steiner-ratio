/-
TailA.lean: sums over 60 < k of V_k/k⁴ and ℓ_k/k² (window s₀ = 0.06) by comparison with integrals (midpoint rule).
-/
import VTab
import YSer

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-- midpoint rule for the convex function `x^{-(1+p)}` -/
lemma pw_step {p x : ℝ} (hp : 0 < p) (hx : 1 / 2 < x) :
    x ^ (-(1 + p)) ≤ ((x - 1 / 2) ^ (-p) - (x + 1 / 2) ^ (-p)) / p := by
  have hx0 : 0 < x := by linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc (x - 1 / 2) (x + 1 / 2) := by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  have e := integral_rpow (a := x - 1 / 2) (b := x + 1 / 2) (r := -(1 + p)) (Or.inr ⟨by linarith, h0⟩)
  rw [show -(1 + p) + 1 = -p by ring] at e
  have e2 : ((x - 1 / 2) ^ (-p) - (x + 1 / 2) ^ (-p)) / p = ∫ y in (x - 1 / 2)..(x + 1 / 2), y ^ (-(1 + p)) := by
    rw [e, div_neg, ← neg_div, neg_sub]
  rw [e2]
  set K := x ^ (-(1 + p)) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hx0 _
  have tan : ∀ y ∈ Set.Icc (x - 1 / 2) (x + 1 / 2), K * (1 + (1 + p)) - K * (1 + p) / x * y ≤ y ^ (-(1 + p)) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 : y ^ (-(1 + p)) = K * (y / x) ^ (-(1 + p)) := by
      rw [hK, ← Real.mul_rpow hx0.le (by positivity)]; congr 1; field_simp
    have h2 : 1 - (1 + p) * (y / x - 1) ≤ (y / x) ^ (-(1 + p)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have a1 := Real.add_one_le_exp (Real.log (y / x) * -(1 + p))
      have a2 := Real.log_le_sub_one_of_pos (show 0 < y / x by positivity)
      nlinarith
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 hK0.le
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have cont : ContinuousOn (fun y : ℝ => y ^ (-(1 + p))) (Set.uIcc (x - 1 / 2) (x + 1 / 2)) := fun y hy =>
    (Real.continuousAt_rpow_const y _ (Or.inl fun h => h0 (h ▸ hy))).continuousWithinAt
  have if1 : IntervalIntegrable (fun y : ℝ => K * (1 + (1 + p)) - K * (1 + p) / x * y) MeasureTheory.volume (x - 1 / 2) (x + 1 / 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith) if1 cont.intervalIntegrable tan
  refine le_trans (le_of_eq ?_) hm
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_id.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; field_simp; ring

lemma pw_sum {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∑ i ∈ range m, ((61 + i : ℕ) : ℝ) ^ (-(1 + p)) ≤ ((60.5 : ℝ) ^ (-p) - (60.5 + m : ℝ) ^ (-p)) / p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h := pw_step hp (x := ((61 + m : ℕ) : ℝ)) (by push_cast; linarith)
    have e1 : ((61 + m : ℕ) : ℝ) - 1 / 2 = 60.5 + m := by push_cast; norm_num; ring
    have e2 : ((61 + m : ℕ) : ℝ) + 1 / 2 = 60.5 + ((m + 1 : ℕ) : ℝ) := by push_cast; norm_num; ring
    rw [e1, e2] at h
    have : ((60.5 : ℝ) ^ (-p) - (60.5 + ((m + 1 : ℕ) : ℝ)) ^ (-p)) / p
        = ((60.5 : ℝ) ^ (-p) - (60.5 + m : ℝ) ^ (-p)) / p + ((60.5 + m : ℝ) ^ (-p) - (60.5 + ((m + 1 : ℕ) : ℝ)) ^ (-p)) / p := by ring
    rw [this]; exact add_le_add ih h

/-- `61^p 60.5^{-p}`, `0 ≤ p ≤ 1` -/
lemma r61 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (61 : ℝ) ^ p * (60.5 : ℝ) ^ (-p) ≤ 1 + p / 121 := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1 / 121) (by norm_num) h0 h1
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by norm_num)]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1; norm_num
  · ring

/-- `s_k` of the second window -/
lemma skw1 {k : ℕ} (hk : 61 ≤ k) : sk 1 k = 0.06 * ((k : ℝ) / 61) ^ (-0.4 : ℝ) := by unfold sk wins winr; simp

/-- `V_k/k⁴` -/
lemma V1_le {k : ℕ} (hk : 61 ≤ k) : Vk 1 k * (1 / (k : ℝ) ^ 2) ^ 2
    ≤ 0.056523 * 61 ^ (0.4 : ℝ) * ((k : ℝ) ^ (-(1 + 0.4) : ℝ) + 12.464 * (k : ℝ) ^ (-(1 + 1.4) : ℝ)) := by
  have hk1 : (61 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set H := (k : ℝ) + 3.9 with hH
  have hH0 : 0 < H := by positivity
  have h := Vk_tan 1 hk hH0
  rw [← hH] at h
  set s := sk 1 k with hs
  have es : s = 0.06 * ((k : ℝ) / 61) ^ (-0.4 : ℝ) := skw1 hk
  have hs0 : 0 < s := by rw [es]; positivity
  have hHs : 3.66 ≤ H * s := by
    have h1 : 1 ≤ ((k : ℝ) / 61) ^ (0.6 : ℝ) := Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num)
    have h2 : (k : ℝ) * s = 3.66 * ((k : ℝ) / 61) ^ (0.6 : ℝ) := by
      have : ((k : ℝ) / 61) ^ (0.6 : ℝ) = (k : ℝ) / 61 * ((k : ℝ) / 61) ^ (-0.4 : ℝ) := by
        rw [← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
      rw [this, es]; ring
    have h3 : (k : ℝ) * s ≤ H * s := mul_le_mul_of_nonneg_right (by rw [hH]; exact le_add_of_nonneg_right (by norm_num)) hs0.le
    exact (le_mul_of_one_le_right (by norm_num) h1).trans (h2.ge.trans h3)
  have hb : Vk 1 k ≤ 0.88938 * 1.0592 * (s * H ^ 3) := by
    refine h.trans ?_
    set x := 1 / (H * s) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 3.66 := one_div_le_one_div_of_le (by norm_num) hHs
    have hx2 : x ^ 2 ≤ 0.07466 := (pow_le_pow_left₀ hx0.le hx1 2).trans (by norm_num)
    have e : 0.88938 / 4 * (3 * (s * H ^ 4 + H ^ 2 / s + 3 / (4 * s ^ 3)) / H + s * H ^ 3)
        = 0.88938 * (s * H ^ 3) * (1 + 3 / 4 * x ^ 2 + 9 / 16 * (x ^ 2) ^ 2) := by rw [hx]; field_simp; ring
    rw [e]
    have h3 : 1 + 3 / 4 * x ^ 2 + 9 / 16 * (x ^ 2) ^ 2 ≤ 1.0592 := by
      have := pow_le_pow_left₀ (sq_nonneg x) hx2 2; norm_num at this hx2 ⊢; linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 0.88938 * (s * H ^ 3))
    linarith
  have hH3 : H ^ 3 ≤ (k : ℝ) ^ 3 + 12.464 * (k : ℝ) ^ 2 := by rw [hH]; norm_num; nlinarith
  have es2 : s = 0.06 * 61 ^ (0.4 : ℝ) * (k : ℝ) ^ (-0.4 : ℝ) := by
    rw [es, Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 61), div_inv_eq_mul]; ring
  have p1 : (k : ℝ) ^ (-(1 + 0.4) : ℝ) = (k : ℝ) ^ (-0.4 : ℝ) / k := by
    rw [show (-(1 + 0.4) : ℝ) = -0.4 - 1 by ring, Real.rpow_sub_one hk0.ne']
  have p2 : (k : ℝ) ^ (-(1 + 1.4) : ℝ) = (k : ℝ) ^ (-0.4 : ℝ) / k ^ 2 := by
    rw [show (-(1 + 1.4) : ℝ) = -0.4 - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hk0.ne']
  have h4 : Vk 1 k ≤ 0.88938 * 1.0592 * (s * ((k : ℝ) ^ 3 + 12.464 * (k : ℝ) ^ 2)) :=
    hb.trans (by gcongr)
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (1 / (k : ℝ) ^ 2))
  refine h5.trans ?_
  rw [p1, p2, es2]
  set c := (61 : ℝ) ^ (0.4 : ℝ) * (k : ℝ) ^ (-0.4 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have e : 0.88938 * 1.0592 * (0.06 * 61 ^ (0.4 : ℝ) * (k : ℝ) ^ (-0.4 : ℝ) * ((k : ℝ) ^ 3 + 12.464 * (k : ℝ) ^ 2)) * (1 / (k : ℝ) ^ 2) ^ 2
      = 0.88938 * 1.0592 * 0.06 * (c * (1 / k + 12.464 / (k : ℝ) ^ 2)) := by rw [hc]; field_simp; ring
  have e' : 0.056523 * 61 ^ (0.4 : ℝ) * ((k : ℝ) ^ (-0.4 : ℝ) / k + 12.464 * ((k : ℝ) ^ (-0.4 : ℝ) / (k : ℝ) ^ 2))
      = 0.056523 * (c * (1 / k + 12.464 / (k : ℝ) ^ 2)) := by rw [hc]; field_simp; ring
  rw [e, e']
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma l1_le {k : ℕ} (hk : 61 ≤ k) : lk 1 k * (1 / (k : ℝ) ^ 2)
    ≤ 1.5e-7 * 138.889 * (61 : ℝ) ^ (-0.8 : ℝ) * (k : ℝ) ^ (-(1 + 0.2) : ℝ) := by
  have hk1 : (61 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  unfold lk; rw [if_neg (by omega), skw1 hk]
  have hr : ((k : ℝ) / 61) ^ (-0.4 : ℝ) ^ 2 = ((k : ℝ) / 61) ^ (-0.4 : ℝ) ^ 2 := rfl
  set ρ := ((k : ℝ) / 61) ^ (0.8 : ℝ) with hρ
  have h1 : 1 ≤ ρ := Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num)
  have e1 : (((k : ℝ) / 61) ^ (-0.4 : ℝ)) ^ 2 = ρ⁻¹ := by
    rw [hρ, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e2 : 1 / (2 * (0.06 * ((k : ℝ) / 61) ^ (-0.4 : ℝ)) ^ 2) = ρ * (1 / 0.0072) := by
    rw [mul_pow, e1]; have : ρ ≠ 0 := by positivity
    field_simp; norm_num
  have h2 : min 1 (Asp * max 100 (1 / (2 * (0.06 * ((k : ℝ) / 61) ^ (-0.4 : ℝ)) ^ 2))) ≤ 1.5e-7 * (138.889 * ρ) := by
    refine (min_le_right _ _).trans ?_
    rw [e2]; unfold Asp
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
    · linarith
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
  have e3 : ρ = 61 ^ (-0.8 : ℝ) * (k : ℝ) ^ (0.8 : ℝ) := by
    rw [hρ, Real.div_rpow hk0.le (by norm_num), Real.rpow_neg (by norm_num)]; ring
  have e4 : (k : ℝ) ^ (-(1 + 0.2) : ℝ) = (k : ℝ) ^ (0.8 : ℝ) / (k : ℝ) ^ 2 := by
    rw [show (-(1 + 0.2) : ℝ) = 0.8 - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hk0.ne']
  rw [e3, e4]; ring

lemma sumV1 (m : ℕ) : ∑ i ∈ range m, Vk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2) ^ 2 ≤ 0.1504 := by
  have h1 : ∑ i ∈ range m, Vk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2) ^ 2
      ≤ 0.056523 * 61 ^ (0.4 : ℝ) * (∑ i ∈ range m, ((61 + i : ℕ) : ℝ) ^ (-(1 + 0.4) : ℝ)
        + 12.464 * ∑ i ∈ range m, ((61 + i : ℕ) : ℝ) ^ (-(1 + 1.4) : ℝ)) := by
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => V1_le (by omega)
  have a1 := pw_sum (p := 0.4) (by norm_num) m
  have a2 := pw_sum (p := 1.4) (by norm_num) m
  have b1 : (0 : ℝ) ≤ (60.5 + m : ℝ) ^ (-0.4 : ℝ) := by positivity
  have b2 : (0 : ℝ) ≤ (60.5 + m : ℝ) ^ (-1.4 : ℝ) := by positivity
  have c1 := r61 (p := 0.4) (by norm_num) (by norm_num)
  have c2 : (60.5 : ℝ) ^ (-1.4 : ℝ) = (60.5 : ℝ) ^ (-0.4 : ℝ) / 60.5 := by
    rw [show (-1.4 : ℝ) = -0.4 - 1 by norm_num, Real.rpow_sub_one (by norm_num)]
  have g1 : ∑ i ∈ range m, ((61 + i : ℕ) : ℝ) ^ (-(1 + 0.4) : ℝ) ≤ (60.5 : ℝ) ^ (-0.4 : ℝ) * 2.5 := by
    refine a1.trans ?_; rw [div_le_iff₀ (by norm_num)]; linarith
  have g2 : ∑ i ∈ range m, ((61 + i : ℕ) : ℝ) ^ (-(1 + 1.4) : ℝ) ≤ (60.5 : ℝ) ^ (-0.4 : ℝ) * 0.011807 := by
    refine a2.trans ?_; rw [c2, div_le_iff₀ (by norm_num)]
    have : (0 : ℝ) ≤ (60.5 : ℝ) ^ (-0.4 : ℝ) := by positivity
    have : (60.5 : ℝ) ^ (-0.4 : ℝ) / 60.5 ≤ (60.5 : ℝ) ^ (-0.4 : ℝ) * 0.011807 * 1.4 := by
      rw [div_eq_mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) this
    linarith
  refine h1.trans ?_
  have h6 : (0 : ℝ) < 61 ^ (0.4 : ℝ) := by positivity
  calc _ ≤ 0.056523 * 61 ^ (0.4 : ℝ) * ((60.5 : ℝ) ^ (-0.4 : ℝ) * 2.5 + 12.464 * ((60.5 : ℝ) ^ (-0.4 : ℝ) * 0.011807)) := by gcongr
    _ = 0.056523 * (2.5 + 12.464 * 0.011807) * (61 ^ (0.4 : ℝ) * (60.5 : ℝ) ^ (-0.4 : ℝ)) := by ring
    _ ≤ 0.056523 * (2.5 + 12.464 * 0.011807) * (1 + 0.4 / 121) := mul_le_mul_of_nonneg_left c1 (by norm_num)
    _ ≤ _ := by norm_num

lemma sumL1 : ∑ i ∈ range 199940, lk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2) ≤ 1.37415e-6 := by
  have h1 : ∑ i ∈ range 199940, lk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2)
      ≤ 1.5e-7 * 138.889 * (61 : ℝ) ^ (-0.8 : ℝ) * ∑ i ∈ range 199940, ((61 + i : ℕ) : ℝ) ^ (-(1 + 0.2) : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun i _ => l1_le (by omega)
  have a1 := pw_sum (p := 0.2) (by norm_num) 199940
  have c1 := r61 (p := 0.2) (by norm_num) (by norm_num)
  have e8 : (61 : ℝ) ^ (-0.8 : ℝ) = 61 ^ (0.2 : ℝ) / 61 := by
    rw [show (-0.8 : ℝ) = 0.2 - 1 by norm_num, Real.rpow_sub_one (by norm_num)]
  have c2 : 0.197 ≤ (61 : ℝ) ^ (0.2 : ℝ) * (60.5 + (199940 : ℕ) : ℝ) ^ (-0.2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by norm_num)]
    have : (0.197 : ℝ) = (0.197 ^ 5) ^ (0.2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  refine h1.trans ?_
  calc _ ≤ 1.5e-7 * 138.889 * (61 : ℝ) ^ (-0.8 : ℝ) * (((60.5 : ℝ) ^ (-0.2 : ℝ) - (60.5 + (199940 : ℕ) : ℝ) ^ (-0.2 : ℝ)) / 0.2) := by gcongr
    _ = 1.5e-7 * 138.889 * 5 / 61 * (61 ^ (0.2 : ℝ) * (60.5 : ℝ) ^ (-0.2 : ℝ) - 61 ^ (0.2 : ℝ) * (60.5 + (199940 : ℕ) : ℝ) ^ (-0.2 : ℝ)) := by
        rw [e8]; ring
    _ ≤ 1.5e-7 * 138.889 * 5 / 61 * (1 + 0.2 / 121 - 0.197) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ _ := by norm_num

end Hub

#print axioms Hub.sumV1
#print axioms Hub.sumL1
