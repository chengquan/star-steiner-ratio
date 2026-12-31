/-
VCellC.lean: `T_k(w) P(w²) ≥ 1` for large `w`
-/
import VCellA

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

/-! ### large `w` -/
lemma large_alg {A0 A1 A2 p q r U H2 u R Z E T : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (nr : 0 ≤ r) (np : 0 ≤ p) (nq : 0 ≤ q) (hU : 0 < U) (h1 : U ≤ u)
    (hR0 : 0 < R) (hH0 : 0 ≤ H2) (hR : R ≤ H2 + u) (hZ0 : 0 < Z) (hZ2 : Z ^ 2 * R ^ 3 = 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hE : E * u ≤ 1)
    (hp : p ≤ A0) (hq : q ≤ A1 * U)
    (hnum : (10 ^ 6 : ℝ) ^ 2 * (1 + H2 / U) ^ 3 ≤ 3.0625 * ((A2 * U + 2 * (A1 - q / U)) * A2)) (hT : 1.75 * Z ≤ T) :
    1 ≤ T * ((A0 + A1 * u + A2 * u ^ 2 + E * (r * u ^ 2 - p - q * u)) / 10 ^ 6) := by
  have hu0 : 0 < u := hU.trans_le h1
  have hc0 : 0 ≤ A1 - q / U := by rw [sub_nonneg, div_le_iff₀ hU]; exact hq
  have hP : A2 * u ^ 2 + (A1 - q / U) * u ≤ A0 + A1 * u + A2 * u ^ 2 + E * (r * u ^ 2 - p - q * u) := by
    have a1 : E * p ≤ A0 := (mul_le_of_le_one_left np hE1).trans hp
    have a2 : E * (q * u) ≤ q / U * u := by
      calc _ = q * (E * u) := by ring
        _ ≤ q * (u / U) := mul_le_mul_of_nonneg_left (hE.trans ((one_le_div hU).2 h1)) nq
        _ = _ := by ring
    have a3 : 0 ≤ E * (r * u ^ 2) := by positivity
    have e : A0 + A1 * u + A2 * u ^ 2 + E * (r * u ^ 2 - p - q * u) - (A2 * u ^ 2 + (A1 - q / U) * u)
      = (A0 - E * p) + (q / U * u - E * (q * u)) + E * (r * u ^ 2) := by ring
    rw [← sub_nonneg, e]
    exact add_nonneg (add_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)) a3
  generalize A1 - q / U = c at *
  have hRu : R ≤ (1 + H2 / U) * u := by
    have : H2 ≤ H2 / U * u := by rw [div_mul_eq_mul_div, le_div_iff₀ hU]; exact mul_le_mul_of_nonneg_left h1 hH0
    rw [add_mul, one_mul, add_comm u]; exact hR.trans (add_le_add_right this _)
  have hR3 : R ^ 3 ≤ (1 + H2 / U) ^ 3 * u ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hR0.le hRu 3
  have hQ0 : 0 ≤ A2 * u ^ 2 + c * u := by positivity
  have hQ2 : (A2 * U + 2 * c) * A2 * u ^ 3 ≤ (A2 * u ^ 2 + c * u) ^ 2 := by
    have e : (A2 * u ^ 2 + c * u) ^ 2 = (A2 * u + 2 * c) * A2 * u ^ 3 + c ^ 2 * u ^ 2 := by ring
    have b1 : (A2 * U + 2 * c) * A2 * u ^ 3 ≤ (A2 * u + 2 * c) * A2 * u ^ 3 := by gcongr
    rw [e]; exact b1.trans (le_add_of_nonneg_right (by positivity))
  generalize A2 * u ^ 2 + c * u = Q at *
  have h7 : (10 ^ 6 : ℝ) ^ 2 * R ^ 3 ≤ 3.0625 * Q ^ 2 := by
    calc _ ≤ (10 ^ 6 : ℝ) ^ 2 * ((1 + H2 / U) ^ 3 * u ^ 3) := mul_le_mul_of_nonneg_left hR3 (by norm_num)
      _ = (10 ^ 6 : ℝ) ^ 2 * (1 + H2 / U) ^ 3 * u ^ 3 := by rw [mul_assoc]
      _ ≤ 3.0625 * ((A2 * U + 2 * c) * A2) * u ^ 3 := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 3.0625 * ((A2 * U + 2 * c) * A2 * u ^ 3) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ2 (by norm_num)
  have h8 : 10 ^ 6 ≤ 1.75 * Z * Q := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 ?_
    have := mul_le_mul_of_nonneg_left h7 (sq_nonneg Z)
    calc (10 ^ 6 : ℝ) ^ 2 = (10 ^ 6 : ℝ) ^ 2 * (Z ^ 2 * R ^ 3) := by rw [hZ2, mul_one]
      _ = Z ^ 2 * ((10 ^ 6 : ℝ) ^ 2 * R ^ 3) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num), one_mul]
  exact h8.trans (mul_le_mul hT hP hQ0 ((by positivity : (0 : ℝ) ≤ 1.75 * Z).trans hT))
lemma cov_large (d : CD) (hk : 3 ≤ d.k) {U H2 : ℝ} (hU : 324 ≤ U) (hH : ((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 ≤ H2)
    (hp : (d.p : ℝ) ≤ d.a0) (hq : (d.q : ℝ) ≤ d.a1 * U)
    (hnum : (10 ^ 6 : ℝ) ^ 2 * (1 + H2 / U) ^ 3 ≤ 3.0625 * (((d.a2 : ℝ) * U + 2 * (d.a1 - d.q / U)) * d.a2)) :
    ∀ w : ℝ, 0 < w → U ≤ w ^ 2 → 1 ≤ Tk d.k w * Pol d (w ^ 2) := by
  intro w hw h1
  have hy : 0 < w / 2 := half_pos hw
  have hw18 : 18 ≤ w := by
    by_contra hc; push_neg at hc
    have := pow_lt_pow_left₀ hc hw.le two_ne_zero
    norm_num at this; linarith only [this, hU, h1]
  have hA : AA (w / 2) (xx d.k 2.4) ≤ 0.5 := (AA_le_inv hy _).trans (by rw [div_le_iff₀ hy]; linarith only [hw18])
  have hA0 := AA_nonneg hy (xx d.k 2.4)
  have hcos : 0.875 ≤ cos (AA (w / 2) (xx d.k 2.4)) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    have := pow_le_pow_left₀ hA0 hA 2
    norm_num at this ⊢; linarith only [this]
  have hx : -1 < xx d.k 2.4 := by
    have hk3 : (3 : ℝ) ≤ d.k := by exact_mod_cast hk
    unfold xx; norm_num; linarith only [hk3]
  have hT := TT_lower' (k := d.k) (p := 2.4) (by omega) hw (by norm_num) (by norm_num) hx
    (hA.trans (le_trans (by norm_num) Real.pi_gt_three.le)) (le_trans (by norm_num) hcos)
  rw [← Tk_eq_TT] at hT
  have hR0 : 0 < ((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2 := by positivity
  have hR : ((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2 ≤ H2 + w ^ 2 := add_le_add_right hH _
  have hZ0 := Real.rpow_pos_of_pos hR0 (-(3 / 2) : ℝ)
  have hZ2 : ((((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2) ^ (-(3 / 2) : ℝ)) ^ 2 * (((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2) ^ 3 = 1 := by
    generalize ((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2 = R at hR0
    rw [← Real.rpow_natCast (R ^ (-(3 / 2) : ℝ)) 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R 3, ← Real.rpow_add hR0]
    norm_num
  generalize (((d.k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2) ^ (-(3 / 2) : ℝ) = Z at *
  have hu0 : 0 < w ^ 2 := pow_pos hw 2
  have hE : exp (-w ^ 2) * w ^ 2 ≤ 1 := by
    have : w ^ 2 ≤ exp (w ^ 2) := by linarith only [Real.add_one_le_exp (w ^ 2)]
    rw [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]; exact this
  have hE1 : exp (-w ^ 2) ≤ 1 := by rw [exp_le_one_iff]; exact neg_nonpos.2 hu0.le
  have h9 : 1.75 * Z ≤ Tk d.k w :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hcos]) hZ0.le) hT
  unfold Pol
  exact large_alg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith only [hU]) h1
    hR0 ((sq_nonneg _).trans hH) hR hZ0 hZ2 (exp_pos _).le hE1 hE hp hq hnum h9

end Hub

#print axioms Hub.cov_large
