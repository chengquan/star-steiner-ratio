/-
SumB.lean: `V_k`, `ℓ_k` for `k > 60` in integers, windows with `s₀ = 0.03`
-/
import SumA

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-! ### `V_k`, `ℓ_k` for `k > 60` in the windows with `s₀ = 0.03` -/
/-- window number `W`: `s₀ = 0.03`, `r = e/5` -/
def WinE (W : Fin 4) (e : ℕ) : Prop := winr W = (e : ℝ) / 5 ∧ wins W = 0.03 ∧ 1 ≤ e ∧ e ≤ 3
noncomputable def a5 (k : ℕ) : ℝ := ((k : ℝ) / 61) ^ (1 / 5 : ℝ)
lemma a5_pow {k : ℕ} : a5 k ^ 5 = (k : ℝ) / 61 := by
  unfold a5; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
lemma a5_one {k : ℕ} (hk : 61 ≤ k) : 1 ≤ a5 k := by
  have : (61 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.one_le_rpow (by rw [le_div_iff₀ (by norm_num)]; linarith) (by norm_num)
lemma sk_a5 {W : Fin 4} {e : ℕ} (hW : WinE W e) {k : ℕ} (hk : 61 ≤ k) : sk W k = 0.03 / a5 k ^ e := by
  unfold sk; rw [hW.1, hW.2.1, div_eq_mul_inv 0.03]; congr 1
  unfold a5
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring

lemma V_lin {W : Fin 4} {e : ℕ} (hW : WinE W e) {k : ℕ} (hk : 61 ≤ k) :
    Vk W k ≤ 0.88938 * (0.03 * ((k : ℝ) + 3.9) ^ 3 / a5 k ^ e + 25 * ((k : ℝ) + 3.9) * a5 k ^ e
      + 0.5625 / 0.03 ^ 3 * a5 k ^ (3 * e) / ((k : ℝ) + 3.9)) := by
  have ha := a5_one hk
  have hH : (0 : ℝ) < (k : ℝ) + 3.9 := by positivity
  refine (Vk_tan W hk hH).trans (le_of_eq ?_)
  rw [sk_a5 hW hk, pow_mul' (a5 k) 3 e]
  have : a5 k ^ e ≠ 0 := by positivity
  generalize a5 k ^ e = b at this
  field_simp; ring

lemma V3_le' {W : Fin 4} {e : ℕ} (hW : WinE W e) {k x al : ℕ} (hk : 61 ≤ k) (hal : 1 ≤ al)
    (h1 : k * BB ^ 5 ≤ 61 * x ^ 5) (h2 : 61 * al ^ 5 ≤ k * BB ^ 5) :
    a5 k ≤ (x : ℝ) / BB ∧ Vk W k ≤ (V3 e k x al : ℝ) / 1000 := by
  have hB : (0 : ℝ) < BB := by unfold BB; norm_num
  have hBn : 0 < BB := by unfold BB; norm_num
  have ha := a5_one hk
  have b1 : a5 k ≤ (x : ℝ) / BB := by
    refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
    rw [a5_pow, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (k : ℝ) * BB ^ 5 ≤ 61 * x ^ 5 := by exact_mod_cast h1
    linarith
  have b2 : (al : ℝ) / BB ≤ a5 k := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
    rw [a5_pow, div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (61 : ℝ) * al ^ 5 ≤ k * BB ^ 5 := by exact_mod_cast h2
    linarith
  refine ⟨b1, (V_lin hW hk).trans ?_⟩
  have hal0 : (0 : ℝ) < al := by exact_mod_cast hal
  have ha0 : 0 < a5 k := by linarith
  have c1 := nat_div_up (266814 * BB ^ e * (10 * k + 39) ^ 3) (10 ^ 7 * al ^ e) (by positivity)
  have c2 := nat_div_up (222345 * (10 * k + 39) * x ^ e) (100 * BB ^ e) (by positivity)
  have c3 := nat_div_up (185287500 * x ^ (3 * e)) ((10 * k + 39) * BB ^ (3 * e)) (by positivity)
  have eH : (k : ℝ) + 3.9 = (10 * k + 39) / 10 := by norm_num; ring
  have d1 : 0.88938 * (0.03 * ((k : ℝ) + 3.9) ^ 3 / a5 k ^ e) * 1000
      ≤ ((266814 * BB ^ e * (10 * k + 39) ^ 3 : ℕ) : ℝ) / ((10 ^ 7 * al ^ e : ℕ) : ℝ) := by
    have : 0.88938 * (0.03 * ((k : ℝ) + 3.9) ^ 3 / a5 k ^ e) ≤ 0.88938 * (0.03 * ((k : ℝ) + 3.9) ^ 3 / ((al : ℝ) / BB) ^ e) := by gcongr
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans (le_of_eq ?_)
    rw [eH, div_pow]; push_cast; field_simp; ring
  have d2 : 0.88938 * (25 * ((k : ℝ) + 3.9) * a5 k ^ e) * 1000
      ≤ ((222345 * (10 * k + 39) * x ^ e : ℕ) : ℝ) / ((100 * BB ^ e : ℕ) : ℝ) := by
    have : 0.88938 * (25 * ((k : ℝ) + 3.9) * a5 k ^ e) ≤ 0.88938 * (25 * ((k : ℝ) + 3.9) * ((x : ℝ) / BB) ^ e) := by gcongr
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans (le_of_eq ?_)
    rw [eH, div_pow]; push_cast; field_simp; ring
  have d3 : 0.88938 * (0.5625 / 0.03 ^ 3 * a5 k ^ (3 * e) / ((k : ℝ) + 3.9)) * 1000
      ≤ ((185287500 * x ^ (3 * e) : ℕ) : ℝ) / (((10 * k + 39) * BB ^ (3 * e) : ℕ) : ℝ) := by
    have : 0.88938 * (0.5625 / 0.03 ^ 3 * a5 k ^ (3 * e) / ((k : ℝ) + 3.9))
        ≤ 0.88938 * (0.5625 / 0.03 ^ 3 * ((x : ℝ) / BB) ^ (3 * e) / ((k : ℝ) + 3.9)) := by gcongr
    refine (mul_le_mul_of_nonneg_right this (by norm_num)).trans (le_of_eq ?_)
    rw [eH, div_pow]; push_cast; field_simp; ring
  rw [le_div_iff₀ (by norm_num)]; unfold V3
  rw [Nat.cast_add, Nat.cast_add]
  have := add_le_add (add_le_add (d1.trans c1) (d2.trans c2)) (d3.trans c3)
  refine le_trans (le_of_eq ?_) this; ring

lemma l_le {W : Fin 4} {e : ℕ} (hW : WinE W e) {k x : ℕ} (hk : 61 ≤ k) (h : a5 k ≤ (x : ℝ) / BB) :
    lk W k ≤ ((250000000000 * x ^ (2 * e) / (3 * BB ^ (2 * e)) + 1 : ℕ) : ℝ) / 10 ^ 15 := by
  have hBn : 0 < BB := by unfold BB; norm_num
  have ha := a5_one hk
  have c := nat_div_up (250000000000 * x ^ (2 * e)) (3 * BB ^ (2 * e)) (by positivity)
  have h1 : 1 ≤ a5 k ^ (2 * e) := one_le_pow₀ ha
  unfold lk; rw [if_neg (by omega), sk_a5 hW hk]
  refine (min_le_right _ _).trans ?_
  have e1 : 1 / (2 * (0.03 / a5 k ^ e) ^ 2) = a5 k ^ (2 * e) * (1 / 0.0018) := by
    rw [pow_mul' (a5 k) 2 e]
    have : a5 k ^ e ≠ 0 := by positivity
    generalize a5 k ^ e = b at this
    field_simp; norm_num
  rw [e1, max_eq_right (by norm_num; linarith)]
  have h2 := pow_le_pow_left₀ (by linarith) h (2 * e)
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ c
  have e2 : ((250000000000 * x ^ (2 * e) : ℕ) : ℝ) / ((3 * BB ^ (2 * e) : ℕ) : ℝ) = Asp * (((x : ℝ) / BB) ^ (2 * e) * (1 / 0.0018)) * 10 ^ 15 := by
    rw [div_pow]; unfold Asp; push_cast; field_simp; ring
  rw [e2]
  have := Asp_pos
  gcongr

lemma V_huge {W : Fin 4} {e : ℕ} (hW : WinE W e) {k : ℕ} (hk : 61 ≤ k) (hk2 : k ≤ 200000) : Vk W k ≤ 10 ^ 15 := by
  have ha := a5_one hk
  have hk1 : (61 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (k : ℝ) ≤ 200000 := by exact_mod_cast hk2
  obtain ⟨_, _, he1, he2⟩ := hW
  have b1 : 1 ≤ a5 k ^ e := one_le_pow₀ ha
  have b2 : a5 k ^ e ≤ 3279 := by
    calc a5 k ^ e ≤ a5 k ^ 5 := pow_le_pow_right₀ ha (by omega)
      _ = (k : ℝ) / 61 := a5_pow
      _ ≤ _ := by rw [div_le_iff₀ (by norm_num)]; linarith
  refine (V_lin ⟨‹_›, ‹_›, he1, he2⟩ hk).trans ?_
  rw [pow_mul' (a5 k) 3 e]
  generalize a5 k ^ e = b at b1 b2
  have h1 : 0.03 * ((k : ℝ) + 3.9) ^ 3 / b ≤ 2.5e14 := by
    rw [div_le_iff₀ (by linarith)]
    have : ((k : ℝ) + 3.9) ^ 3 ≤ 200004 ^ 3 := by gcongr; norm_num; linarith
    norm_num at this ⊢; linarith
  have h2 : 25 * ((k : ℝ) + 3.9) * b ≤ 25 * 200004 * 3279 := by gcongr; norm_num; linarith
  have h3 : 0.5625 / 0.03 ^ 3 * b ^ 3 / ((k : ℝ) + 3.9) ≤ 0.5625 / 0.03 ^ 3 * 3279 ^ 3 / 61 := by gcongr; linarith
  norm_num at h1 h2 h3 ⊢; linarith

end Hub

#print axioms Hub.V3_le'
#print axioms Hub.l_le
#print axioms Hub.V_huge
