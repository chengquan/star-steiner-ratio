/-
VTab.lean: one table `vb` with `V_k ≤ vb k` for `1 ≤ k ≤ 60` (all windows), and a bound for `V_k`, `k > 60`.
-/
import VNum
import VC3
import VC4
import VC5

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-- `100 vb k`, `k = 1, …, 60` -/
def vbL : List ℕ := [5000, 5000, 7021, 3337, 6235] ++ vL.map (5 * ·)
def vb (k : ℕ) : ℚ := (vbL.getD (k - 1) 0 : ℚ) / 100
lemma vb_mid : ∀ i : Fin 55, vb (i.1 + 6) = (vL.getD i.1 0 : ℚ) / 20 := by decide +kernel

theorem Vk_le_vb (w : Fin 4) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 60) : Vk w k ≤ (vb k : ℝ) := by
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k
    · have : vb 1 = 50 := by decide +kernel
      rw [this]; unfold Vk; norm_num
    · have : vb 2 = 50 := by decide +kernel
      rw [this]; unfold Vk; norm_num
    · have : vb 3 = 7021 / 100 := by decide +kernel
      rw [this]; refine (V3_le w).trans (by norm_num)
    · have : vb 4 = 3337 / 100 := by decide +kernel
      rw [this]; refine (V4_le w).trans (by norm_num)
    · have : vb 5 = 6235 / 100 := by decide +kernel
      rw [this]; refine (V5_le w).trans (by norm_num)
  · have h3 := vb_mid ⟨k - 6, by omega⟩
    simp only [Nat.sub_add_cancel h] at h3
    rw [h3]; push_cast; exact V_mid h h2 w

/-- `V_k`, `k > 60`, without the power 3/4 (inequality of the means with any `t > 0`) -/
lemma Vk_tan (w : Fin 4) {k : ℕ} (hk : 61 ≤ k) {t : ℝ} (ht : 0 < t) :
    Vk w k ≤ 0.88938 / 4 * (3 * (sk w k * ((k : ℝ) + 3.9) ^ 4 + ((k : ℝ) + 3.9) ^ 2 / sk w k + 3 / (4 * sk w k ^ 3)) / t
      + sk w k * t ^ 3) := by
  have hs : 0 < sk w k := by
    unfold sk; exact mul_pos (wins_pos w) (Real.rpow_pos_of_pos (by have : 0 < k := by omega
                                                                    positivity) _)
  unfold Vk; rw [if_neg (by omega), if_neg (by omega)]
  have eH : (k : ℝ) + 3 / 2 + px = (k : ℝ) + 3.9 := by unfold px; norm_num; ring
  rw [eH]
  set H := (k : ℝ) + 3.9
  have hH : 0 < H := by positivity
  set s := sk w k
  set y := H ^ 4 + H ^ 2 / s ^ 2 + 3 / (4 * s ^ 4) with hy
  have hy0 : 0 < y := by positivity
  set z := y ^ (1 / 4 : ℝ) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hy0 _
  have z4 : z ^ 4 = y := by rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have z3 : y ^ (3 / 4 : ℝ) = z ^ 3 := by rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have amgm : z ^ 3 ≤ (3 * y / t + t ^ 3) / 4 := by
    rw [← z4, div_add' _ _ _ ht.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (z - t)) (by positivity : 0 ≤ 3 * z ^ 2 + 2 * z * t + t ^ 2)]
  have hcos : 0.99646359 ≤ cos 0.0841 := le_trans (by norm_num) Real.one_sub_sq_div_two_le_cos
  have hpi : √π ≤ 1.7724540 := by
    apply Real.sqrt_le_iff.2; constructor
    · norm_num
    · have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hG : √π / (2 * cos 0.0841) ≤ 0.88938 := by
    rw [div_le_iff₀ (by linarith)]; norm_num at hpi hcos ⊢; linarith
  rw [z3]
  calc √π * s / (2 * cos 0.0841) * z ^ 3 = √π / (2 * cos 0.0841) * (s * z ^ 3) := by ring
    _ ≤ 0.88938 * (s * ((3 * y / t + t ^ 3) / 4)) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left amgm hs.le) (by positivity) (by norm_num)
    _ = _ := by rw [hy]; field_simp; ring

/-- finite sums of rational numbers for the kernel -/
def hsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => hsum f n + f n
lemma hsum_cast (f : ℕ → ℚ) : ∀ n, ((hsum f n : ℚ) : ℝ) = ∑ i ∈ range n, (f i : ℝ)
  | 0 => by simp [hsum]
  | n + 1 => by rw [hsum, sum_range_succ, ← hsum_cast f n]; push_cast; ring

end Hub

#print axioms Hub.Vk_le_vb
#print axioms Hub.Vk_tan
