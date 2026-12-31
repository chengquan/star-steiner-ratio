/-
NumExp.lean: exp(-X/10^20) enclosed between natural numbers / 10^20, for evaluation by the kernel.
Taylor polynomial of degree 7 at X/1024, then ten squarings.
-/
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Hub.C5

def DN : ℕ := 1024 * 10 ^ 20
/-- `5040 D^7 ∑_{m<8} (X/D)^m/m!` -/
def Qn (X : ℕ) : ℕ :=
  ((((((X + 7 * DN) * X + 42 * DN ^ 2) * X + 210 * DN ^ 3) * X + 840 * DN ^ 4) * X + 2520 * DN ^ 5) * X
    + 5040 * DN ^ 6) * X + 5040 * DN ^ 7
def sqL : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => sqL n (v ^ 2 / 10 ^ 20)
def sqU : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => sqU n (v ^ 2 / 10 ^ 20 + 1)
def eHi (X : ℕ) : ℕ := if 40 * 10 ^ 20 ≤ X then 1000 else sqU 10 (10 ^ 20 * 5040 * DN ^ 7 / Qn X + 1)
def eLo (X : ℕ) : ℕ :=
  if 40 * 10 ^ 20 ≤ X then 0 else sqL 10 (10 ^ 20 * 5040 * DN ^ 7 * 10 ^ 16 / (Qn X * 10 ^ 16 + 2 * 5040 * DN ^ 7))

lemma sqL_le (n : ℕ) : ∀ (v : ℕ) (r : ℝ), (v : ℝ) ≤ 10 ^ 20 * r → (sqL n v : ℝ) ≤ 10 ^ 20 * r ^ 2 ^ n := by
  induction n with
  | zero => intro v r h; simpa [sqL] using h
  | succ n ih =>
    intro v r h
    rw [sqL, pow_succ' 2 n, pow_mul]
    refine ih _ _ (Nat.cast_div_le.trans ?_)
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc (v : ℝ) ^ 2 ≤ (10 ^ 20 * r) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
      _ = _ := by ring

lemma div_succ_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ (a / b + 1) * b := by
    have := Nat.div_add_mod a b; have h2 := Nat.mod_lt a hb; nlinarith
  exact_mod_cast h

lemma sqU_ge (n : ℕ) : ∀ (v : ℕ) (r : ℝ), 0 ≤ r → 10 ^ 20 * r ≤ (v : ℝ) → 10 ^ 20 * r ^ 2 ^ n ≤ (sqU n v : ℝ) := by
  induction n with
  | zero => intro v r _ h; simpa [sqU] using h
  | succ n ih =>
    intro v r hr h
    rw [sqU, pow_succ' 2 n, pow_mul]
    refine ih _ _ (sq_nonneg r) (le_trans ?_ (div_succ_ge _ _ (by positivity)))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    calc _ = (10 ^ 20 * r) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2

noncomputable def Ex7 (y : ℝ) : ℝ := 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040

lemma DN_pos : (0 : ℝ) < DN := by unfold DN; positivity

lemma Qn_eq (X : ℕ) : (Qn X : ℝ) = 5040 * (DN : ℝ) ^ 7 * Ex7 (X / DN) := by
  have h : (DN : ℝ) ≠ 0 := DN_pos.ne'
  unfold Qn Ex7; push_cast; field_simp; ring

lemma Ex7_sum (y : ℝ) : ∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ) = Ex7 y := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Ex7]; push_cast; ring

lemma exp_pow (x : ℝ) : Real.exp (-x) = Real.exp (-(x / 1024)) ^ 2 ^ 10 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma X_div (X : ℕ) : (X : ℝ) / DN = (X : ℝ) / 10 ^ 20 / 1024 := by unfold DN; push_cast; ring

lemma eLo_le (X : ℕ) : (eLo X : ℝ) ≤ 10 ^ 20 * Real.exp (-((X : ℝ) / 10 ^ 20)) := by
  unfold eLo; split_ifs with h
  · push_cast; positivity
  · push_neg at h
    have hx : (X : ℝ) < 40 * 10 ^ 20 := by exact_mod_cast h
    have hy0 : 0 ≤ (X : ℝ) / DN := by positivity
    have hy : (X : ℝ) / DN ≤ 5 / 128 := by
      rw [X_div, div_div, div_le_iff₀ (by positivity)]; linarith
    rw [exp_pow, ← X_div]
    refine sqL_le 10 _ _ (Nat.cast_div_le.trans ?_)
    have hD := DN_pos
    have hb := Real.exp_bound' hy0 (by linarith) (n := 8) (by norm_num)
    rw [Ex7_sum] at hb
    have hb2 : Real.exp ((X : ℝ) / DN) ≤ Ex7 (X / DN) + 2 / 10 ^ 16 := by
      refine hb.trans (add_le_add_left ?_ _)
      calc _ ≤ (5 / 128 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℕ) * (8 : ℕ)) := by gcongr
        _ ≤ _ := by norm_num [Nat.factorial]
    have hE : 0 < Ex7 (X / DN) := by unfold Ex7; positivity
    push_cast
    rw [Qn_eq, Real.exp_neg, div_le_iff₀ (by positivity)]
    set e := Real.exp ((X : ℝ) / DN) with he
    have hep : 0 < e := Real.exp_pos _
    calc _ = 10 ^ 20 * e⁻¹ * (e * (5040 * DN ^ 7 * 10 ^ 16)) := by field_simp; ring
      _ ≤ 10 ^ 20 * e⁻¹ * ((Ex7 (X / DN) + 2 / 10 ^ 16) * (5040 * DN ^ 7 * 10 ^ 16)) := by gcongr
      _ = _ := by ring

lemma eHi_ge (X : ℕ) : 10 ^ 20 * Real.exp (-((X : ℝ) / 10 ^ 20)) ≤ (eHi X : ℝ) := by
  unfold eHi; split_ifs with h
  · have hx : 40 * 10 ^ 20 ≤ (X : ℝ) := by exact_mod_cast h
    have h1 : Real.exp (-((X : ℝ) / 10 ^ 20)) ≤ Real.exp (-40) := Real.exp_le_exp.2 (by
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]; exact hx)
    have h2 : Real.exp (-40) ≤ 1 / 10 ^ 17 := by
      have h3 : (2.7 : ℝ) ^ 40 ≤ Real.exp 1 ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      rw [← Real.exp_nat_mul, show ((40 : ℕ) : ℝ) * 1 = 40 by norm_num] at h3
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) h3)
    push_cast; linarith
  · have hy0 : 0 ≤ (X : ℝ) / DN := by positivity
    rw [exp_pow, ← X_div]
    have hD := DN_pos
    have hQ : 0 < Qn X := by unfold Qn DN; positivity
    refine sqU_ge 10 _ _ (Real.exp_pos _).le (le_trans ?_ (div_succ_ge _ _ hQ))
    have hb := Real.sum_le_exp_of_nonneg hy0 8
    rw [Ex7_sum] at hb
    have hE : 0 < Ex7 (X / DN) := by unfold Ex7; positivity
    push_cast
    rw [Qn_eq, Real.exp_neg, le_div_iff₀ (by positivity)]
    set e := Real.exp ((X : ℝ) / DN) with he
    have hep : 0 < e := Real.exp_pos _
    calc 10 ^ 20 * e⁻¹ * (5040 * DN ^ 7 * Ex7 (X / DN)) ≤ 10 ^ 20 * e⁻¹ * (5040 * DN ^ 7 * e) := by gcongr
      _ = _ := by field_simp; ring

example : eHi 123456789012345678901 - eLo 123456789012345678901 < 10 ^ 8 := by decide +kernel

end Hub.C5

#print axioms Hub.C5.eLo_le
#print axioms Hub.C5.eHi_ge
