/-
NumC5Main.lean: evaluation of the checker by the kernel, the range t ≥ 2 by hand, and eq:C5: `numC5 : NumC5`.
-/
import NumC5b

open Finset

namespace Hub.C5

set_option maxRecDepth 100000

lemma pts0 : (data0.all (ptOK true true)) = true := by decide +kernel
lemma pts1 : (data1.all (ptOK true false)) = true := by decide +kernel
lemma pts2 : (data2.all (ptOK false true)) = true := by decide +kernel
lemma pts3 : (data3.all (ptOK false false)) = true := by decide +kernel
lemma cel0 : cells data0 = true := by decide +kernel
lemma cel1 : cells data1 = true := by decide +kernel
lemma cel2 : cells data2 = true := by decide +kernel
lemma cel3 : cells data3 = true := by decide +kernel

/-- the first two entries exist, the grid starts at 0 and ends at 2 -/
def shape : List Pt → Bool
  | p :: q :: l => decide (p.m = 0) && decide (((q :: l).getLast (List.cons_ne_nil _ _)).m = 20000000)
  | _ => false
lemma sh0 : shape data0 = true := by decide +kernel
lemma sh1 : shape data1 = true := by decide +kernel
lemma sh2 : shape data2 = true := by decide +kernel
lemma sh3 : shape data3 = true := by decide +kernel

lemma run {s1 s2 : Bool} {d : List Pt} (h1 : d.all (ptOK s1 s2) = true) (h2 : cells d = true) (h3 : shape d = true)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) : 0 ≤ Vf s1 s2 t := by
  match d, h1, h2, h3 with
  | p :: q :: l, h1, h2, h3 =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h3
    refine cells_sound l p q (fun x hx => List.all_eq_true.1 h1 x hx) h2 t ?_ ?_
    · rw [h3.1]; unfold tm; simpa using ht
    · rw [h3.2]; unfold tm; push_cast; norm_num; exact ht2

lemma V_nonneg (s1 s2 : Bool) {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) : 0 ≤ Vf s1 s2 t := by
  cases s1 <;> cases s2
  · exact run pts3 cel3 sh3 ht ht2
  · exact run pts2 cel2 sh2 ht ht2
  · exact run pts1 cel1 sh1 ht ht2
  · exact run pts0 cel0 sh0 ht ht2

lemma Gf_eq (s1 s2 : Bool) (l : List (ℕ × ℤ × ℤ)) (t : ℝ) : Gf s1 s2 l (t ^ 2) = sg s1 * Fg la1 l t + sg s2 * Fg la2 l t := by
  induction l with
  | nil => simp [Gf, Fg]
  | cons c l ih => simp only [Gf, Fg, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

lemma abs_sg (x : ℝ) : ∃ s : Bool, |x| = sg s * x := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by rw [abs_of_nonneg h]; simp [sg]⟩
  · exact ⟨false, by rw [abs_of_nonpos h]; simp [sg]⟩

lemma c5_small {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2) : 0.1 * min (t ^ 2) 0.01 - eps0 ≤ SS t - |Z1 t| - |Z2 t| := by
  obtain ⟨s1, h1⟩ := abs_sg (Z1 t)
  obtain ⟨s2, h2⟩ := abs_sg (Z2 t)
  have h := V_nonneg s1 s2 ht ht2
  rw [h1, h2]
  unfold Vf at h; rw [Gf_eq] at h
  unfold Tf ff at h; unfold SS Z1 Z2 F1 F2
  linarith

/-! ### `t ≥ 2` -/

lemma Es_tail {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Es s ≤ 1 + (cc - 1) * s ^ 2 := by
  have e1 := (hasSum_nat_add_iff' 1).2 (E_summable zero_le_one le_rfl).hasSum
  have e2 := (hasSum_nat_add_iff' 1).2 (E_summable h0 h1).hasSum
  have h := hasSum_le (fun n => ?_) e2 (e1.mul_right (s ^ 2))
  · have v1 : (∑' n, an n ^ 2 * (1 : ℝ) ^ (2 * n)) = cc := Es_one
    have v2 : (∑' n, an n ^ 2 * s ^ (2 * n)) = Es s := rfl
    rw [v1, v2] at h
    simp only [sum_range_one, mul_zero, pow_zero, an_zero] at h
    linarith
  · have : s ^ (2 * (n + 1)) ≤ s ^ 2 := pow_le_pow_of_le_one h0 h1 (by omega)
    rw [one_pow, mul_one]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

lemma Fg_abs (a : ℕ × ℤ × ℤ → ℝ) (l : List (ℕ × ℤ × ℤ)) (t : ℝ) : |Fg a l t| ≤ (l.map fun c => |a c|).sum := by
  induction l with
  | nil => simp [Fg]
  | cons c l ih =>
    simp only [Fg, List.map_cons, List.sum_cons] at ih ⊢
    refine (abs_add _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hg : 0 ≤ gmj c := by unfold gmj; positivity
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hg (sq_nonneg t); linarith))

lemma la1_sum (l : List (ℕ × ℤ × ℤ)) : (l.map fun c => |la1 c|).sum = ((l.map fun c => c.2.1.natAbs).sum : ℕ) / 10 ^ 7 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e : |la1 c| = |(c.2.1 : ℝ)| / 10 ^ 7 := by unfold la1; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7)]
    simp only [List.map_cons, List.sum_cons]
    rw [ih, e, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; ring
lemma la2_sum (l : List (ℕ × ℤ × ℤ)) : (l.map fun c => |la2 c|).sum = ((l.map fun c => c.2.2.natAbs).sum : ℕ) / 10 ^ 7 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have e : |la2 c| = |(c.2.2 : ℝ)| / 10 ^ 7 := by unfold la2; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7)]
    simp only [List.map_cons, List.sum_cons]
    rw [ih, e, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; ring
lemma nat1 : (certL.map fun c => c.2.1.natAbs).sum ≤ 133600000 := by decide +kernel
lemma nat2 : (certL.map fun c => c.2.2.natAbs).sum ≤ 168700000 := by decide +kernel

lemma F1_abs (t : ℝ) : |F1 t| ≤ 13.36 := by
  refine (Fg_abs la1 certL t).trans ?_
  rw [la1_sum, div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.2 nat1).trans (by norm_num)
lemma F2_abs (t : ℝ) : |F2 t| ≤ 16.87 := by
  refine (Fg_abs la2 certL t).trans ?_
  rw [la2_sum, div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.2 nat2).trans (by norm_num)

lemma c5_large {t : ℝ} (ht : 2 ≤ t) : 0.1 * min (t ^ 2) 0.01 - eps0 ≤ SS t - |Z1 t| - |Z2 t| := by
  have ht0 : 0 ≤ t := by linarith
  set A := Real.exp (1.9 * t) with hA
  set B := Real.exp (2.9 * t) with hB
  have hA1 : 44.6 ≤ A := by
    have h1 : Real.exp 3.8 ≤ A := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3.8 by norm_num) 14
    refine le_trans ?_ (h2.trans h1)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  have hAB : 7.38 * A ≤ B := by
    have h1 : B = Real.exp t * A := by rw [hA, hB, ← Real.exp_add]; congr 1; ring
    have h2 : (7.38 : ℝ) ≤ Real.exp t := by
      have h3 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := Real.exp_one_gt_d9
      have h5 : Real.exp 2 ≤ Real.exp t := Real.exp_le_exp.2 ht
      nlinarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hs : Real.exp (-t) ^ 2 ≤ 0.0184 := by
    have h1 : Real.exp (-t) ^ 2 = (Real.exp (2 * t))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : (54.4 : ℝ) ≤ Real.exp (2 * t) := by
      have h3 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      have h5 : Real.exp 4 ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
      rw [h3] at h4; norm_num at h4 ⊢; linarith
    rw [h1, inv_le_comm₀ (by positivity) (by norm_num)]; exact le_trans (by norm_num) h2
  have hE : Es (Real.exp (-t)) ≤ 1.00503 := by
    have h1 := Es_tail (Real.exp_pos (-t)).le (Real.exp_le_one_iff.2 (by linarith))
    have h2 := cc_lt; have h3 := cc_gt
    nlinarith [sq_nonneg (Real.exp (-t))]
  have hf : ff t ≤ 1.00503 * ((B + 1) / 2) := by
    rw [ff_eq ht0]
    have h1 : Real.exp (-(1.9 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-(1.9 * t))
    have h3 : 0 < B := Real.exp_pos _
    exact mul_le_mul hE (by linarith) (by positivity) (by norm_num)
  have hc : 0.6366 * B ≤ cc * Real.cosh (2.9 * t) := by
    rw [Real.cosh_eq]
    have h1 := cc_gt; have h2 := Real.exp_pos (-(2.9 * t)); have h3 : 0 < B := Real.exp_pos _
    calc 0.6366 * B = 1.2732 * (B / 2) := by ring
      _ ≤ cc * ((B + Real.exp (-(2.9 * t))) / 2) := mul_le_mul h1.le (by linarith) (by positivity) cc_pos.le
  have z1 : |Z1 t| ≤ 0.2989043 * ((A + 1) / 2) + 13.36 := by
    have h1 : Real.cosh (1.9 * t) ≤ (A + 1) / 2 := by
      rw [Real.cosh_eq]; have : Real.exp (-(1.9 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    unfold Z1 lam
    refine (abs_sub _ _).trans (add_le_add ?_ (F1_abs t))
    rw [abs_of_nonneg (by positivity)]; linarith
  have z2 : |Z2 t| ≤ 1 / 4 * ((A + 1) / 2) + 16.87 := by
    have h1 : Real.cosh (0.9 * t) ≤ (A + 1) / 2 := by
      rw [Real.cosh_eq]; have h2 : Real.exp (-(0.9 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : Real.exp (0.9 * t) ≤ A := Real.exp_le_exp.2 (by linarith)
      linarith
    unfold Z2
    refine (abs_sub _ _).trans (add_le_add ?_ (F2_abs t))
    rw [abs_of_nonneg (by positivity)]; linarith
  have hm := min_le_right (t ^ 2) (0.01 : ℝ)
  have he := eps0_pos
  have hS : SS t = cc * Real.cosh (2.9 * t) - ff t := rfl
  rw [hS]; linarith

/-- **eq:C5** -/
theorem numC5 : NumC5 := fun t ht => by
  rcases le_total t 2 with h | h
  · exact c5_small ht h
  · exact c5_large h

end Hub.C5

#print axioms Hub.C5.numC5
