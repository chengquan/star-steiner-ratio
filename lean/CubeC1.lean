/-
CubeC1.lean: eq:C1 of Theorem thm:cube for `0 ≤ w² ≤ 8`: `T_1(w) + 0.392 √π e^{-w²} > 0`, `p = 3/2`.
In `z = w²`: eight terms of `T_1`, the tail from `∑_n c_{1,n} = d_1`, and 59 cells on which every term is monotone.
The grid is made by cube_data.py and is not trusted: the kernel checks every cell.
-/
import CubePhase
import GamTrans
import NumExp
import Weights

open Finset
open scoped Real

namespace Hub.Cube

/-- `a_n` as a rational number -/
def aR : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((n : ℚ) - 1 / 2) / (n + 1) * aR n

lemma aR_eq (n : ℕ) : ((aR n : ℚ) : ℝ) = an n := by
  induction n with
  | zero => simp [aR, an_zero]
  | succ n ih => rw [aR, Rat.cast_mul, ih, an_succ]; push_cast; ring

/-- `c_{1,n}` -/
def cR (n : ℕ) : ℚ := -2 * aR n * aR (n + 1)
lemma cR_eq (n : ℕ) : ((cR n : ℚ) : ℝ) = -2 * an n * an (n + 1) := by unfold cR; push_cast; rw [aR_eq, aR_eq]
lemma cR_nonpos (n : ℕ) : ((cR (n + 1) : ℚ) : ℝ) ≤ 0 := by rw [cR_eq]; exact c_nonpos 1 n le_rfl

/-- the bracket of the term `n` -/
noncomputable def br (n : ℕ) (z : ℝ) : ℝ := (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) - 1) ^ 2 + z) + (2 * (n : ℝ) + 2) / ((2 * (n : ℝ) + 2) ^ 2 + z)

lemma br_anti {n : ℕ} (hn : 1 ≤ n) {a z : ℝ} (ha : 0 ≤ a) (h : a ≤ z) : br n z ≤ br n a := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  unfold br; gcongr

lemma br_nonneg {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ br n z := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  unfold br; positivity

lemma br_zero {n : ℕ} (hn : 1 ≤ n) : br n 0 = 1 / (2 * (n : ℝ) - 1) + 1 / (2 * (n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  unfold br; field_simp; ring

lemma br_le_two {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) : br n z ≤ 2 := by
  refine (br_anti hn le_rfl hz).trans ?_
  rw [br_zero hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (2 * (n : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 1 / (2 * (n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma br_tail (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : br (n + 8) z ≤ 11 / 90 := by
  refine (br_anti (by omega) le_rfl hz).trans ?_
  rw [br_zero (by omega)]; push_cast
  have hn : (0 : ℝ) ≤ n := by positivity
  have h1 : 1 / (2 * ((n : ℝ) + 8) - 1) ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (2 * ((n : ℝ) + 8) + 2) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma TT_one (w : ℝ) : TT 1 1.5 w = ∑' n : ℕ, ((cR n : ℚ) : ℝ) * br n (w ^ 2) := by
  unfold TT br; refine tsum_congr fun n => ?_
  rw [cR_eq]; push_cast
  rw [show (1 : ℝ) - 1 / 2 + 2 * n - 1.5 = 2 * n - 1 by ring, show (1 : ℝ) - 1 / 2 + 2 * n + 1.5 = 2 * n + 2 by ring]

lemma cR_sum : HasSum (fun n => ((cR n : ℚ) : ℝ)) (dk 1) := by
  have h := (b_summable (s := 1) zero_le_one le_rfl 1).hasSum
  have e : (∑' n : ℕ, -2 * an n * an (n + 1) * (1 : ℝ) ^ (1 + 2 * n)) = dk 1 := bk_one le_rfl
  rw [e] at h
  refine h.congr_fun ?_ |> fun h => h
  intro n; rw [cR_eq]; simp

/-- eight terms and the tail -/
lemma TT_ge (w : ℝ) : ∑ n ∈ range 8, ((cR n : ℚ) : ℝ) * br n (w ^ 2) + 11 / 90 * (dk 1 - ∑ n ∈ range 8, ((cR n : ℚ) : ℝ)) ≤ TT 1 1.5 w := by
  have hz := sq_nonneg w
  have hs : Summable fun n : ℕ => ((cR n : ℚ) : ℝ) * br n (w ^ 2) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine Summable.of_norm_bounded _ (((summable_nat_add_iff 1).2 cR_sum.summable).norm.mul_right 2) fun n => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (br_nonneg (by omega) hz)]; exact br_le_two (by omega) hz
  rw [TT_one, ← sum_add_tsum_nat_add 8 hs]
  have h1 := (hasSum_nat_add_iff' 8).2 cR_sum
  have h2 := hasSum_le (fun n => ?_) (h1.mul_left (11 / 90)) ((summable_nat_add_iff 8).2 hs).hasSum
  · linarith
  · have := mul_le_mul_of_nonpos_left (br_tail n hz) (cR_nonpos (n + 7))
    rw [mul_comm]; exact this

/-! ### the checker -/

/-- `∑_{n=1}^{N} c_n br_n(a)` -/
def Vs : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, a => Vs n a + cR (n + 1) * ((2 * n + 1) / ((2 * n + 1) ^ 2 + a) + (2 * n + 4) / ((2 * n + 4) ^ 2 + a))

def ok (a b : ℕ) : Bool :=
  decide (a < b) && decide (0 < 2 / (4 + (b : ℚ) / 1000) + 69478 / 100000 * ((C5.eLo (b * 10 ^ 17) : ℚ) / 10 ^ 20)
    - 1 / (1 + (a : ℚ) / 1000) + Vs 7 ((a : ℚ) / 1000) - 2 / 10000)
def oks : List ℕ → Bool
  | a :: b :: l => ok a b && oks (b :: l)
  | _ => true

def grid1 : List ℕ := [34, 82, 148, 235, 345, 478, 630, 796, 969, 1142, 1309, 1468, 1616, 1753, 1879, 1995, 2101, 2199,
  2289, 2373, 2451, 2524, 2593, 2658, 2720, 2779, 2836, 2892, 2946, 2999, 3051, 3103, 3154, 3206, 3258, 3311, 3365, 3420,
  3477, 3536, 3598, 3663, 3733, 3808, 3889, 3977, 4074, 4182, 4304, 4443, 4604, 4792, 5016, 5287, 5620, 6036, 6563, 7236, 8000]

set_option maxRecDepth 100000 in
lemma grid1_ok : oks (0 :: grid1) = true := by decide +kernel
lemma tail_ok : -(2 / 10000) ≤ 11 / 90 * (8488 / 10000 - (cR 0 + cR 1 + cR 2 + cR 3 + cR 4 + cR 5 + cR 6 + cR 7)) := by
  decide +kernel

/-! ### soundness -/

lemma Vs_le {a : ℚ} (ha : 0 ≤ a) {z : ℝ} (h : (a : ℝ) ≤ z) (N : ℕ) :
    ((Vs N a : ℚ) : ℝ) ≤ ∑ n ∈ range N, ((cR (n + 1) : ℚ) : ℝ) * br (n + 1) z := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  induction N with
  | zero => simp [Vs]
  | succ N ih =>
    rw [sum_range_succ, Vs, Rat.cast_add]
    refine add_le_add ih ?_
    have h1 := mul_le_mul_of_nonpos_left (br_anti (n := N + 1) (by omega) ha' h) (cR_nonpos N)
    refine le_trans (le_of_eq ?_) h1
    unfold br; push_cast; congr 3 <;> ring

/-- the function of eq:C1 -/
noncomputable def G1 (w : ℝ) : ℝ := TT 1 1.5 w + 0.392 * √π * Real.exp (-w ^ 2)

lemma ok_sound {a b : ℕ} (h : ok a b = true) {w : ℝ} (h1 : (a : ℝ) / 1000 ≤ w ^ 2) (h2 : w ^ 2 ≤ (b : ℝ) / 1000) :
    0 < G1 w := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := (Rat.cast_lt (K := ℝ)).2 h.2
  have ht := (Rat.cast_le (K := ℝ)).2 tail_ok
  have hV := Vs_le (a := (a : ℚ) / 1000) (by positivity) (z := w ^ 2) (by push_cast; exact h1) 7
  have hT := TT_ge w
  have hz := sq_nonneg w
  rw [sum_range_succ' (fun n => ((cR n : ℚ) : ℝ) * br n (w ^ 2))] at hT
  have c0 : ((cR 0 : ℚ) : ℝ) = 1 := by unfold cR aR aR; norm_num
  have b0 : br 0 (w ^ 2) = 2 / (4 + w ^ 2) - 1 / (1 + w ^ 2) := by unfold br; push_cast; ring
  have m1 : 2 / (4 + (b : ℝ) / 1000) ≤ 2 / (4 + w ^ 2) := by gcongr
  have m2 : 1 / (1 + w ^ 2) ≤ 1 / (1 + (a : ℝ) / 1000) := by gcongr
  have hd : 0.8488 ≤ dk 1 := by rw [dk_one]; linarith [cc_gt]
  have e1 : (C5.eLo (b * 10 ^ 17) : ℝ) / 10 ^ 20 ≤ Real.exp (-w ^ 2) := by
    have h3 := C5.eLo_le (b * 10 ^ 17)
    have hX : ((b * 10 ^ 17 : ℕ) : ℝ) / 10 ^ 20 = (b : ℝ) / 1000 := by push_cast; ring
    rw [hX] at h3
    have h4 : Real.exp (-((b : ℝ) / 1000)) ≤ Real.exp (-w ^ 2) := Real.exp_le_exp.2 (neg_le_neg h2)
    rw [div_le_iff₀ (by positivity), mul_comm (Real.exp _)]
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hpi : 1.7724 ≤ √π := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d4])
  have e2 : 69478 / 100000 * ((C5.eLo (b * 10 ^ 17) : ℝ) / 10 ^ 20) ≤ 0.392 * √π * Real.exp (-w ^ 2) :=
    mul_le_mul (by linarith) e1 (by positivity) (by positivity)
  rw [c0, one_mul, b0] at hT
  simp only [sum_range_succ, sum_range_zero, zero_add] at hT hV
  push_cast at hc ht hV
  unfold G1
  linarith

lemma oks_sound : ∀ (l : List ℕ) (a : ℕ), oks (a :: l) = true → ∀ w : ℝ, (a : ℝ) / 1000 ≤ w ^ 2 →
    w ^ 2 < ((a :: l).getLast (List.cons_ne_nil _ _) : ℝ) / 1000 → 0 < G1 w := by
  intro l
  induction l with
  | nil => intro a _ w h1 h2; simp only [List.getLast_singleton] at h2; linarith
  | cons b l ih =>
    intro a h w h1 h2
    rw [oks, Bool.and_eq_true] at h
    rcases le_or_lt (w ^ 2) ((b : ℝ) / 1000) with h3 | h3
    · exact ok_sound h.1 h1 h3
    · refine ih b h.2 w h3.le ?_
      rwa [List.getLast_cons (List.cons_ne_nil b l)] at h2

/-- **eq:C1** for `w² < 8` (paper: `0 ≤ w ≤ 2.46`) -/
theorem numC1 {w : ℝ} (h : w ^ 2 < 8) : 0 < TT 1 1.5 w + 0.392 * √π * Real.exp (-w ^ 2) := by
  refine oks_sound grid1 0 grid1_ok w (by simpa using sq_nonneg w) (h.trans_le ?_)
  rw [show (0 :: grid1).getLast (List.cons_ne_nil _ _) = 8000 by decide]; norm_num

/-- the first bracket has a nonnegative transform -/
theorem first_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ TT 1 1.5 w + 0.392 * √π * Real.exp (-w ^ 2) := by
  rcases lt_or_le (w ^ 2) 8 with h | h
  · exact (numC1 h).le
  · exact add_nonneg (TT1_nonneg hw h) (by positivity)

end Hub.Cube

#print axioms Hub.Cube.first_nonneg
