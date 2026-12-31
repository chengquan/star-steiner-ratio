/-
Split.lean: Section 6.1.  From the measure ξ of Section 5 to the normalised measure q on the ring
S = {|t| ≤ τ₀}:  ω, eq:Sup, eq:Dbl, the mean of |1 - s e^{iφ}| and the moments q_k.
-/
import Averages
import Mathlib.Data.Complex.Exponential

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- `ω` -/
noncomputable def om : ℝ := (Real.exp (Mx * tau0) - 1) / tau0 * √Asp + Asp / tau0 ^ 2
/-- `Sup f` of eq:Sup as a function of `f₀`, the error and `f_max` -/
noncomputable def SupF (f0 r fm : ℝ) : ℝ :=
  min (f0 + r + om * fm) (Real.exp (Mx * tau0) * (f0 + r)) / (1 - om)
/-- `Dbl f` of eq:Dbl -/
noncomputable def DblF (f0 r fm : ℝ) : ℝ :=
  min (f0 + r + (2 * om + om ^ 2) * fm) (Real.exp (2 * (Mx * tau0)) * (f0 + r)) / (1 - om) ^ 2

/-! ### numbers -/
lemma exp_bds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x ∧
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  have h2 := Real.sum_le_exp_of_nonneg h0 4
  rw [abs_of_nonneg h0, abs_le] at h
  norm_num [sum_range_succ, Nat.factorial] at h h2
  constructor
  · linarith
  · linarith [h.2]

lemma sqrtA_le : √Asp ≤ 3.8729834e-4 := by
  apply Real.sqrt_le_iff.2; unfold Asp; constructor <;> norm_num
lemma exMt_le : Real.exp (Mx * tau0) ≤ 1.06279278 := by
  have h := (exp_bds (x := Mx * tau0) (by unfold Mx tau0; norm_num) (by unfold Mx tau0; norm_num)).2
  refine h.trans ?_; unfold Mx tau0; norm_num
lemma exMt_ge : 1 ≤ Real.exp (Mx * tau0) := Real.one_le_exp (by unfold Mx tau0; norm_num)
lemma om_le : om ≤ 0.00149822 := by
  have h1 := sqrtA_le; have h2 := exMt_le; have h3 := exMt_ge
  have h4 : (Real.exp (Mx * tau0) - 1) / tau0 ≤ 2.9901324 := by
    unfold tau0 at h2 ⊢; rw [div_le_iff₀ (by norm_num)]; linarith
  have h5 : (Real.exp (Mx * tau0) - 1) / tau0 * √Asp ≤ 2.9901324 * 3.8729834e-4 :=
    mul_le_mul h4 h1 (Real.sqrt_nonneg _) (by norm_num)
  have h6 : Asp / tau0 ^ 2 ≤ 3.401361e-4 := by unfold Asp tau0; norm_num
  unfold om; norm_num at h5 h6 ⊢; linarith
lemma om_nonneg : 0 ≤ om := by
  have h3 := exMt_ge
  have : 0 < tau0 := by unfold tau0; norm_num
  have := Asp_pos
  unfold om; have h4 : 0 ≤ Real.exp (Mx * tau0) - 1 := by linarith
  positivity
lemma om_lt : om < 1 := om_le.trans_lt (by norm_num)
lemma tau0_pos : 0 < tau0 := by unfold tau0; norm_num

/-! ### the restricted density -/
section
variable {ι : Type} [Fintype ι] {x t : ι → ℝ} {e : ι → ℂ} {D : ℕ → ℝ}

/-- `1_S ρ^{-M}` -/
noncomputable def gS (t : ℝ) : ℝ := if |t| ≤ tau0 then Real.exp (-(Mx * t)) else 0
lemma gS_nonneg (t : ℝ) : 0 ≤ gS t := by unfold gS; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
lemma gS_le (t : ℝ) : gS t ≤ Real.exp (Mx * tau0) := by
  unfold gS; split_ifs with h
  · apply Real.exp_le_exp.2
    have := (abs_le.1 h).1
    have : 0 < Mx := by unfold Mx; norm_num
    nlinarith
  · exact (Real.exp_pos _).le

/-- convexity: `|e^{-y} - 1| ≤ (e^m - 1)/m · |y|` for `|y| ≤ m` -/
lemma exp_chord {y m : ℝ} (hm : 0 < m) (h : |y| ≤ m) :
    |Real.exp y - 1| ≤ (Real.exp m - 1) / m * |y| := by
  have key : ∀ z, 0 ≤ z → z ≤ m → Real.exp z - 1 ≤ (Real.exp m - 1) / m * z := fun z h0 h1 => by
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ m)
      (show 0 ≤ 1 - z / m by rw [sub_nonneg, div_le_one hm]; exact h1) (div_nonneg h0 hm.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    rw [div_mul_cancel₀ _ hm.ne'] at hc
    have : (Real.exp m - 1) / m * z = z / m * Real.exp m - z / m := by ring
    linarith
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h ⊢
    rw [abs_of_nonneg (by linarith [Real.one_le_exp hy])]; exact key y hy h
  · rw [abs_of_nonpos hy] at h ⊢
    have h1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.2 hy
    rw [abs_of_nonpos (by linarith)]
    refine le_trans ?_ (key (-y) (by linarith) h)
    -- 1 - e^y ≤ e^{-y} - 1
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y, Real.exp_pos (-y), sq_nonneg (Real.exp y - Real.exp (-y)),
      sq_nonneg (Real.exp y - 1), sq_nonneg (Real.exp (-y) - 1)]

variable (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
  (R : ∑ i, x i * min (t i ^ 2) 0.01 ≤ Asp)

lemma min_sq {t : ℝ} (h : |t| ≤ tau0) : min (t ^ 2) 0.01 = t ^ 2 := by
  apply min_eq_left
  have h2 := pow_le_pow_left₀ (abs_nonneg t) h 2
  rw [sq_abs] at h2; refine h2.trans ?_; unfold tau0; norm_num
lemma min_out {t : ℝ} (h : ¬ |t| ≤ tau0) : tau0 ^ 2 ≤ min (t ^ 2) 0.01 := by
  push_neg at h; apply le_min
  · rw [← sq_abs t]; exact pow_le_pow_left₀ tau0_pos.le h.le 2
  · unfold tau0; norm_num

include hx R in
/-- `∫_S t² dξ ≤ A` -/
lemma sq_S : ∑ i, x i * (if |t i| ≤ tau0 then t i ^ 2 else 0) ≤ Asp := by
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)) R
  split_ifs with h
  · rw [min_sq h]
  · exact le_min (sq_nonneg _) (by norm_num)

include hx hx1 R in
/-- `∫_S |t| dξ ≤ √A` -/
lemma abs_S : ∑ i, x i * (if |t i| ≤ tau0 then |t i| else 0) ≤ √Asp := by
  apply Real.le_sqrt_of_sq_le
  have h : (∑ i, x i * (if |t i| ≤ tau0 then |t i| else 0)) ^ 2
      ≤ (∑ i, x i) * ∑ i, x i * (if |t i| ≤ tau0 then t i ^ 2 else 0) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro i _; exact hx i
    · intro i _; have := hx i; split_ifs <;> positivity
    · intro i _; split_ifs
      · rw [mul_pow, sq_abs]; ring
      · simp
  rw [hx1, one_mul] at h
  exact h.trans (sq_S hx R)

include hx R in
/-- `ξ(O) ≤ A/τ₀²` -/
lemma mass_O : ∑ i, x i * (if |t i| ≤ tau0 then 0 else 1) ≤ Asp / tau0 ^ 2 := by
  rw [le_div_iff₀ (pow_pos tau0_pos 2), sum_mul]
  refine le_trans (sum_le_sum fun i _ => ?_) R
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hx i)
  split_ifs with h
  · rw [zero_mul]; exact le_min (sq_nonneg _) (by norm_num)
  · rw [one_mul]; exact min_out h

include hx hx1 R in
/-- `∫ |1_S ρ^{-M} - 1| dξ ≤ ω` -/
lemma dens : ∑ i, x i * |gS (t i) - 1| ≤ om := by
  have hM : 0 < Mx := by unfold Mx; norm_num
  have ht := tau0_pos
  have h1 : ∀ i, x i * |gS (t i) - 1| ≤ (Real.exp (Mx * tau0) - 1) / tau0
      * (x i * (if |t i| ≤ tau0 then |t i| else 0)) + x i * (if |t i| ≤ tau0 then 0 else 1) := fun i => by
    unfold gS; split_ifs with h
    · have h2 := exp_chord (y := -(Mx * t i)) (mul_pos hM ht)
        (by rw [abs_neg, abs_mul, abs_of_pos hM]; exact mul_le_mul_of_nonneg_left h hM.le)
      rw [abs_neg, abs_mul, abs_of_pos hM] at h2
      have e : (Real.exp (Mx * tau0) - 1) / (Mx * tau0) * (Mx * |t i|)
          = (Real.exp (Mx * tau0) - 1) / tau0 * |t i| := by
        have := hM.ne'; have := ht.ne'; field_simp; ring
      rw [e] at h2
      have := mul_le_mul_of_nonneg_left h2 (hx i)
      linarith
    · norm_num
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h3 : 0 ≤ (Real.exp (Mx * tau0) - 1) / tau0 := div_nonneg (by linarith [exMt_ge]) ht.le
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_S hx hx1 R) h3) (mass_O hx R)

/-- `Q = ∫_S ρ^{-M} dξ` -/
noncomputable def QS (x t : ι → ℝ) : ℝ := ∑ i, x i * gS (t i)

include hx hx1 R in
lemma QS_ge : 1 - om ≤ QS x t := by
  have h := dens hx hx1 R
  have h2 : ∑ i, x i * (1 - gS (t i)) ≤ ∑ i, x i * |gS (t i) - 1| :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (hx i)
  simp only [mul_sub, mul_one, sum_sub_distrib, hx1] at h2
  unfold QS; linarith

include hx hx1 R in
lemma QS_pos : 0 < QS x t := by linarith [QS_ge hx hx1 R, om_lt]

lemma div_helper {a m Q w : ℝ} (hw : w < 1) (hQ : 1 - w ≤ Q) (ha : a ≤ m) (hm : 0 ≤ m) :
    a / Q ≤ m / (1 - w) :=
  div_le_div₀ hm ha (by linarith) hQ

include hx hx1 R in
/-- eq:Sup -/
theorem Sup_le {f : ι → ℝ} {f0 r fm : ℝ} (hf0 : ∀ i, 0 ≤ f i) (hfm : ∀ i, f i ≤ fm)
    (hm : ∑ i, x i * f i ≤ f0 + r) :
    (∑ i, x i * gS (t i) * f i) / QS x t ≤ SupF f0 r fm := by
  have h0 : 0 ≤ ∑ i, x i * gS (t i) * f i :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hx i) (gS_nonneg _)) (hf0 i)
  have ha : ∑ i, x i * gS (t i) * f i ≤ f0 + r + om * fm := by
    have h1 : ∀ i, x i * gS (t i) * f i ≤ x i * f i + x i * |gS (t i) - 1| * fm := fun i => by
      have h2 := mul_nonneg (hx i) (abs_nonneg (gS (t i) - 1))
      have h3 := mul_le_mul_of_nonneg_left (hfm i) h2
      have h4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self (gS (t i) - 1)) (hx i)) (hf0 i)
      linarith
    have hfm0 : 0 ≤ fm := by
      obtain ⟨i⟩ : Nonempty ι := by
        by_contra h; rw [not_nonempty_iff] at h; simp at hx1
      exact (hf0 i).trans (hfm i)
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [sum_add_distrib, ← sum_mul]
    exact add_le_add hm (mul_le_mul_of_nonneg_right (dens hx hx1 R) hfm0)
  have hb : ∑ i, x i * gS (t i) * f i ≤ Real.exp (Mx * tau0) * (f0 + r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (gS_le (t i)) (mul_nonneg (hx i) (hf0 i))
    linarith
  exact div_helper om_lt (QS_ge hx hx1 R) (le_min ha hb) (h0.trans (le_min ha hb))

include hx hx1 R in
/-- eq:Dbl -/
theorem Dbl_le {f : ι → ι → ℝ} {f0 r fm : ℝ} (hf0 : ∀ i j, 0 ≤ f i j) (hfm : ∀ i j, f i j ≤ fm)
    (hm : ∑ i, ∑ j, x i * x j * f i j ≤ f0 + r) :
    (∑ i, ∑ j, (x i * gS (t i)) * (x j * gS (t j)) * f i j) / QS x t ^ 2 ≤ DblF f0 r fm := by
  have h0 : 0 ≤ ∑ i, ∑ j, (x i * gS (t i)) * (x j * gS (t j)) * f i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg
      (mul_nonneg (hx i) (gS_nonneg _)) (mul_nonneg (hx j) (gS_nonneg _))) (hf0 i j)
  have hfm0 : 0 ≤ fm := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hx1
    exact (hf0 i i).trans (hfm i i)
  have hd := dens hx hx1 R
  have hd0 : 0 ≤ ∑ i, x i * |gS (t i) - 1| := sum_nonneg fun i _ => mul_nonneg (hx i) (abs_nonneg _)
  have ha : ∑ i, ∑ j, (x i * gS (t i)) * (x j * gS (t j)) * f i j
      ≤ f0 + r + (2 * om + om ^ 2) * fm := by
    set d : ι → ℝ := fun i => |gS (t i) - 1| with hdd
    have h1 : ∀ i j, (x i * gS (t i)) * (x j * gS (t j)) * f i j ≤ x i * x j * f i j
        + ((x i * d i) * (x j * d j) + (x i * d i) * x j + x i * (x j * d j)) * fm := fun i j => by
      have h2 : gS (t i) * gS (t j) - 1 ≤ d i * d j + d i + d j := by
        have e : gS (t i) * gS (t j) - 1
            = (gS (t i) - 1) * (gS (t j) - 1) + (gS (t i) - 1) + (gS (t j) - 1) := by ring
        rw [e]
        refine add_le_add (add_le_add ?_ (le_abs_self _)) (le_abs_self _)
        rw [hdd]; simp only []; rw [← abs_mul]; exact le_abs_self _
      have hxx := mul_nonneg (hx i) (hx j)
      have h3 : 0 ≤ d i * d j + d i + d j := by simp only [hdd]; positivity
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hxx) (hf0 i j)
      have h5 := mul_le_mul_of_nonneg_left (hfm i j) (mul_nonneg hxx h3)
      linarith
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j).trans ?_
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
    rw [hx1]
    set S := ∑ i, x i * d i
    have hS : S ≤ om := hd
    have h6 : (S * S + S * 1 + 1 * S) * fm ≤ (2 * om + om ^ 2) * fm := by
      apply mul_le_mul_of_nonneg_right _ hfm0
      nlinarith [om_nonneg]
    linarith
  have hb : ∑ i, ∑ j, (x i * gS (t i)) * (x j * gS (t j)) * f i j
      ≤ Real.exp (2 * (Mx * tau0)) * (f0 + r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    rw [mul_sum]; refine sum_le_sum fun j _ => ?_
    have h1 : gS (t i) * gS (t j) ≤ Real.exp (2 * (Mx * tau0)) := by
      rw [two_mul, Real.exp_add]
      exact mul_le_mul (gS_le _) (gS_le _) (gS_nonneg _) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (hx i) (hx j)) (hf0 i j))
    linarith
  have hQ := QS_ge hx hx1 R
  have h1o : 0 < 1 - om := by linarith [om_lt]
  exact div_le_div₀ (h0.trans (le_min ha hb)) (le_min ha hb) (pow_pos h1o 2)
    (pow_le_pow_left₀ h1o.le hQ 2)

include hx hx1 R in
/-- Mean over `q` of a function whose distance from `f₀` is at most `c'` -/
theorem mean_le {f : ι → ℝ} {f0 r c' : ℝ} (hc : ∀ i, |f i - f0| ≤ c')
    (hm : |∑ i, x i * f i - f0| ≤ r) :
    ∑ i, x i * gS (t i) * (f i - f0) ≤ r + c' * om := by
  have e : ∑ i, x i * gS (t i) * (f i - f0)
      = (∑ i, x i * f i - f0) + ∑ i, x i * (gS (t i) - 1) * (f i - f0) := by
    have : ∀ i, x i * (gS (t i) - 1) * (f i - f0)
        = x i * gS (t i) * (f i - f0) - (x i * f i - x i * f0) := fun i => by ring
    simp only [this, sum_sub_distrib]; rw [← sum_mul univ x f0, hx1]; ring
  rw [e]
  refine add_le_add ((le_abs_self _).trans hm) ?_
  have hc0 : 0 ≤ c' := by
    obtain ⟨i⟩ : Nonempty ι := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hx1
    exact (abs_nonneg _).trans (hc i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dens hx hx1 R) hc0)
  rw [mul_sum]; refine sum_le_sum fun i _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hx i)]
  have := mul_le_mul_of_nonneg_left (hc i) (mul_nonneg (hx i) (abs_nonneg (gS (t i) - 1)))
  linarith

include hx hx1 R in
/-- `|q_k| ≤ (|ξ_k| + ω)/(1-ω)`, before the division -/
theorem mom_q {e : ι → ℂ} (he : ∀ i, ‖e i‖ = 1) (k : ℕ) :
    ‖∑ i, (x i * gS (t i)) • e i ^ k‖ ≤ ‖∑ i, x i • e i ^ k‖ + om := by
  have e1 : ∑ i, (x i * gS (t i)) • e i ^ k
      = ∑ i, x i • e i ^ k + ∑ i, (x i * (gS (t i) - 1)) • e i ^ k := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← add_smul]; congr 1; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
  refine le_trans (sum_le_sum fun i _ => ?_) (dens hx hx1 R)
  rw [norm_smul, norm_pow, he, one_pow, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hx i)]

end
end Hub

#print axioms Hub.om_le
#print axioms Hub.Sup_le
#print axioms Hub.Dbl_le
#print axioms Hub.mean_le
#print axioms Hub.mom_q
