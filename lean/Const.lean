/-
Const.lean: the constants d_*, u_*, μ̄, s_* of Section 6.3 with their bounds, and proofs (kernel
arithmetic with integers, `decide +kernel`, no `native_decide`) of
c - E(e^{-τ₀}) ≥ 0.01285 (eq:C6) and c - E(s_*) ≥ 0.01260 (Table tab:num).
-/
import Split

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- `d_*` -/
noncomputable def dst : ℝ := √Asp / 2 * Real.exp ((Mx + 1 / 2) * tau0) / (1 - om)
/-- `u_*` -/
noncomputable def ust : ℝ :=
  max (Real.exp (tau0 / 2) / (1 - dst) - 1) (1 - Real.exp (-(tau0 / 2)) / (1 + dst))
/-- `μ̄` -/
noncomputable def mubar : ℝ := Real.exp ((1 + Mx) * tau0) * Asp / (4 * (1 - om) * (1 - dst) ^ 2)
/-- `s_*` -/
noncomputable def sst : ℝ := Real.exp (-tau0) / (1 - dst) ^ 2

lemma dst_nonneg : 0 ≤ dst := by
  have : 0 < 1 - om := by linarith [om_lt]
  unfold dst; positivity
lemma dst_le : dst ≤ 0.00020830 := by
  have h1 := sqrtA_le; have h2 := om_le
  have h3 : Real.exp ((Mx + 1 / 2) * tau0) ≤ 1.0740121 := by
    refine (exp_bds (by unfold Mx tau0; norm_num) (by unfold Mx tau0; norm_num)).2.trans ?_
    unfold Mx tau0; norm_num
  unfold dst; rw [div_le_iff₀ (by linarith)]
  have h4 : √Asp / 2 * Real.exp ((Mx + 1 / 2) * tau0) ≤ 3.8729834e-4 / 2 * 1.0740121 :=
    mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by norm_num)
  refine h4.trans ?_
  have h5 : (0.00020830 : ℝ) * (1 - 0.00149822) ≤ 0.00020830 * (1 - om) := by linarith
  refine le_trans ?_ h5; norm_num

lemma exp_neg_le {y b : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : 1 ≤ b * (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) : Real.exp (-y) ≤ b := by
  have h1 := (exp_bds hy hy1).1
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-y)).le
  rw [h2] at h4
  exact le_of_mul_le_mul_right (h4.trans h) h3

lemma ust_le : ust ≤ 0.01077 := by
  have h1 := dst_le; have h0 := dst_nonneg
  apply max_le
  · have h2 : Real.exp (tau0 / 2) ≤ 1.01055533 := by
      refine (exp_bds (by unfold tau0; norm_num) (by unfold tau0; norm_num)).2.trans ?_
      unfold tau0; norm_num
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    norm_num at h1 h2 ⊢; linarith
  · have h2 : 1 - tau0 / 2 ≤ Real.exp (-(tau0 / 2)) := by
      have := Real.add_one_le_exp (-(tau0 / 2)); linarith
    rw [sub_le_comm, le_div_iff₀ (by linarith)]
    refine le_trans ?_ h2; unfold tau0; norm_num at h1 ⊢; linarith

lemma mubar_le : mubar ≤ 4.1e-8 := by
  have h1 := dst_le; have h0 := dst_nonneg; have h2 := om_le
  have h3 : Real.exp ((1 + Mx) * tau0) ≤ 1.0854 := by
    refine (exp_bds (by unfold Mx tau0; norm_num) (by unfold Mx tau0; norm_num)).2.trans ?_
    unfold Mx tau0; norm_num
  have h4 : (0.9995 : ℝ) ≤ (1 - dst) ^ 2 := by nlinarith
  have h5 : (0.9985 : ℝ) ≤ 1 - om := by norm_num at h2 ⊢; linarith
  have h6 : 4 * (0.9985 * 0.9995 : ℝ) ≤ 4 * (1 - om) * (1 - dst) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h5 h4 (by norm_num) (by linarith)) (by norm_num)
  unfold mubar; rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h6)]
  calc _ ≤ 1.0854 * Asp := mul_le_mul_of_nonneg_right h3 Asp_pos.le
    _ ≤ 4.1e-8 * (4 * (0.9985 * 0.9995)) := by unfold Asp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

lemma sst_nonneg : 0 ≤ sst := by unfold sst; positivity
lemma sst_le : sst ≤ 0.9796271 := by
  have h1 := dst_le; have h0 := dst_nonneg
  have h2 : Real.exp (-tau0) ≤ 0.97921898 :=
    exp_neg_le (by unfold tau0; norm_num) (by unfold tau0; norm_num) (by unfold tau0; norm_num)
  have h4 : (0.99979170 : ℝ) ^ 2 ≤ (1 - dst) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num at h1 ⊢; linarith) 2
  unfold sst; rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h4)]
  refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by norm_num)))
  norm_num

/-! ### Lower bounds for `c - E(s)` with integers -/
/-- scale of the integer arithmetic -/
def PP : ℕ := 10 ^ 14
/-- `r ≤ P a_{m+1}²`, `w ≥ P s^{2(m+1)}`; adds `r (P-w)/P` for the next `f` indices -/
def loop (S : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, m, r, w, acc =>
      loop S f (m + 1) (r * (2 * m + 1) ^ 2 / (2 * m + 4) ^ 2) (w * S / PP + 1) (acc + r * (PP - w) / PP)

lemma loop_le {s2 : ℝ} (h0 : 0 ≤ s2) {S : ℕ} (hS : (PP : ℝ) * s2 ≤ S) :
    ∀ (f m r w acc : ℕ), (r : ℝ) ≤ PP * an (m + 1) ^ 2 → (PP : ℝ) * s2 ^ (m + 1) ≤ w →
      (loop S f m r w acc : ℝ) ≤ acc
        + PP * ∑ j ∈ range f, an (m + 1 + j) ^ 2 * max 0 (1 - s2 ^ (m + 1 + j)) := by
  have hP : (0 : ℝ) < PP := by unfold PP; norm_num
  intro f
  induction f with
  | zero => intro m r w acc _ _; simp [loop]
  | succ f ih =>
    intro m r w acc hr hw
    have h1 : ((r * (2 * m + 1) ^ 2 / (2 * m + 4) ^ 2 : ℕ) : ℝ) ≤ PP * an (m + 1 + 1) ^ 2 := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      have e : an (m + 1 + 1) = (2 * m + 1) / (2 * m + 4) * an (m + 1) := by
        have h := an_rec (m + 1); push_cast at h
        have h2 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
        apply mul_left_cancel₀ h2
        rw [← mul_assoc, mul_div_cancel₀ _ h2]; linear_combination 2 * h
      rw [e, div_le_iff₀ (by positivity)]
      have h2 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
      calc _ ≤ PP * an (m + 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right hr (sq_nonneg _)
        _ = _ := by field_simp; ring
    have h2 : (PP : ℝ) * s2 ^ (m + 1 + 1) ≤ ((w * S / PP + 1 : ℕ) : ℝ) := by
      have h3 : ((w * S : ℕ) : ℝ) / PP ≤ ((w * S / PP + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hP]
        have h4 := Nat.lt_div_mul_add (a := w * S) (b := PP) (by unfold PP; norm_num)
        have h5 : w * S ≤ (w * S / PP + 1) * PP := by rw [add_mul, one_mul]; exact h4.le
        exact_mod_cast h5
      refine le_trans ?_ h3
      rw [le_div_iff₀ hP]; push_cast
      have := mul_le_mul hw hS (mul_nonneg hP.le h0) (Nat.cast_nonneg w)
      calc _ = PP * s2 ^ (m + 1) * (PP * s2) := by ring
        _ ≤ _ := this
    have h3 := ih (m + 1) _ _ (acc + r * (PP - w) / PP) h1 h2
    have h4 : ((r * (PP - w) / PP : ℕ) : ℝ) ≤ PP * (an (m + 1) ^ 2 * max 0 (1 - s2 ^ (m + 1))) := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hP]; push_cast
      have h5 : ((PP - w : ℕ) : ℝ) ≤ PP * max 0 (1 - s2 ^ (m + 1)) := by
        rcases le_total w PP with h | h
        · rw [Nat.cast_sub h]
          have := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - s2 ^ (m + 1))) hP.le
          linarith
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact mul_nonneg hP.le (le_max_left _ _)
      calc _ ≤ PP * an (m + 1) ^ 2 * (PP * max 0 (1 - s2 ^ (m + 1))) :=
            mul_le_mul hr h5 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    rw [loop, sum_range_succ', add_zero, mul_add]
    have e : ∑ j ∈ range f, an (m + 1 + (j + 1)) ^ 2 * max 0 (1 - s2 ^ (m + 1 + (j + 1)))
        = ∑ j ∈ range f, an (m + 1 + 1 + j) ^ 2 * max 0 (1 - s2 ^ (m + 1 + 1 + j)) :=
      sum_congr rfl fun j _ => by rw [show m + 1 + (j + 1) = m + 1 + 1 + j by ring]
    rw [e]
    push_cast at h3 h4 ⊢; linarith

theorem gain_num {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {S T : ℕ} (hS : (PP : ℝ) * s ^ 2 ≤ S)
    (hT : T ≤ loop S 199 0 (PP / 4) S 0) : (T : ℝ) / PP ≤ cc - Es s := by
  have hP : (0 : ℝ) < PP := by unfold PP; norm_num
  have h := loop_le (sq_nonneg s) hS 199 0 (PP / 4) S 0
    (by rw [zero_add, an_succ, an_zero]; refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; ring)
    (by simpa using hS)
  rw [div_le_iff₀ hP]
  have h2 : (T : ℝ) ≤ loop S 199 0 (PP / 4) S 0 := by exact_mod_cast hT
  refine h2.trans (h.trans ?_)
  rw [Nat.cast_zero, zero_add, mul_comm (cc - Es s)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (gain_ge h0 h1 200)) hP.le
  rw [sum_range_succ' _ 199]
  simp only [mul_zero, pow_zero, sub_self, add_zero, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, max_eq_right (sub_nonneg.2 (pow_le_one₀ h0 h1)), add_comm 1 j]

/-- eq:C6, first part -/
theorem gain_out : 0.01285 ≤ cc - Es (Real.exp (-tau0)) := by
  have h : ((1285 * 10 ^ 9 : ℕ) : ℝ) / PP ≤ cc - Es (Real.exp (-tau0)) := by
    apply gain_num (S := 95887011000000) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith [tau0_pos]))
    · have h2 : Real.exp (-tau0) ^ 2 ≤ 0.9588701 := by
        rw [← Real.exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * -tau0 = -0.042 := by unfold tau0; norm_num
        rw [this]
        exact exp_neg_le (by norm_num) (by norm_num) (by norm_num)
      unfold PP; push_cast; norm_num at h2 ⊢; linarith
    · decide +kernel
  refine le_trans (le_of_eq ?_) h
  unfold PP; norm_num

/-- `c - E(s_*) ≥ 0.01260`, Table tab:num -/
theorem gain_sst : 0.01260 ≤ cc - Es sst := by
  have hs := sst_le
  have h : ((1260 * 10 ^ 9 : ℕ) : ℝ) / PP ≤ cc - Es sst := by
    apply gain_num (S := 95966926000000) sst_nonneg (hs.trans (by norm_num))
    · have h2 := pow_le_pow_left₀ sst_nonneg hs 2
      unfold PP; push_cast; norm_num at h2 ⊢; linarith
    · decide +kernel
  refine le_trans (le_of_eq ?_) h
  unfold PP; norm_num

end Hub

#print axioms Hub.ust_le
#print axioms Hub.mubar_le
#print axioms Hub.gain_out
#print axioms Hub.gain_sst
