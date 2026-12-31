/-
Lambda.lean: the eigenvalue bound Λ of Section 7.2 for the kernel H, from the moments of Section 5.
-/
import Config

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- upper bound for `|q_k|`, `k ≤ 48` -/
noncomputable def qb (k : ℕ) : ℝ :=
  if k = 0 then 1 else min 1 ((√(Vk 0 k * eps0) + lk 0 k + om) / (1 - om))
/-- the matrix `𝒬_{jk}` with `j+2, k+2` in place of `j, k` -/
noncomputable def Qb (j k : ℕ) : ℝ :=
  1 / 2 * (√(dk (j + 2)) * √(dk (k + 2))) * (qb ((j - k) + (k - j)) + qb (j + k + 4))

/-- Numerical statement (prove.py D, `lam`): the largest eigenvalue of `𝒬` is at most
`0.1111 - 4/(49π)`, by a positive vector `z`. -/
def NumLam : Prop := ∃ z : ℕ → ℝ, (∀ j ∈ range 23, 0 < z j) ∧
  ∀ j ∈ range 23, ∑ k ∈ range 23, Qb j k * z k ≤ (0.1111 - 4 / (49 * Real.pi)) * z j

lemma qb_nonneg (k : ℕ) : 0 ≤ qb k := by
  have h1 := lk_nonneg 0 k; have h2 := om_nonneg; have h3 := om_lt
  unfold qb; split_ifs
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (by positivity) (by linarith))
lemma Qb_symm (j k : ℕ) : Qb j k = Qb k j := by
  unfold Qb; rw [add_comm (j - k), add_comm j k, mul_comm (√(dk (j + 2)))]
lemma Qb_nonneg (j k : ℕ) : 0 ≤ Qb j k :=
  mul_nonneg (by positivity) (add_nonneg (qb_nonneg _) (qb_nonneg _))

lemma dk_partial (n : ℕ) : ∑ k ∈ range n, dk (k + 1) = cc * (1 - 1 / (2 * n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h : dk (n + 1) = cc * (1 / (2 * n + 1) - 1 / (2 * n + 3)) := by
      have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      have e : 4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1 = (2 * n + 1) * (2 * n + 3) := by push_cast; ring
      unfold dk; rw [e]; unfold cc; field_simp; ring
    rw [h]; push_cast; ring
/-- `∑_{k>24} d_k = 4/(49π)` -/
lemma dk_tail : HasSum (fun k : ℕ => dk (k + 23 + 2)) (4 / (49 * Real.pi)) := by
  have h := (hasSum_nat_add_iff' 24).2 dk_hasSum
  rw [dk_partial] at h
  convert h using 1
  unfold cc; have := Real.pi_ne_zero; push_cast; field_simp; ring

lemma re_mul_re (a b : ℂ) :
    a.re * b.re = 1 / 2 * (a * b).re + 1 / 2 * (a * (starRingEnd ℂ) b).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- Schur test -/
lemma schur {n : ℕ} {L : ℝ} {z a : ℕ → ℝ} (hz : ∀ j ∈ range n, 0 < z j)
    (h : ∀ j ∈ range n, ∑ k ∈ range n, Qb j k * z k ≤ L * z j) :
    ∑ j ∈ range n, ∑ k ∈ range n, Qb j k * (a j * a k) ≤ L * ∑ j ∈ range n, a j ^ 2 := by
  have h1 : ∀ j ∈ range n, ∀ k ∈ range n, Qb j k * (a j * a k)
      ≤ 1 / 2 * (Qb j k * (a j ^ 2 * (z k / z j))) + 1 / 2 * (Qb j k * (a k ^ 2 * (z j / z k))) := by
    intro j hj k hk
    have hzj := hz j hj; have hzk := hz k hk
    have h2 : a j * a k ≤ 1 / 2 * (a j ^ 2 * (z k / z j)) + 1 / 2 * (a k ^ 2 * (z j / z k)) := by
      have h3 : 0 ≤ (a j * z k - a k * z j) ^ 2 / (2 * (z j * z k)) := by positivity
      have h4 : (a j * z k - a k * z j) ^ 2 / (2 * (z j * z k))
          = 1 / 2 * (a j ^ 2 * (z k / z j)) + 1 / 2 * (a k ^ 2 * (z j / z k)) - a j * a k := by
        have := hzj.ne'; have := hzk.ne'; field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left h2 (Qb_nonneg j k); linarith
  refine (sum_le_sum fun j hj => sum_le_sum (h1 j hj)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have e : ∑ j ∈ range n, ∑ k ∈ range n, Qb j k * (a k ^ 2 * (z j / z k))
      = ∑ j ∈ range n, ∑ k ∈ range n, Qb j k * (a j ^ 2 * (z k / z j)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [Qb_symm]
  rw [e]
  have h2 : ∑ j ∈ range n, ∑ k ∈ range n, Qb j k * (a j ^ 2 * (z k / z j)) ≤ L * ∑ j ∈ range n, a j ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun j hj => ?_
    have hzj := hz j hj
    have e2 : ∑ k ∈ range n, Qb j k * (a j ^ 2 * (z k / z j))
        = a j ^ 2 / z j * ∑ k ∈ range n, Qb j k * z k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e2]
    refine (mul_le_mul_of_nonneg_left (h j hj) (by positivity)).trans (le_of_eq ?_)
    have := hzj.ne'; field_simp; ring
  linarith

namespace Raw
variable {ι : Type} [Fintype ι] (W : Raw ι)

/-- `|q_k|` -/
lemma qk_le (hT : TkPos) (k : ℕ) (hk : 1 ≤ k) :
    ‖∑ i, W.cfg.q i • W.cfg.e i ^ k‖ ≤ (√(Vk 0 k * eps0) + lk 0 k + om) / (1 - om) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : ∑ i, W.cfg.q i • W.cfg.e i ^ (m + 1)
      = (1 / W.Q : ℝ) • ∑ i, (W.x i * gS (W.t i)) • W.e i ^ (m + 1) := by
    have := W.sumS fun i => W.e i ^ (m + 1)
    refine Eq.trans this ?_
    rw [smul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1; ring
  rw [e1, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 W.Q_pos.le), one_div, inv_mul_eq_div]
  have h1 := mom_q W.hx0 W.hx1 W.R.spread W.he (m + 1)
  have h2 := W.R.mom 0 m
  have h3 : W.D m ≤ eps0 :=
    (single_le_sum (fun j _ => W.R.D_nonneg j) (self_mem_range_succ m)).trans (W.R.D_sum (m + 1))
  have h4 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (Vk_nonneg hT 0 (m + 1)))
  have h5 := lk_nonneg 0 (m + 1); have h6 := om_nonneg
  exact div_helper om_lt W.Q_ge (by linarith) (by positivity)

lemma qk_qb (hT : TkPos) (k : ℕ) : ‖∑ i, W.cfg.q i • W.cfg.e i ^ k‖ ≤ qb k := by
  have h1 : ‖∑ i, W.cfg.q i • W.cfg.e i ^ k‖ ≤ 1 := by
    rw [← W.cfg.hq1]; refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, norm_pow, W.cfg.he, one_pow, mul_one, Real.norm_of_nonneg (W.cfg.hq i).le]
  unfold qb; split_ifs with h
  · exact h1
  · exact le_min h1 (W.qk_le hT k (Nat.one_le_iff_ne_zero.2 h))

lemma qk_diff (hT : TkPos) (j k : ℕ) :
    ‖∑ i, W.cfg.q i • (W.cfg.e i ^ j * (starRingEnd ℂ) (W.cfg.e i ^ k))‖ ≤ qb ((j - k) + (k - j)) := by
  have hc := fun i => conj_mul_one (W.cfg.he i)
  rcases le_total k j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ∀ i, W.cfg.e i ^ (k + m) * (starRingEnd ℂ) (W.cfg.e i ^ k) = W.cfg.e i ^ m := fun i => by
      rw [map_pow, pow_add, mul_right_comm, ← mul_pow, hc, one_pow, one_mul]
    simp only [e]
    rw [show k + m - k + (k - (k + m)) = m by omega]; exact W.qk_qb hT m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ∀ i, W.cfg.q i • (W.cfg.e i ^ j * (starRingEnd ℂ) (W.cfg.e i ^ (j + m)))
        = (starRingEnd ℂ) (W.cfg.q i • W.cfg.e i ^ m) := fun i => by
      rw [map_pow, pow_add, ← mul_assoc, ← mul_pow, hc, one_pow, one_mul, Complex.real_smul,
        Complex.real_smul, map_mul, map_pow, Complex.conj_ofReal]
    simp only [e]
    rw [← map_sum, RCLike.norm_conj, show j - (j + m) + (j + m - j) = m by omega]
    exact W.qk_qb hT m

/-- the finite part `2 ≤ k ≤ 24` -/
lemma lam_fin (hT : TkPos) (hL : NumLam) (v : W.Si → ℝ) :
    ∑ k ∈ range 23, dk (k + 2) * ‖∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ (k + 2)‖ ^ 2
      ≤ (0.1111 - 4 / (49 * Real.pi)) * ∑ i, W.cfg.q i * v i ^ 2 := by
  obtain ⟨z, hz, hzL⟩ := hL
  set L := 0.1111 - 4 / (49 * Real.pi) with hLd
  have hL0 : 0 ≤ L := by
    have h1 : 4 / (49 * Real.pi) ≤ 4 / (49 * 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    rw [hLd]; norm_num at h1 ⊢; linarith
  set A : ℕ → ℂ := fun k => ∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ (k + 2) with hA
  set S := ∑ k ∈ range 23, dk (k + 2) * ‖A k‖ ^ 2 with hS
  set V := ∑ i, W.cfg.q i * v i ^ 2 with hV
  have hd : ∀ k, 0 < dk (k + 2) := fun k => dk_pos (by omega)
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => mul_nonneg (hd k).le (sq_nonneg _)
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (W.cfg.hq i).le (sq_nonneg _)
  set p : ℕ → W.Si → ℂ := fun k i => (starRingEnd ℂ) (A k) * W.cfg.e i ^ (k + 2) with hp
  set F : W.Si → ℝ := fun i => ∑ k ∈ range 23, dk (k + 2) * (p k i).re with hF
  have e1 : S = ∑ i, W.cfg.q i * (v i * F i) := by
    have a1 : ∀ k, ‖A k‖ ^ 2 = ∑ i, W.cfg.q i * v i * (p k i).re := fun k => by
      have b1 : ((starRingEnd ℂ) (A k) * A k).re = ‖A k‖ ^ 2 := by
        rw [norm_sq_eq]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [← b1]; conv_lhs => rw [show A k = ∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ (k + 2) from rfl]
      rw [show (starRingEnd ℂ) (∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ (k + 2)) = (starRingEnd ℂ) (A k) from rfl,
        mul_sum, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, Complex.smul_re, smul_eq_mul]
    rw [hS]; simp only [a1, hF, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h2 := W.cfg.E_cs v F
  rw [← e1] at h2
  have h3 : ∑ i, W.cfg.q i * F i ^ 2 ≤ L * S := by
    have a1 : ∑ i, W.cfg.q i * F i ^ 2 = ∑ j ∈ range 23, ∑ k ∈ range 23,
        dk (j + 2) * dk (k + 2) * ∑ i, W.cfg.q i * ((p j i).re * (p k i).re) := by
      have b1 : ∀ i, W.cfg.q i * F i ^ 2 = ∑ j ∈ range 23, ∑ k ∈ range 23,
          dk (j + 2) * dk (k + 2) * (W.cfg.q i * ((p j i).re * (p k i).re)) := fun i => by
        simp only [hF]; rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      simp only [b1]; rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [mul_sum]
    have a2 : ∀ j k, ∑ i, W.cfg.q i * ((p j i).re * (p k i).re)
        ≤ ‖A j‖ * ‖A k‖ * (1 / 2 * (qb ((j - k) + (k - j)) + qb (j + k + 4))) := fun j k => by
      have b1 : ∑ i, W.cfg.q i * ((p j i).re * (p k i).re)
          = 1 / 2 * ((starRingEnd ℂ) (A j) * (starRingEnd ℂ) (A k)
              * ∑ i, W.cfg.q i • W.cfg.e i ^ (j + k + 4)).re
            + 1 / 2 * ((starRingEnd ℂ) (A j) * A k
              * ∑ i, W.cfg.q i • (W.cfg.e i ^ (j + 2) * (starRingEnd ℂ) (W.cfg.e i ^ (k + 2)))).re := by
        rw [mul_sum, mul_sum, Complex.re_sum, Complex.re_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have c1 : (starRingEnd ℂ) (A j) * (starRingEnd ℂ) (A k) * (W.cfg.q i • W.cfg.e i ^ (j + k + 4))
            = W.cfg.q i • (p j i * p k i) := by
          simp only [hp, Complex.real_smul]; rw [show j + k + 4 = (j + 2) + (k + 2) by ring, pow_add]; ring
        have c2 : (starRingEnd ℂ) (A j) * A k
              * (W.cfg.q i • (W.cfg.e i ^ (j + 2) * (starRingEnd ℂ) (W.cfg.e i ^ (k + 2))))
            = W.cfg.q i • (p j i * (starRingEnd ℂ) (p k i)) := by
          simp only [hp, Complex.real_smul, map_mul, Complex.conj_conj]; ring
        rw [c1, c2, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, re_mul_re]; ring
      have re_le : ∀ w : ℂ, w.re ≤ ‖w‖ := fun w => by
        rw [Complex.norm_eq_abs]; exact Complex.re_le_abs w
      have b2 := (re_le ((starRingEnd ℂ) (A j) * (starRingEnd ℂ) (A k)
              * ∑ i, W.cfg.q i • W.cfg.e i ^ (j + k + 4)))
      have b3 := (re_le ((starRingEnd ℂ) (A j) * A k
              * ∑ i, W.cfg.q i • (W.cfg.e i ^ (j + 2) * (starRingEnd ℂ) (W.cfg.e i ^ (k + 2)))))
      rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at b2
      rw [norm_mul, norm_mul, RCLike.norm_conj] at b3
      have hAA : 0 ≤ ‖A j‖ * ‖A k‖ := by positivity
      have b4 := mul_le_mul_of_nonneg_left (W.qk_qb hT (j + k + 4)) hAA
      have b5 := mul_le_mul_of_nonneg_left (W.qk_diff hT (j + 2) (k + 2)) hAA
      rw [show j + 2 - (k + 2) + (k + 2 - (j + 2)) = (j - k) + (k - j) by omega] at b5
      rw [b1]; linarith
    have a3 := schur (a := fun k => √(dk (k + 2)) * ‖A k‖) hz hzL
    have a4 : ∑ j ∈ range 23, (√(dk (j + 2)) * ‖A j‖) ^ 2 = S := by
      rw [hS]; refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hd j).le]
    rw [a4] at a3
    refine le_trans ?_ a3
    rw [a1]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_left (a2 j k) (mul_pos (hd j) (hd k)).le).trans (le_of_eq ?_)
    have s1 := Real.mul_self_sqrt (hd j).le
    have s2 := Real.mul_self_sqrt (hd k).le
    unfold Qb
    conv_lhs => rw [← s1, ← s2]
    ring
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hL0 hV0
  · refine le_of_mul_le_mul_right ?_ h0
    calc S * S = S ^ 2 := by ring
      _ ≤ V * ∑ i, W.cfg.q i * F i ^ 2 := h2
      _ ≤ V * (L * S) := mul_le_mul_of_nonneg_left h3 hV0
      _ = _ := by ring

/-- `Λ = 0.1111` -/
theorem lam_le (hT : TkPos) (hL : NumLam) (v : W.Si → ℝ) :
    W.cfg.EE (fun i j => v i * v j * W.cfg.H i j) ≤ 0.1111 * ∑ i, W.cfg.q i * v i ^ 2 := by
  have e : W.cfg.EE (fun i j => v i * v j * W.cfg.H i j)
      = Qf W.cfg.H (fun i => W.cfg.q i * v i) (fun i => W.cfg.q i * v i) := by
    unfold Qf Cfg.EE; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hs := W.cfg.Qf_H_hasSum eqN fun i => W.cfg.q i * v i
  set V := ∑ i, W.cfg.q i * v i ^ 2 with hV
  have h1 := (hasSum_nat_add_iff' 23).2 hs
  have h2 : ∀ k : ℕ, ‖∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ k‖ ^ 2 ≤ V := fun k => by
    have a1 : ‖∑ i, (W.cfg.q i * v i) • W.cfg.e i ^ k‖ ≤ ∑ i, W.cfg.q i * (|v i| * 1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_smul, norm_pow, W.cfg.he, one_pow, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (W.cfg.hq i), mul_one]
    have a2 := W.cfg.E_cs (fun i => |v i|) (fun _ => 1)
    simp only [sq_abs, one_pow, mul_one] at a2 a1
    rw [W.cfg.hq1, mul_one] at a2
    exact (pow_le_pow_left₀ (norm_nonneg _) a1 2).trans a2
  have h3 := hasSum_le (fun k => mul_le_mul_of_nonneg_left (h2 (k + 23 + 2))
    (dk_pos (by omega : 1 ≤ k + 23 + 2)).le) h1 (dk_tail.mul_right V)
  have h4 := W.lam_fin hT hL v
  rw [e]; linarith

end Raw
end Hub

#print axioms Hub.Raw.lam_le
#print axioms Hub.Raw.qk_le
