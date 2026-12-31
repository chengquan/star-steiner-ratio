/-
GamTrans.lean: `T_k` is the transform of `B_k(t) cosh(pt)`, minus the constant or the cosh of Lemma
lem:gamma when `p ≥ k - 1/2` (second part of the lemma), by termwise integration.
-/
import GamPSD
import GamLower
import Mathlib.Data.Real.Sign

open Finset MeasureTheory Filter
open scoped Real Topology

namespace Hub

lemma HasTr.congr {K K' T T' : ℝ → ℝ} (h : HasTr K T) (hK : ∀ t, K' t = K t) (hT : ∀ w, T' w = T w) :
    HasTr K' T' := by
  rw [show K' = K from funext hK, show T' = T from funext hT]; exact h

theorem HasTr.tsum {K T : ℕ → ℝ → ℝ} (h : ∀ n, HasTr (K n) (T n)) (hs : Summable fun n => ∫ w, ‖T n w‖)
    (hp : ∀ w, Summable fun n => ‖T n w‖) : HasTr (fun t => ∑' n, K n t) (fun w => ∑' n, T n w) := by
  constructor
  · refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun N w => ∑ n ∈ range N, T n w) (fun N => ?_)
        (Eventually.of_forall fun w => (hp w).of_norm.hasSum.tendsto_sum_nat)
      have := Finset.aestronglyMeasurable_sum (range N) fun n _ => (h n).int.1
      refine this.congr (Eventually.of_forall fun w => ?_); simp
    · rw [hasFiniteIntegral_iff_norm]
      calc ∫⁻ w, ENNReal.ofReal ‖∑' n, T n w‖ ≤ ∫⁻ w, ∑' n, ENNReal.ofReal ‖T n w‖ := by
            refine lintegral_mono fun w => ?_
            simp only
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) (hp w)]
            exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hp w))
        _ = ∑' n, ∫⁻ w, ENNReal.ofReal ‖T n w‖ :=
            lintegral_tsum fun n => (h n).int.norm.aemeasurable.ennreal_ofReal
        _ = ∑' n, ENNReal.ofReal (∫ w, ‖T n w‖) := tsum_congr fun n =>
            (ofReal_integral_eq_lintegral_ofReal (h n).int.norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
        _ = ENNReal.ofReal (∑' n, ∫ w, ‖T n w‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hs).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  · intro t
    simp_rw [← tsum_mul_right]
    rw [← integral_tsum_of_summable_integral_norm (fun n => cos_int (h n).int t), ← tsum_mul_left]
    · exact tsum_congr fun n => (h n).eq t
    · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hs
      refine integral_mono (cos_int (h n).int t).norm (h n).int.norm fun w => ?_
      simp only [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- `sgn(L) e^{-|L||t|}`, the function with transform `2L/(L²+w²)` -/
noncomputable def Ex (L t : ℝ) : ℝ := Real.sign L * Real.exp (-(|L| * |t|))

lemma exp_tr' (L : ℝ) : HasTr (Ex L) (fun w => 2 * (L / (L ^ 2 + w ^ 2))) := by
  rcases lt_trichotomy L 0 with h | h | h
  · refine ((exp_tr (neg_pos.2 h)).smul (-1)).congr (fun t => ?_) (fun w => ?_)
    · unfold Ex; rw [Real.sign_of_neg h, abs_of_neg h]
    · rw [neg_sq, neg_div]; ring
  · subst h
    refine ((exp_tr one_pos).smul 0).congr (fun t => ?_) (fun w => ?_)
    · unfold Ex; rw [Real.sign_zero]; ring
    · simp
  · refine (exp_tr h).congr (fun t => ?_) (fun w => rfl)
    unfold Ex; rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma Ex_pos {L : ℝ} (hL : 0 < L) (t : ℝ) : Ex L t = Real.exp (-(L * |t|)) := by
  unfold Ex; rw [Real.sign_of_pos hL, abs_of_pos hL, one_mul]

lemma Ex_neg {L : ℝ} (hL : L < 0) (t : ℝ) : Ex L t = -Real.exp (-(-L * |t|)) := by
  unfold Ex; rw [Real.sign_of_neg hL, abs_of_neg hL, neg_one_mul]

lemma Ex_abs (L t : ℝ) : |Ex L t| ≤ 1 := by
  unfold Ex
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(|L| * |t|)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ |L| * |t| := by positivity
    linarith)
  have h2 : |Real.sign L| ≤ 1 := by
    rcases Real.sign_apply_eq L with h | h | h <;> rw [h] <;> norm_num
  calc _ ≤ 1 * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

lemma exp_norm (L : ℝ) : ∫ w : ℝ, ‖2 * (L / (L ^ 2 + w ^ 2))‖ ≤ 2 * π := by
  have hpi := Real.pi_pos
  rcases eq_or_ne L 0 with h | h
  · subst h; simp; linarith
  · have h0 := (exp_tr (abs_pos.2 h)).eq 0
    have e : ∀ w : ℝ, ‖2 * (L / (L ^ 2 + w ^ 2))‖ = 2 * (|L| / (|L| ^ 2 + w ^ 2)) * Real.cos (w * 0) := fun w => by
      rw [mul_zero, Real.cos_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_div, sq_abs, abs_two,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2 + w ^ 2)]
    simp_rw [e]
    simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero] at h0
    simp only [mul_zero]
    have : ∫ w : ℝ, 2 * (|L| / (|L| ^ 2 + w ^ 2)) * Real.cos 0 = 2 * π := by
      field_simp at h0 ⊢; linarith
    exact this.le

lemma lor_abs {L : ℝ} (hL : 1 ≤ L) (w : ℝ) : |L / (L ^ 2 + w ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg w]

/-- `c_{k,n}` -/
noncomputable def ck (k n : ℕ) : ℝ := -2 * an n * an (n + k)

lemma ck_summable (k : ℕ) : Summable fun n => |ck k n| := by
  have h := (b_summable (s := 1) zero_le_one le_rfl k)
  refine (h.abs).congr fun n => ?_
  unfold ck; simp

/-- the function whose transform is `T_k` -/
noncomputable def KK (k : ℕ) (p t : ℝ) : ℝ :=
  ∑' n : ℕ, ck k n * (1 / 2 * (Ex ((k : ℝ) - 1 / 2 + 2 * n - p) t + Ex ((k : ℝ) - 1 / 2 + 2 * n + p) t))

theorem TT_tr (k : ℕ) (p : ℝ) : HasTr (KK k p) (TT k p) := by
  have h := HasTr.tsum (K := fun n t => ck k n * (1 / 2 * (Ex ((k : ℝ) - 1 / 2 + 2 * n - p) t
      + Ex ((k : ℝ) - 1 / 2 + 2 * n + p) t)))
    (T := fun n w => ck k n * (1 / 2 * (2 * (((k : ℝ) - 1 / 2 + 2 * n - p) / (((k : ℝ) - 1 / 2 + 2 * n - p) ^ 2 + w ^ 2))
      + 2 * (((k : ℝ) - 1 / 2 + 2 * n + p) / (((k : ℝ) - 1 / 2 + 2 * n + p) ^ 2 + w ^ 2)))))
    (fun n => (((exp_tr' _).add (exp_tr' _)).smul (1 / 2)).smul (ck k n)) ?_ ?_
  · refine h.congr (fun t => rfl) (fun w => ?_)
    unfold TT ck; exact tsum_congr fun n => by ring
  · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((ck_summable k).mul_right (2 * π))
    set A := (k : ℝ) - 1 / 2 + 2 * n - p
    set B := (k : ℝ) - 1 / 2 + 2 * n + p
    have i1 := (exp_tr' A).int.norm
    have i2 := (exp_tr' B).int.norm
    calc ∫ w, ‖ck k n * (1 / 2 * (2 * (A / (A ^ 2 + w ^ 2)) + 2 * (B / (B ^ 2 + w ^ 2))))‖
        ≤ ∫ w, |ck k n| * (1 / 2) * (‖2 * (A / (A ^ 2 + w ^ 2))‖ + ‖2 * (B / (B ^ 2 + w ^ 2))‖) := by
          refine integral_mono (((((exp_tr' A).int.add (exp_tr' B).int).const_mul (1 / 2)).const_mul (ck k n)).norm)
            ((i1.add i2).const_mul _) fun w => ?_
          simp only
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (1 / 2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            mul_assoc]
          gcongr; exact norm_add_le _ _
      _ = |ck k n| * (1 / 2) * ((∫ w, ‖2 * (A / (A ^ 2 + w ^ 2))‖) + ∫ w, ‖2 * (B / (B ^ 2 + w ^ 2))‖) := by
          rw [integral_mul_left, integral_add i1 i2]
      _ ≤ |ck k n| * (1 / 2) * (2 * π + 2 * π) := by gcongr <;> exact exp_norm _
      _ = _ := by ring
  · intro w
    simp only
    refine Summable.of_norm_bounded_eventually_nat _ ((ck_summable k).mul_right 2) ?_
    filter_upwards [eventually_ge_atTop (⌈|p|⌉₊ + 1)] with n hn
    have h1 : |p| + 1 ≤ n := by
      have := Nat.le_ceil |p|
      have h2 : ((⌈|p|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2; linarith
    have hk : (0 : ℝ) ≤ k := by positivity
    have a1 := lor_abs (by linarith [le_abs_self p, abs_nonneg p] : 1 ≤ (k : ℝ) - 1 / 2 + 2 * n - p) w
    have a2 := lor_abs (by linarith [neg_abs_le p, abs_nonneg p] : 1 ≤ (k : ℝ) - 1 / 2 + 2 * n + p) w
    rw [norm_norm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ### Identification of `KK` -/

/-- `B_k(t)` -/
noncomputable def Bk (k : ℕ) (t : ℝ) : ℝ := bk k (Real.exp (-|t|)) * Real.exp (|t| / 2)

lemma Bk_term (k n : ℕ) (p t : ℝ) :
    -2 * an n * an (n + k) * Real.exp (-|t|) ^ (k + 2 * n) * (Real.exp (|t| / 2) * Real.cosh (p * t))
      = ck k n * (1 / 2 * (Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n - p) * |t|))
        + Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n + p) * |t|)))) := by
  have h : Real.cosh (p * t) = Real.cosh (p * |t|) := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [mul_neg, Real.cosh_neg]
  have e1 : Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n - p) * |t|))
      = Real.exp (-|t|) ^ (k + 2 * n) * Real.exp (|t| / 2) * Real.exp (p * |t|) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n + p) * |t|))
      = Real.exp (-|t|) ^ (k + 2 * n) * Real.exp (|t| / 2) * Real.exp (-(p * |t|)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [h, e1, e2, Real.cosh_eq]; unfold ck; ring

/-- `B_k(t) cosh(pt) = K(t) + c_{k,0}/2 (e^{-L|t|} - sgn(L) e^{-|L||t|})`, `L = k - 1/2 - p`. -/
theorem KK_eq (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < k + 3 / 2) (t : ℝ) :
    KK k p t = Bk k t * Real.cosh (p * t)
      - ck k 0 * (1 / 2 * (Real.exp (-(((k : ℝ) - 1 / 2 - p) * |t|)) - Ex ((k : ℝ) - 1 / 2 - p) t)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg t])
  have sB : Summable fun n : ℕ => ck k n * (1 / 2 * (Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n - p) * |t|))
        + Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n + p) * |t|)))) :=
    ((b_summable (Real.exp_pos _).le hs1 k).mul_right (Real.exp (|t| / 2) * Real.cosh (p * t))).congr
      fun n => Bk_term k n p t
  have eB : Bk k t * Real.cosh (p * t) = ∑' n : ℕ, ck k n * (1 / 2 *
      (Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n - p) * |t|)) + Real.exp (-(((k : ℝ) - 1 / 2 + 2 * n + p) * |t|)))) := by
    unfold Bk bk
    rw [mul_assoc, ← tsum_mul_right]; exact tsum_congr fun n => Bk_term k n p t
  have sK : Summable fun n : ℕ => ck k n * (1 / 2 * (Ex ((k : ℝ) - 1 / 2 + 2 * n - p) t
      + Ex ((k : ℝ) - 1 / 2 + 2 * n + p) t)) := by
    refine Summable.of_norm_bounded _ (ck_summable k) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have a1 := Ex_abs ((k : ℝ) - 1 / 2 + 2 * n - p) t
    have a2 := Ex_abs ((k : ℝ) - 1 / 2 + 2 * n + p) t
    rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have pos : ∀ L : ℝ, 0 < L → Ex L t = Real.exp (-(L * |t|)) := fun L hL => by
    unfold Ex; rw [Real.sign_of_pos hL, abs_of_pos hL, one_mul]
  rw [eB, KK, tsum_eq_zero_add sB, tsum_eq_zero_add sK]
  have tail : ∀ n : ℕ, ck k (n + 1) * (1 / 2 * (Ex ((k : ℝ) - 1 / 2 + 2 * ((n + 1 : ℕ) : ℝ) - p) t
      + Ex ((k : ℝ) - 1 / 2 + 2 * ((n + 1 : ℕ) : ℝ) + p) t)) = ck k (n + 1) * (1 / 2 *
      (Real.exp (-(((k : ℝ) - 1 / 2 + 2 * ((n + 1 : ℕ) : ℝ) - p) * |t|))
        + Real.exp (-(((k : ℝ) - 1 / 2 + 2 * ((n + 1 : ℕ) : ℝ) + p) * |t|)))) := fun n => by
    have hn : (0 : ℝ) ≤ n := by positivity
    rw [pos _ (by push_cast; linarith), pos _ (by push_cast; linarith)]
  rw [tsum_congr tail, pos ((k : ℝ) - 1 / 2 + 2 * ((0 : ℕ) : ℝ) + p) (by push_cast; linarith)]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  ring

/-- Lemma lem:gamma, case `p < k - 1/2` -/
theorem gamma_lt (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < k - 1 / 2) :
    HasTr (fun t => Bk k t * Real.cosh (p * t)) (TT k p) := by
  refine (TT_tr k p).congr (fun t => ?_) (fun _ => rfl)
  rw [KK_eq k hk hp0 (by linarith)]
  rw [Ex_pos (by linarith)]; ring

/-- Lemma lem:gamma, case `p = k - 1/2` -/
theorem gamma_eq (k : ℕ) (hk : 1 ≤ k) :
    HasTr (fun t => Bk k t * Real.cosh (((k : ℝ) - 1 / 2) * t) - 1 / 2 * ck k 0) (TT k ((k : ℝ) - 1 / 2)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (TT_tr k _).congr (fun t => ?_) (fun _ => rfl)
  rw [KK_eq k hk (by linarith) (by linarith)]
  unfold Ex; rw [sub_self, Real.sign_zero, zero_mul, neg_zero, Real.exp_zero]; ring

/-- Lemma lem:gamma, case `k - 1/2 < p < k + 3/2` -/
theorem gamma_gt (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp1 : (k : ℝ) - 1 / 2 < p) (hp : p < k + 3 / 2) :
    HasTr (fun t => Bk k t * Real.cosh (p * t) - ck k 0 * Real.cosh ((p - k + 1 / 2) * t)) (TT k p) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (TT_tr k p).congr (fun t => ?_) (fun _ => rfl)
  rw [KK_eq k hk (by linarith) hp]
  have h : Real.cosh ((p - k + 1 / 2) * t) = Real.cosh ((p - k + 1 / 2) * |t|) := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [mul_neg, Real.cosh_neg]
  rw [Ex_neg (by linarith), h, Real.cosh_eq ((p - k + 1 / 2) * |t|),
    show -(((k : ℝ) - 1 / 2 - p) * |t|) = (p - k + 1 / 2) * |t| by ring,
    show -(-((k : ℝ) - 1 / 2 - p) * |t|) = -((p - k + 1 / 2) * |t|) by ring]
  ring

lemma TT_even (k : ℕ) (p w : ℝ) : TT k p (-w) = TT k p w := by unfold TT; simp only [neg_sq]

lemma TT_pos' {k : ℕ} (hk : 3 ≤ k) : ∀ᵐ w : ℝ, 0 < TT k 2.4 w := by
  have h : ∀ᵐ w : ℝ, w ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h] with w hw
  rcases lt_or_gt_of_ne hw with h | h
  · rw [← TT_even]; exact TT_pos hk (by linarith)
  · exact TT_pos hk h

/-- `K_k(t) = B_k(t) cosh(2.4 t)` is positive definite for `k ≥ 3`, with no computation. -/
theorem K_psd {k : ℕ} (hk : 3 ≤ k) {ι : Type} [Fintype ι] (v t : ι → ℝ) (u : ι → ℂ) :
    0 ≤ QF (fun t => Bk k t * Real.cosh (2.4 * t)) v t u := by
  have hk1 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact QF_nonneg (gamma_lt k (by omega) (by norm_num) (by linarith))
    ((TT_pos' hk).mono fun w hw => hw.le) v t u

/-! ### `p = 0`: eq:bk -/

lemma Sz_conj (z : ℂ) : Sz ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Sz z) := by
  unfold Sz; rw [Complex.conj_tsum]
  exact tsum_congr fun n => by rw [map_div₀, map_add, Complex.conj_ofReal, Complex.conj_natCast]

lemma TT_zero_nonneg {k : ℕ} (hk : 1 ≤ k) (w : ℝ) : 0 ≤ TT k 0 w := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (z1 k 0 w).re := by show 0 < ((k : ℝ) - 1 / 2 - 0) / 2; linarith
  have h2 : 0 < (z2 k 0 w).re := by show 0 < ((k : ℝ) - 1 / 2 + 0) / 2; linarith
  have h3 : z2 k 0 w = (starRingEnd ℂ) (z1 k 0 w) := by
    apply Complex.ext
    · show ((k : ℝ) - 1 / 2 + 0) / 2 = ((k : ℝ) - 1 / 2 - 0) / 2; ring
    · rfl
  rw [TT_eq hk (NP_of_re h1) (NP_of_re h2), h3, Sz_conj, Complex.mul_conj, Complex.ofReal_re]
  exact mul_nonneg (by have := Real.pi_pos; positivity) (Complex.normSq_nonneg _)

/-- eq:bk with the factor: `b_k(s) ≤ √s d_k` -/
theorem bk_le_sqrt {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : bk k s ≤ √s * dk k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := gamma_lt k hk le_rfl (by linarith : (0 : ℝ) < k - 1 / 2)
  have hl : Real.log s ≤ 0 := Real.log_nonpos h0.le h1
  have e1 := h.eq (Real.log s)
  have e2 := h.eq 0
  have hle : ∫ w, TT k 0 w * Real.cos (w * Real.log s) ≤ ∫ w, TT k 0 w * Real.cos (w * 0) := by
    refine integral_mono (cos_int h.int _) (cos_int h.int _) fun w => ?_
    simp only [mul_zero, Real.cos_zero]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (TT_zero_nonneg hk w)
  have hB : Bk k (Real.log s) ≤ Bk k 0 := by
    simp only [zero_mul, Real.cosh_zero, mul_one] at e1 e2
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  unfold Bk at hB
  rw [abs_of_nonpos hl, neg_neg, Real.exp_log h0, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    bk_one hk] at hB
  have e3 : Real.exp (-Real.log s / 2) * √s = 1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0, ← Real.exp_add,
      show -Real.log s / 2 + Real.log s * (1 / 2) = 0 by ring, Real.exp_zero]
  calc bk k s = bk k s * Real.exp (-Real.log s / 2) * √s := by rw [mul_assoc, e3, mul_one]
    _ ≤ dk k * √s := by gcongr
    _ = _ := mul_comm _ _

end Hub

#print axioms Hub.bk_le_sqrt
#print axioms Hub.gamma_lt
#print axioms Hub.gamma_eq
#print axioms Hub.gamma_gt
#print axioms Hub.K_psd
