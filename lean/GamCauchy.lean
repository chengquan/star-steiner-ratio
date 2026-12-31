/-
GamCauchy.lean: Section 3, closed form of T_k (first part of Lemma lem:gamma) without contour integrals.
S(z) = ∑ a_n/(z+n) = B(z,3/2) = (√π/2) Γ(z)/Γ(z+3/2).
-/
import Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Finset MeasureTheory
open scoped Real Topology

namespace Hub

noncomputable def Sz (z : ℂ) : ℂ := ∑' n : ℕ, (an n : ℂ) / (z + n)

/-- `z` is no pole -/
def NP (z : ℂ) : Prop := ∀ n : ℕ, z + n ≠ 0

lemma NP.succ {z : ℂ} (h : NP z) : NP (z + 1) := fun n => by
  have := h (n + 1); push_cast at this; rwa [add_assoc, add_comm (1 : ℂ)]

lemma NP_of_re {z : ℂ} (h : 0 < z.re) : NP z := fun n hn => by
  have := congrArg Complex.re hn; simp at this
  have h2 : (0 : ℝ) ≤ n := by positivity
  linarith

lemma NP_of_im {z : ℂ} (h : z.im ≠ 0) : NP z := fun n hn => by
  have := congrArg Complex.im hn; simp at this; exact h this

lemma NP_of_re' {z : ℂ} (h : -1 < z.re) (h0 : z ≠ 0) : NP z := fun n hn => by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp at hn; exact h0 hn
  · have := congrArg Complex.re hn; simp at this
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hp
    linarith

lemma Sz_summable (z : ℂ) : Summable fun n : ℕ => ‖(an n : ℂ) / (z + n)‖ := by
  refine Summable.of_norm_bounded_eventually_nat _ an_summable ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈‖z‖⌉₊ + 1)] with n hn
  have h1 : ‖z‖ + 1 ≤ n := by
    have := Nat.le_ceil ‖z‖
    have h2 : ((⌈‖z‖⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have h2 : 1 ≤ ‖z + n‖ := by
    have h3 := norm_sub_norm_le (n : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast, add_comm] at h3; linarith
  rw [norm_norm, norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (abs_nonneg _) h2

lemma an_summable_c : Summable fun n => (an n : ℂ) := by
  have : Summable fun n => ‖(an n : ℂ)‖ := by simpa using an_summable
  exact this.of_norm

theorem Sz_rec {z : ℂ} (h : NP z) : z * Sz z = (z + 3 / 2) * Sz (z + 1) := by
  have s1 := (Sz_summable z).of_norm
  have s2 := (Sz_summable (z + 1)).of_norm
  have e1 : z * Sz z = (∑' n, (an n : ℂ)) - ∑' n : ℕ, (n : ℂ) * ((an n : ℂ) / (z + n)) := by
    have hf : ∀ n : ℕ, (n : ℂ) * ((an n : ℂ) / (z + n)) = an n - z * ((an n : ℂ) / (z + n)) := by
      intro n; have := h n; field_simp; ring
    simp_rw [hf]
    rw [tsum_sub an_summable_c (s1.mul_left z), tsum_mul_left]; unfold Sz; ring
  have s3 : Summable fun n : ℕ => (n : ℂ) * ((an n : ℂ) / (z + n)) := by
    refine (an_summable_c.sub (s1.mul_left z)).congr fun n => ?_
    have := h n; field_simp; ring
  have e2 : (z + 3 / 2) * Sz (z + 1) = (∑' n, (an n : ℂ))
      - ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * ((an (n + 1) : ℂ) / (z + (n + 1 : ℕ))) := by
    have hf : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * ((an (n + 1) : ℂ) / (z + (n + 1 : ℕ)))
        = an n - (z + 3 / 2) * ((an n : ℂ) / (z + 1 + n)) := by
      intro n
      have h1 := h.succ n
      have h2 : z + ((n + 1 : ℕ) : ℂ) = z + 1 + n := by push_cast; ring
      have h3 : ((n : ℂ) + 1) * an (n + 1) = ((n : ℂ) - 1 / 2) * an n := by
        have := congrArg (fun x : ℝ => (x : ℂ)) (an_rec n)
        push_cast at this ⊢; exact this
      rw [h2, ← mul_div_assoc]; push_cast; rw [h3]; field_simp; ring
    simp_rw [hf]
    rw [tsum_sub an_summable_c (s2.mul_left _), tsum_mul_left]; unfold Sz; ring
  rw [e1, e2, tsum_eq_zero_add s3]; simp

/-! ### Beta integral -/

lemma wz_ofReal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : wz x = (1 - (x : ℂ)) ^ (1 / 2 : ℂ) := by
  have hs : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Summable fun n => an n * y ^ n := fun y hy0 hy1 => by
    refine Summable.of_norm_bounded _ an_summable fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (pw_le hy0 hy1 n)
  have hr : ∀ y : ℝ, wz y = ((∑' n, an n * y ^ n : ℝ) : ℂ) := fun y => by
    unfold wz; push_cast; rfl
  have h2 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (∑' n, an n * y ^ n) ^ 2 = 1 - y := fun y hy0 hy1 => by
    have := wz_sq (z := (y : ℂ)) (by simpa [abs_of_nonneg hy0] using hy1)
    rw [hr y] at this; rw [sq]; exact_mod_cast this
  have h3 : ∑' n, an n * (1 : ℝ) ^ n = 0 := by simpa using h2 1 zero_le_one le_rfl
  have h4 : 0 ≤ ∑' n, an n * x ^ n := by
    have h6 := tsum_sub (hs x h0 h1) (hs 1 zero_le_one le_rfl)
    rw [h3, sub_zero] at h6
    rw [← h6]
    refine tsum_nonneg fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      have := an_neg n
      have h5 : x ^ (n + 1) ≤ 1 := pow_le_one₀ h0 h1
      rw [one_pow]; nlinarith
  have h5 : ∑' n, an n * x ^ n = (1 - x) ^ (1 / 2 : ℝ) := by
    rw [← h2 x h0 h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq h4]
  rw [hr, h5, Complex.ofReal_cpow (by linarith)]; push_cast; rfl

theorem beta_eq {z : ℂ} (hz : 0 < z.re) : Complex.betaIntegral z (3 / 2) = Sz z := by
  unfold Complex.betaIntegral Sz
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hre : ∀ n : ℕ, -1 < (z - 1 + n).re := fun n => by
    simp; have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hI : ∀ n : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, (an n : ℂ) * (x : ℂ) ^ (z - 1 + n)
      = (an n : ℂ) / (z + n) := fun n => by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_cpow (Or.inl (hre n))]
    have h1 : z - 1 + n + 1 = z + n := by ring
    have h2 := NP_of_re hz n
    rw [h1, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow h2]; ring
  have hint : ∀ n : ℕ, Integrable (fun x : ℝ => (an n : ℂ) * (x : ℂ) ^ (z - 1 + n))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n => by
    refine Integrable.const_mul ?_ _
    have := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) (hre n)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, ‖(an n : ℂ) * (x : ℂ) ^ (z - 1 + n)‖
      = |an n| / (z.re + n) := fun n => by
    have h1 : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖(an n : ℂ) * (x : ℂ) ^ (z - 1 + n)‖
        = |an n| * x ^ (z.re - 1 + n) := fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_eq_abs,
        Complex.abs_cpow_eq_rpow_re_of_pos hx.1]; simp
    rw [setIntegral_congr_fun measurableSet_Ioc h1, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by simpa using hre n))]
    have h3 : (0 : ℝ) < z.re + n := by positivity
    have h2 : z.re - 1 + n + 1 = z.re + n := by ring
    rw [h2, Real.one_rpow, Real.zero_rpow h3.ne']; ring
  have hsum : Summable fun n : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖(an n : ℂ) * (x : ℂ) ^ (z - 1 + n)‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (an_summable.mul_right (1 / z.re))
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hz (by simp)) (abs_nonneg _)
  rw [tsum_congr fun n => (hI n).symm, integral_tsum_of_summable_integral_norm hint hsum]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have h1 : (3 / 2 - 1 : ℂ) = 1 / 2 := by norm_num
  show (x : ℂ) ^ (z - 1) * (1 - (x : ℂ)) ^ (3 / 2 - 1 : ℂ) = _
  rw [h1, ← wz_ofReal hx.1.le hx.2, wz, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Complex.cpow_add _ _ hx0, Complex.cpow_natCast]; ring

lemma Gamma_three_half : Complex.Gamma (3 / 2) = (√π / 2 : ℝ) := by
  have h : (3 / 2 : ℂ) = ((1 / 2 + 1 : ℝ) : ℂ) := by push_cast; norm_num
  rw [h, Complex.Gamma_ofReal, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  congr 1; ring

/-- `S(z) = (√π/2) Γ(z)/Γ(z+3/2)` for `Re z > -1`. -/
theorem Sz_Gamma {z : ℂ} (hz : -1 < z.re) (h0 : z ≠ 0) :
    Sz z * Complex.Gamma (z + 3 / 2) = (√π / 2 : ℝ) * Complex.Gamma z := by
  have pos : ∀ v : ℂ, 0 < v.re → Sz v * Complex.Gamma (v + 3 / 2) = (√π / 2 : ℝ) * Complex.Gamma v := by
    intro v hv
    have := Complex.Gamma_mul_Gamma_eq_betaIntegral hv (t := 3 / 2) (by norm_num)
    rw [beta_eq hv, Gamma_three_half] at this
    linear_combination -this
  rcases lt_or_le 0 z.re with h | h
  · exact pos z h
  · have h1 := pos (z + 1) (by simp; linarith)
    have h2 := Sz_rec (NP_of_re' hz h0)
    have h3 : z + 3 / 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this; linarith
    rw [Complex.Gamma_add_one z h0, show z + 1 + 3 / 2 = z + 3 / 2 + 1 by ring,
      Complex.Gamma_add_one _ h3] at h1
    refine mul_left_cancel₀ h0 ?_
    linear_combination h1 + Complex.Gamma (z + 3 / 2) * h2

/-- `S(m - 1/2) = -π a_m`, `m ≥ 1`. -/
theorem Sz_half (m : ℕ) : Sz (((m + 1 : ℕ) : ℂ) - 1 / 2) = -π * an (m + 1) := by
  induction m with
  | zero =>
    have h := Sz_Gamma (z := 1 / 2) (by norm_num) (by norm_num)
    rw [show (1 / 2 + 3 / 2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, Complex.Gamma_one_half_eq] at h
    have h2 : an 1 = -1 / 2 := by rw [an_succ, an_zero]; norm_num
    have h3 : (π : ℂ) ^ (1 / 2 : ℂ) = (√π : ℝ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
    have h4 : ((√π : ℝ) : ℂ) * (√π : ℝ) = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
    rw [h3] at h
    rw [show (((0 + 1 : ℕ) : ℂ) - 1 / 2) = 1 / 2 by norm_num, zero_add, h2]
    push_cast at h ⊢; linear_combination h + h4 / 2
  | succ m ih =>
    have h1 : 0 < (((m + 1 : ℕ) : ℂ) - 1 / 2).re := by
      simp; have : (0 : ℝ) ≤ m := by positivity
      linarith
    have h2 := Sz_rec (NP_of_re h1)
    have h3 : (((m + 1 : ℕ) : ℂ) + 1) * an (m + 1 + 1) = (((m + 1 : ℕ) : ℂ) - 1 / 2) * an (m + 1) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (an_rec (m + 1))
      push_cast at this ⊢; exact this
    have h4 : (((m + 1 : ℕ) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (m + 1)
    rw [ih, show ((m + 1 : ℕ) : ℂ) - 1 / 2 + 3 / 2 = ((m + 1 : ℕ) : ℂ) + 1 by ring] at h2
    refine mul_left_cancel₀ h4 ?_
    rw [show (((m + 1 + 1 : ℕ) : ℂ) - 1 / 2) = ((m + 1 : ℕ) : ℂ) - 1 / 2 + 1 by push_cast; ring]
    linear_combination -h2 + (π : ℂ) * h3

lemma Sz_half' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Sz ((k : ℂ) - 1 / 2 + m) = -π * an (m + k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := Sz_half (m + j)
  rw [show m + (j + 1) = m + j + 1 by ring, ← this]; congr 1; push_cast; ring

/-! ### The product formula -/

/-- `S(u) S(v) = (π/2) ∑ c_{k,n} [1/(u+n) + 1/(v+n)]` for `u + v = k - 1/2`. -/
theorem Sz_mul {k : ℕ} (hk : 1 ≤ k) {u v : ℂ} (hu : NP u) (hv : NP v) (huv : u + v = k - 1 / 2) :
    Sz u * Sz v = π / 2 * ∑' n : ℕ, ((-2 * an n * an (n + k) : ℝ) : ℂ) * (1 / (u + n) + 1 / (v + n)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : ∀ m n : ℕ, (1 / 2 : ℝ) ≤ ‖(k : ℂ) - 1 / 2 + m + n‖ := fun m n => by
    have h := Complex.re_le_abs ((k : ℂ) - 1 / 2 + m + n)
    rw [← Complex.norm_eq_abs] at h; refine le_trans ?_ h
    simp; have : (0 : ℝ) ≤ m := by positivity
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have key : ∀ w : ℂ, Summable (fun q : ℕ × ℕ =>
      (an q.1 : ℂ) / (w + q.1) * ((an q.2 : ℂ) / ((k : ℂ) - 1 / 2 + q.1 + q.2))) := fun w => by
    refine Summable.of_norm_bounded _
      (((Sz_summable w).mul_of_nonneg an_summable (fun _ => norm_nonneg _) (fun _ => abs_nonneg _)).mul_left 2)
      fun q => ?_
    rw [norm_mul, norm_div (an q.2 : ℂ), Complex.norm_real, Real.norm_eq_abs]
    have h1 : |an q.2| / ‖(k : ℂ) - 1 / 2 + q.1 + q.2‖ ≤ 2 * |an q.2| := by
      have h2 := hd q.1 q.2
      rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (an q.2)]
    calc _ ≤ ‖(an q.1 : ℂ) / (w + q.1)‖ * (2 * |an q.2|) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  have val : ∀ w : ℂ, ∑' q : ℕ × ℕ, (an q.1 : ℂ) / (w + q.1) * ((an q.2 : ℂ) / ((k : ℂ) - 1 / 2 + q.1 + q.2))
      = π / 2 * ∑' n : ℕ, ((-2 * an n * an (n + k) : ℝ) : ℂ) * (1 / (w + n)) := fun w => by
    rw [tsum_prod (key w), ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only
    rw [tsum_mul_left]
    have := Sz_half' hk m
    unfold Sz at this
    rw [this]; push_cast; ring
  have sm : ∀ w : ℂ, Summable fun n : ℕ => ((-2 * an n * an (n + k) : ℝ) : ℂ) * (1 / (w + n)) := fun w => by
    have h1 := (key w).prod
    simp only at h1
    refine (h1.mul_left ((2 : ℂ) / π)).congr fun m => ?_
    rw [tsum_mul_left]
    have := Sz_half' hk m
    unfold Sz at this
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (2 : ℂ) / π * π = 2 := by field_simp
    rw [this]; push_cast
    linear_combination (-((an m : ℂ) / (w + m)) * an (m + k)) * h2
  have e1 : Sz u * Sz v = ∑' q : ℕ × ℕ, (an q.1 : ℂ) / (u + q.1) * ((an q.2 : ℂ) / (v + q.2)) :=
    tsum_mul_tsum_of_summable_norm (Sz_summable u) (Sz_summable v)
  have kv := (Equiv.prodComm ℕ ℕ).summable_iff.2 (key v)
  have e2 : ∀ q : ℕ × ℕ, (an q.1 : ℂ) / (u + q.1) * ((an q.2 : ℂ) / (v + q.2))
      = (an q.1 : ℂ) / (u + q.1) * ((an q.2 : ℂ) / ((k : ℂ) - 1 / 2 + q.1 + q.2))
        + ((fun q : ℕ × ℕ => (an q.1 : ℂ) / (v + q.1) * ((an q.2 : ℂ) / ((k : ℂ) - 1 / 2 + q.1 + q.2)))
            ∘ (Equiv.prodComm ℕ ℕ)) q := fun q => by
    have h1 := hu q.1; have h2 := hv q.2
    have h3 : (k : ℂ) - 1 / 2 + q.1 + q.2 ≠ 0 := fun h => by
      have := hd q.1 q.2; rw [h, norm_zero] at this; norm_num at this
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    have h4 : (k : ℂ) - 1 / 2 + q.1 + q.2 = (u + q.1) + (v + q.2) := by rw [← huv]; ring
    have h5 : (k : ℂ) - 1 / 2 + q.2 + q.1 = (u + q.1) + (v + q.2) := by rw [← huv]; ring
    rw [h4] at h3
    rw [h4, h5]; field_simp; ring
  have ks := (Equiv.prodComm ℕ ℕ).tsum_eq (fun q : ℕ × ℕ =>
    (an q.1 : ℂ) / (v + q.1) * ((an q.2 : ℂ) / ((k : ℂ) - 1 / 2 + q.1 + q.2)))
  have ks' := (tsum_add (key u) kv).trans (congrArg₂ (· + ·) (val u) (ks.trans (val v)))
  rw [e1, tsum_congr e2]
  refine ks'.trans ?_
  simp only
  rw [← mul_add, ← tsum_add (sm u) (sm v)]
  congr 1; exact tsum_congr fun n => by ring

/-- `T_k(w)` with a general `p` -/
noncomputable def TT (k : ℕ) (p w : ℝ) : ℝ :=
  ∑' n : ℕ, -2 * an n * an (n + k) *
    (((k : ℝ) - 1 / 2 + 2 * n - p) / (((k : ℝ) - 1 / 2 + 2 * n - p) ^ 2 + w ^ 2)
      + ((k : ℝ) - 1 / 2 + 2 * n + p) / (((k : ℝ) - 1 / 2 + 2 * n + p) ^ 2 + w ^ 2))

/-- `x₁ + iy`, `y = w/2` -/
noncomputable def z1 (k : ℕ) (p w : ℝ) : ℂ := ⟨((k : ℝ) - 1 / 2 - p) / 2, w / 2⟩
/-- `x₂ - iy` -/
noncomputable def z2 (k : ℕ) (p w : ℝ) : ℂ := ⟨((k : ℝ) - 1 / 2 + p) / 2, -(w / 2)⟩

lemma re_inv_aux (L w : ℝ) (n : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 / ((⟨L / 2, s * (w / 2)⟩ : ℂ) + n)).re = 2 * ((L + 2 * n) / ((L + 2 * n) ^ 2 + w ^ 2)) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  have h1 : (L / 2 + n) * (L / 2 + n) + s * (w / 2) * (s * (w / 2)) = ((L + 2 * n) ^ 2 + w ^ 2) / 4 := by
    linear_combination (w ^ 2 / 4) * hs2
  rw [h1, div_div_eq_mul_div]; ring

/-- Lemma lem:gamma, first part: the closed form of `T_k` (`Q = (2/√π) S`). -/
theorem TT_eq {k : ℕ} (hk : 1 ≤ k) {p w : ℝ} (h1 : NP (z1 k p w)) (h2 : NP (z2 k p w)) :
    TT k p w = 1 / π * (Sz (z1 k p w) * Sz (z2 k p w)).re := by
  have huv : z1 k p w + z2 k p w = (k : ℂ) - 1 / 2 := by
    apply Complex.ext <;> simp [z1, z2] <;> ring
  have h := Sz_mul hk h1 h2 huv
  have hs : Summable fun n : ℕ => ((-2 * an n * an (n + k) : ℝ) : ℂ)
      * (1 / (z1 k p w + n) + 1 / (z2 k p w + n)) := by
    have hb : ∀ n, |an n| ≤ 2 * 1 := fun n => by
      have := an_summable
      have h1 := le_tsum an_summable n (fun _ _ => abs_nonneg _)
      cases n with
      | zero => rw [an_zero]; norm_num
      | succ n =>
        have h3 := sum_an n
        have h4 := an_neg n
        have h5 := n_an_le (n + 1)
        rw [abs_mul, Nat.abs_cast] at h5
        have h6 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith [abs_nonneg (an (n + 1))]
    refine Summable.of_norm_bounded _
      (((Sz_summable (z1 k p w)).add (Sz_summable (z2 k p w))).mul_left 4) fun n => ?_
    have e : ((-2 * an n * an (n + k) : ℝ) : ℂ) * (1 / (z1 k p w + n) + 1 / (z2 k p w + n))
        = ((-2 * an (n + k) : ℝ) : ℂ) * ((an n : ℂ) / (z1 k p w + n) + (an n : ℂ) / (z2 k p w + n)) := by
      push_cast; ring
    rw [e, norm_mul]
    refine mul_le_mul ?_ (norm_add_le _ _) (norm_nonneg _) (by norm_num)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := hb (n + k); norm_num; linarith
  have hpi := Real.pi_pos
  have hre : (Sz (z1 k p w) * Sz (z2 k p w)).re = π / 2 * ∑' n : ℕ, (((-2 * an n * an (n + k) : ℝ) : ℂ)
      * (1 / (z1 k p w + n) + 1 / (z2 k p w + n))).re := by
    rw [h, ← Complex.re_tsum hs, show ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hre, ← mul_assoc, show 1 / π * (π / 2) = 1 / 2 by field_simp, ← tsum_mul_left]
  unfold TT
  refine tsum_congr fun n => ?_
  have a1 := re_inv_aux ((k : ℝ) - 1 / 2 - p) w n 1 (Or.inl rfl)
  have a2 := re_inv_aux ((k : ℝ) - 1 / 2 + p) w n (-1) (Or.inr rfl)
  rw [one_mul] at a1; rw [neg_one_mul] at a2
  rw [Complex.re_ofReal_mul, Complex.add_re, z1, z2, a1, a2,
    show (k : ℝ) - 1 / 2 - p + 2 * n = (k : ℝ) - 1 / 2 + 2 * n - p by ring,
    show (k : ℝ) - 1 / 2 + p + 2 * n = (k : ℝ) - 1 / 2 + 2 * n + p by ring]
  ring

end Hub

#print axioms Hub.Sz_Gamma
#print axioms Hub.TT_eq
