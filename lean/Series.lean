/-
Series.lean: Section 2, "Angular series".  eq:series for |1 - s u|, |u| = 1, 0 ≤ s ≤ 1, proved from
the square of the binomial series (Catalan recursion), b_k(1) = d_k, E(1) = c, and an elementary
proof of  0 ≤ b_k(s) ≤ d_k  (eq:bk without the factor √s, which is not used later).
-/
import Fourier
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Analysis.Normed.Field.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

open Finset
open scoped Topology
set_option linter.unusedVariables false

namespace Hub

/-- `a_n = (-1/2)_n / n!`, the coefficients of `(1-z)^{1/2}` -/
noncomputable def an : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) - 1 / 2) / (n + 1) * an n

lemma an_zero : an 0 = 1 := rfl
lemma an_succ (n : ℕ) : an (n + 1) = ((n : ℝ) - 1 / 2) / (n + 1) * an n := rfl
lemma an_rec (n : ℕ) : ((n : ℝ) + 1) * an (n + 1) = ((n : ℝ) - 1 / 2) * an n := by
  rw [an_succ]; have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

attribute [irreducible] an

lemma an_eq (n : ℕ) : an (n + 1) = -2 * catalan n / 4 ^ (n + 1) := by
  induction n with
  | zero => rw [an_succ, an_zero, catalan_zero]; norm_num
  | succ n ih =>
    have h1 : ((n : ℝ) + 1) * catalan n = n.centralBinom := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    have h2 : ((n : ℝ) + 1 + 1) * catalan (n + 1) = (n + 1).centralBinom := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
    have h3 : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 1 + 1) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
      apply mul_left_cancel₀ h0
      rw [h2, h3, ← h1]; ring
    have h5 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [an_succ, ih, pow_succ (4 : ℝ) (n + 1)]
    push_cast
    apply mul_left_cancel₀ h5
    have h6 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [show ((n : ℝ) + 1 + 1) * (-2 * (catalan (n + 1) : ℝ) / (4 ^ (n + 1) * 4))
      = -2 * (((n : ℝ) + 1 + 1) * catalan (n + 1)) / (4 ^ (n + 1) * 4) by ring, h4]
    generalize (4 : ℝ) ^ (n + 1) = K at h6
    field_simp; ring

lemma an_neg (n : ℕ) : an (n + 1) < 0 := by
  rw [an_eq]
  have : (0 : ℝ) < catalan n := by
    have h1 : ((n : ℝ) + 1) * catalan n = n.centralBinom := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    have h2 : (0 : ℝ) < n.centralBinom := by exact_mod_cast n.centralBinom_pos
    by_contra h; push_neg at h; nlinarith [mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) (neg_nonneg.2 h)]
  apply div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma sum_an (n : ℕ) : ∑ i ∈ range (n + 1), an i = -2 * ((n : ℝ) + 1) * an (n + 1) := by
  induction n with
  | zero => simp [an_succ, an_zero]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have := an_rec (n + 1); push_cast at this ⊢; linear_combination 2 * this

lemma an_summable : Summable fun n => |an n| := by
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := 1) (fun n => abs_nonneg _)
  intro n
  have h : ∑ i ∈ range n, |an (i + 1)| = -∑ i ∈ range n, an (i + 1) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => abs_of_neg (an_neg i)
  have h1 := sum_an n
  rw [sum_range_succ', an_zero] at h1
  rw [h]
  nlinarith [mul_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity) (neg_pos.2 (an_neg n))]

lemma an_conv (n : ℕ) : ∑ ij ∈ antidiagonal (n + 2), an ij.1 * an ij.2 = 0 := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', an_zero]
  have h : ∑ p ∈ antidiagonal n, an (p.1 + 1) * an (p.2 + 1) = 4 * catalan (n + 1) / 4 ^ (n + 2) := by
    rw [catalan_succ']; push_cast; rw [mul_sum, sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [an_eq, an_eq, ← mem_antidiagonal.1 hp]
    have h1 : (4 : ℝ) ^ (p.1 + 1) ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ (p.2 + 1) ≠ 0 := by positivity
    rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add]
    field_simp; ring
  simp only [] at h ⊢
  rw [h, show n + 1 + 1 = (n + 1) + 1 from rfl, an_eq (n + 1)]
  ring

/-- `(1-z)^{1/2}` for `|z| ≤ 1` -/
noncomputable def wz (z : ℂ) : ℂ := ∑' n, (an n : ℂ) * z ^ n

lemma norm_term {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖(an n : ℂ) * z ^ n‖ ≤ |an n| := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma wz_summable {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun n => ‖(an n : ℂ) * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term hz) an_summable

lemma wz_sq {z : ℂ} (hz : ‖z‖ ≤ 1) : wz z * wz z = 1 - z := by
  unfold wz
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (wz_summable hz) (wz_summable hz)]
  have h : ∀ n, ∑ kl ∈ antidiagonal n, (an kl.1 : ℂ) * z ^ kl.1 * ((an kl.2 : ℂ) * z ^ kl.2)
      = ((∑ ij ∈ antidiagonal n, an ij.1 * an ij.2 : ℝ) : ℂ) * z ^ n := fun n => by
    push_cast; rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add]; ring
  simp only [h]
  rw [tsum_eq_sum (s := range 2) fun n hn => ?_]
  · have a1 : ∑ ij ∈ antidiagonal 1, an ij.1 * an ij.2 = -1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
      simp [an_zero, an_succ]; norm_num
    rw [sum_range_succ, sum_range_one, a1]
    simp [an_zero]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
    rw [an_conv]; simp

/-- `E(s) = ∑ a_n² s^{2n}` -/
noncomputable def Es (s : ℝ) : ℝ := ∑' n, an n ^ 2 * s ^ (2 * n)
/-- `b_k(s) = ∑ c_{k,n} s^{k+2n}`, `c_{k,n} = -2 a_n a_{n+k}` -/
noncomputable def bk (k : ℕ) (s : ℝ) : ℝ := ∑' n, -2 * an n * an (n + k) * s ^ (k + 2 * n)

lemma an_prod_summable : Summable fun p : ℕ × ℕ => |an p.1| * |an p.2| := by
  have h : Summable fun n => ‖|an n|‖ := by simpa only [Real.norm_eq_abs, abs_abs] using an_summable
  exact summable_mul_of_summable_norm (f := fun n => |an n|) (g := fun n => |an n|) h h

lemma pw_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ) : |s ^ n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_le_one₀ h0 h1

/-- the double series of `|1 - s u|` -/
noncomputable def Fd (s : ℝ) (u : ℂ) (p : ℕ × ℕ) : ℝ :=
  an p.1 * an p.2 * s ^ (p.1 + p.2) * (u ^ p.1 * (starRingEnd ℂ) u ^ p.2).re

lemma Fd_abs {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) (p : ℕ × ℕ) :
    |Fd s u p| ≤ |an p.1| * |an p.2| := by
  unfold Fd
  rw [abs_mul, abs_mul, abs_mul]
  have h2 : |(u ^ p.1 * (starRingEnd ℂ) u ^ p.2).re| ≤ 1 := by
    refine (Complex.abs_re_le_abs _).trans ?_
    rw [← Complex.norm_eq_abs, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hu]; simp
  calc _ ≤ |an p.1| * |an p.2| * 1 * 1 := by
        gcongr; exact pw_le h0 h1 _
    _ = _ := by ring

lemma Fd_hasSum {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (Fd s u) ‖1 - (s : ℂ) * u‖ := by
  have hz : ‖(s : ℂ) * u‖ ≤ 1 := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
  set z := (s : ℂ) * u with hzd
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℂ, A = fun n => (an n : ℂ) * z ^ n := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℂ, B = fun n => (starRingEnd ℂ) (A n) := ⟨_, rfl⟩
  have hAn : Summable fun n => ‖A n‖ := by rw [hA]; exact wz_summable hz
  have hBn : Summable fun n => ‖B n‖ := by
    have : (fun n => ‖B n‖) = fun n => ‖A n‖ := by funext n; rw [hB]; exact RCLike.norm_conj _
    rw [this]; exact hAn
  have hs : HasSum A (wz z) := by
    have := hAn.of_norm.hasSum
    have e : (∑' n, A n) = wz z := by rw [hA]; rfl
    rwa [e] at this
  have hc : HasSum B ((starRingEnd ℂ) (wz z)) := by
    have := Complex.hasSum_conj'.2 hs
    rw [hB]; exact this
  have hp := hs.mul hc (summable_mul_of_summable_norm hAn hBn)
  have hr := Complex.hasSum_re hp
  have hv : (wz z * (starRingEnd ℂ) (wz z)).re = ‖1 - z‖ := by
    rw [← wz_sq hz, norm_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]
  rw [hv] at hr
  convert hr using 1
  funext p
  unfold Fd
  have : (an p.1 : ℂ) * z ^ p.1 * (starRingEnd ℂ) ((an p.2 : ℂ) * z ^ p.2)
      = ((an p.1 * an p.2 * s ^ (p.1 + p.2) : ℝ) : ℂ) * (u ^ p.1 * (starRingEnd ℂ) u ^ p.2) := by
    rw [hzd]; simp only [map_mul, map_pow, Complex.conj_ofReal]; push_cast; ring
  rw [hB, hA]; simp only []
  rw [this, Complex.re_ofReal_mul]

lemma conj_mul_one {u : ℂ} (hu : ‖u‖ = 1) : u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

lemma b_summable {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) :
    Summable fun n => -2 * an n * an (n + k) * s ^ (k + 2 * n) := by
  have hi : Function.Injective fun n : ℕ => (n, n + k) := fun a b h => (Prod.ext_iff.1 h).1
  refine Summable.of_norm_bounded _ ((an_prod_summable.comp_injective hi).mul_left 2) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  calc _ ≤ |(-2 : ℝ)| * |an n| * |an (n + k)| * 1 := by gcongr; exact pw_le h0 h1 _
    _ = _ := by norm_num; ring

lemma E_summable {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Summable fun n => an n ^ 2 * s ^ (2 * n) := by
  have := (b_summable h0 h1 0).mul_left (-1 / 2)
  convert this using 2 with n; simp; ring

/-- eq:series -/
theorem series {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun k : ℕ => bk (k + 1) s * (u ^ (k + 1)).re) (Es s - ‖1 - (s : ℂ) * u‖) := by
  have hF := Fd_hasSum h0 h1 hu
  have hc := conj_mul_one hu
  let gD : ℕ → ℕ × ℕ := fun n => (n, n)
  let gU : ℕ × ℕ → ℕ × ℕ := fun q => (q.2, q.2 + (q.1 + 1))
  let gL : ℕ × ℕ → ℕ × ℕ := fun q => (q.2 + (q.1 + 1), q.2)
  have iD : Function.Injective gD := fun a b h => (Prod.ext_iff.1 h).1
  have iU : Function.Injective gU := fun a b h => by
    have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
    simp only [gU] at h1 h2; exact Prod.ext (by omega) (by omega)
  have iL : Function.Injective gL := fun a b h => by
    have h1 := (Prod.ext_iff.1 h).1; have h2 := (Prod.ext_iff.1 h).2
    simp only [gL] at h1 h2; exact Prod.ext (by omega) (by omega)
  have hD : ∀ n, Fd s u (gD n) = an n ^ 2 * s ^ (2 * n) := fun n => by
    simp only [Fd, gD]; rw [← mul_pow, hc, one_pow, Complex.one_re]; ring
  have eU : ∀ q, Fd s u (gU q) = an q.2 * an (q.2 + (q.1 + 1)) * s ^ (q.1 + 1 + 2 * q.2)
      * (u ^ (q.1 + 1)).re := fun q => by
    simp only [Fd, gU]
    have : u ^ q.2 * (starRingEnd ℂ) u ^ (q.2 + (q.1 + 1)) = (starRingEnd ℂ) (u ^ (q.1 + 1)) := by
      rw [pow_add, ← mul_assoc, ← mul_pow, hc, one_pow, one_mul, map_pow]
    rw [this, Complex.conj_re, show q.2 + (q.2 + (q.1 + 1)) = q.1 + 1 + 2 * q.2 by ring]
  have eL : ∀ q, Fd s u (gL q) = Fd s u (gU q) := fun q => by
    rw [eU]; simp only [Fd, gL]
    have : u ^ (q.2 + (q.1 + 1)) * (starRingEnd ℂ) u ^ q.2 = u ^ (q.1 + 1) := by
      rw [pow_add, mul_right_comm, ← mul_pow, hc, one_pow, one_mul]
    rw [this, show q.2 + (q.1 + 1) + q.2 = q.1 + 1 + 2 * q.2 by ring]; ring
  have sU := hF.summable.comp_injective iU
  have tD : HasSum (Fd s u ∘ gD) (Es s) := by
    have := (E_summable h0 h1).hasSum
    convert this using 1; funext n; exact hD n
  have split : ∀ (γ : Type) (g : γ → ℕ × ℕ), Function.Injective g → ∀ a, HasSum (Fd s u ∘ g) a →
      HasSum ((Set.range g).indicator (Fd s u)) a := fun γ g hg a h =>
    (hg.hasSum_iff fun x hx => Set.indicator_of_not_mem hx _).1 (by
      convert h using 1; funext x; exact Set.indicator_of_mem (Set.mem_range_self x) _)
  have kD := split _ gD iD _ tD
  have kU := split _ gU iU _ sU.hasSum
  have kL := split _ gL iL _ (show HasSum (Fd s u ∘ gL) (∑' b, (Fd s u ∘ gU) b) by
    convert sU.hasSum using 1; funext q; exact eL q)
  have hall := (kD.add kU).add kL
  have e : (fun p => (Set.range gD).indicator (Fd s u) p + (Set.range gU).indicator (Fd s u) p
      + (Set.range gL).indicator (Fd s u) p) = Fd s u := by
    funext p
    obtain ⟨a, b⟩ := p
    have mD : (a, b) ∈ Set.range gD ↔ a = b := by
      constructor
      · rintro ⟨n, h⟩; have := Prod.ext_iff.1 h; simp only [gD] at this; omega
      · rintro rfl; exact ⟨a, rfl⟩
    have mU : (a, b) ∈ Set.range gU ↔ a < b := by
      constructor
      · rintro ⟨n, h⟩; have := Prod.ext_iff.1 h; simp only [gU] at this; omega
      · intro h; exact ⟨(b - a - 1, a), Prod.ext rfl (by simp only [gU]; omega)⟩
    have mL : (a, b) ∈ Set.range gL ↔ b < a := by
      constructor
      · rintro ⟨n, h⟩; have := Prod.ext_iff.1 h; simp only [gL] at this; omega
      · intro h; exact ⟨(a - b - 1, b), Prod.ext (by simp only [gL]; omega) rfl⟩
    classical
    simp only [Set.indicator_apply, mD, mU, mL]
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.not_lt]
    · simp [h]
    · simp [h, h.ne', h.not_lt]
  rw [e] at hall
  have hval := hall.unique hF
  -- sum over k of the sums over n
  have hU : HasSum (fun q => Fd s u (gU q)) ((Es s - ‖1 - (s : ℂ) * u‖) / (-2)) := by
    have := sU.hasSum
    convert this using 1
    have h3 : (∑' b, (Fd s u ∘ gU) b) = (‖1 - (s : ℂ) * u‖ - Es s) / 2 := by linarith
    rw [h3]; ring
  have hf := (hU.mul_left (-2)).prod_fiberwise (g := fun k => bk (k + 1) s * (u ^ (k + 1)).re)
    fun k => by
      have := (b_summable h0 h1 (k + 1)).hasSum.mul_right (u ^ (k + 1)).re
      convert this using 1
      funext n; rw [eU]; ring
  convert hf using 1; ring

/-! ### The values at `s = 1` -/
noncomputable def be (k : ℕ) : ℝ := ∑' n, an n * an (n + k)

lemma be_summable (k : ℕ) : Summable fun n => an n * an (n + k) := by
  have := (b_summable (s := 1) (by norm_num) le_rfl k).mul_left (-1 / 2)
  convert this using 2 with n; simp; ring

lemma an_tendsto : Filter.Tendsto an Filter.atTop (𝓝 0) :=
  (summable_abs_iff.1 an_summable).tendsto_atTop_zero

lemma n_an_le (n : ℕ) : |(n : ℝ) * an n| ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h1 := sum_an n
    have h2 := an_neg n
    rw [sum_range_succ', an_zero] at h1
    have h3 : ∑ i ∈ range n, an (i + 1) ≤ 0 := sum_nonpos fun i _ => (an_neg i).le
    have h4 : 0 < ((n : ℝ) + 1) * (-an (n + 1)) := mul_pos (by positivity) (by linarith)
    push_cast
    rw [abs_le]; constructor <;> nlinarith

/-- recursion for `∑ a_n a_{n+k}`, by a telescoping sum -/
lemma be_rec (k : ℕ) : (2 * (k : ℝ) + 3) * be (k + 1) = (2 * k - 1) * be k := by
  have hs := ((be_summable (k + 1)).hasSum.mul_left (2 * (k : ℝ) + 3)).sub
    ((be_summable k).hasSum.mul_left (2 * (k : ℝ) - 1))
  have ht : ∀ m, ∑ n ∈ range m, ((2 * (k : ℝ) + 3) * (an n * an (n + (k + 1)))
      - (2 * k - 1) * (an n * an (n + k))) = -2 * (m * an m) * an (m + k) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      have h1 := an_rec m
      have h2 := an_rec (m + k)
      have h3 : ((m : ℝ) + k + 1) ≠ 0 := by positivity
      push_cast at h2 ⊢
      rw [show m + 1 + k = m + k + 1 by ring, show m + (k + 1) = m + k + 1 by ring, h1]
      apply mul_left_cancel₀ h3
      linear_combination ((2 * (k : ℝ) + 3) * an m + 2 * (m - 1 / 2) * an m) * h2
  have hl := hs.tendsto_sum_nat
  simp only [ht] at hl
  have h0 : Filter.Tendsto (fun m : ℕ => -2 * ((m : ℝ) * an m) * an (m + k)) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => 2 * |an (m + k)|) Filter.atTop (𝓝 0) := by
      have := ((Filter.tendsto_add_atTop_iff_nat k).2 an_tendsto).abs.const_mul 2
      simpa using this
    refine squeeze_zero_norm (fun m => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have := n_an_le m
    calc _ ≤ |(-2 : ℝ)| * 1 * |an (m + k)| := by gcongr
      _ = _ := by norm_num
  have := tendsto_nhds_unique hl h0
  unfold be at this ⊢; linarith

lemma be_eq (k : ℕ) : (4 * (k : ℝ) ^ 2 - 1) * be k = -be 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih]; push_cast; linear_combination (2 * (k : ℝ) + 1) * be_rec k

lemma bk_one_be (k : ℕ) : bk k 1 = -2 * be k := by
  unfold bk be; rw [← tsum_mul_left]; congr 1; funext n; simp; ring
lemma Es_one_be : Es 1 = be 0 := by unfold Es be; congr 1; funext n; simp; ring

lemma dk_den {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < 4 * (k : ℝ) ^ 2 - 1 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma be_zero : be 0 = cc := by
  have h1 := series (s := 1) (by norm_num) le_rfl (u := -1) (by simp)
  have h2 := eqN (-1) (by simp)
  have h3 : ∀ k : ℕ, bk (k + 1) 1 * ((-1 : ℂ) ^ (k + 1)).re
      = be 0 / cc * (dk (k + 1) * ((-1 : ℂ) ^ (k + 1)).re) := fun k => by
    have hd := dk_den (Nat.succ_pos k)
    have := be_eq (k + 1)
    have hc := cc_pos.ne'
    have e : bk (k + 1) 1 = be 0 / cc * dk (k + 1) := by
      rw [bk_one_be]
      have e1 : dk (k + 1) = 2 * cc / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by unfold dk cc; ring
      rw [e1]
      have hd' := hd.ne'
      simp only [Nat.succ_eq_add_one] at hd'
      rw [show be 0 / cc * (2 * cc / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1))
        = (be 0 / cc * cc) * 2 / (4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) by ring, div_mul_cancel₀ _ hc,
        eq_div_iff hd']
      linear_combination (-2) * this
    rw [e]; ring
  simp only [h3] at h1
  have h4 := h1.unique (h2.mul_left (be 0 / cc))
  have hn : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
  have hn' : ‖(1 : ℂ) - ((1 : ℝ) : ℂ) * -1‖ = 2 := by norm_num
  rw [hn, hn', Es_one_be] at h4
  have hc := cc_pos.ne'
  field_simp at h4; linarith

/-- `E(1) = c` -/
theorem Es_one : Es 1 = cc := by rw [Es_one_be, be_zero]
/-- `b_k(1) = d_k` -/
theorem bk_one {k : ℕ} (hk : 1 ≤ k) : bk k 1 = dk k := by
  have h1 := be_eq k; have hd := (dk_den hk).ne'
  rw [be_zero] at h1
  rw [bk_one_be, show dk k = 2 * cc / (4 * (k : ℝ) ^ 2 - 1) by unfold dk cc; ring, eq_div_iff hd]
  linear_combination (-2) * h1

/-! ### Bounds on `[0,1]` -/
lemma c_nonpos (k n : ℕ) (hk : 1 ≤ k) : -2 * an (n + 1) * an (n + 1 + k) ≤ 0 := by
  have h1 := an_neg n
  have h2 := an_neg (n + k)
  rw [show n + k + 1 = n + 1 + k by ring] at h2
  nlinarith [mul_pos (neg_pos.2 h1) (neg_pos.2 h2)]

theorem bk_nonneg {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ bk k s := by
  have hs := (b_summable (s := 1) (by norm_num) le_rfl k).hasSum.mul_left (s ^ k)
  have e : s ^ k * bk k 1 ≤ bk k s := by
    refine hasSum_le (fun n => ?_) hs (b_summable h0 h1 k).hasSum
    cases n with
    | zero => simp; linarith
    | succ n =>
      have hc := c_nonpos k n hk
      have hp : s ^ (k + 2 * (n + 1)) ≤ s ^ k := pow_le_pow_of_le_one h0 h1 (by omega)
      rw [one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonpos_left hp hc
  rw [bk_one hk] at e
  exact (mul_nonneg (pow_nonneg h0 _) (dk_pos hk).le).trans e

/-- `(1-s^m)/m` decreases in `m` -/
lemma rho_anti {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (k : ℝ) * (1 - s ^ (k + j)) ≤ (k + j) * (1 - s ^ k) := by
  have g : ∀ m : ℕ, (m : ℝ) * (1 - s ^ (m + 1)) ≤ (m + 1) * (1 - s ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      have h2 : 0 ≤ s ^ m := pow_nonneg h0 m
      have h3 : s * ((m : ℝ) * (1 - s ^ (m + 1))) ≤ s * ((m + 1) * (1 - s ^ m)) :=
        mul_le_mul_of_nonneg_left ih h0
      have e1 : s ^ (m + 1) = s * s ^ m := by ring
      have e2 : s ^ (m + 1 + 1) = s * s * s ^ m := by ring
      rw [e2, e1]; rw [e1] at h3
      have h4 : 0 ≤ (1 - s) * (1 - s ^ m) :=
        mul_nonneg (by linarith) (by linarith [pow_le_one₀ h0 h1 (n := m)])
      nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1)), mul_nonneg h2 (sq_nonneg (1 - s))]
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := g (k + j)
    push_cast at h2 ⊢
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkj : (0 : ℝ) < (k : ℝ) + j := by positivity
    have h3 : ((k : ℝ) + j) * (k * (1 - s ^ (k + j + 1))) ≤ (k + j) * ((k + j + 1) * (1 - s ^ k)) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hk'.le,
        mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ (k : ℝ) + j + 1 by positivity)]
    have := le_of_mul_le_mul_left h3 hkj
    rw [show k + (j + 1) = k + j + 1 by ring]; linarith

/-- partial sums of `∑ (k+2n) c_{k,n}` -/
lemma sum_deriv (k m : ℕ) : ∑ n ∈ range m, ((k : ℝ) + 2 * n) * (-2 * an n * an (n + k))
    = 1 / 2 * ∑ n ∈ range m, (-2 * an n * an (n + k)) + 4 * m * (m + k) * (an m * an (m + k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have h1 := an_rec m
    have h2 := an_rec (m + k)
    push_cast at h2 ⊢
    rw [show m + 1 + k = m + k + 1 by ring]
    linear_combination (-4) * ((m : ℝ) + k + 1) * an (m + k + 1) * h1 - 4 * (m - 1 / 2) * an m * h2

/-- eq:bk (without `√s`), by an elementary argument instead of Lemma lem:gamma -/
theorem bk_le {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : bk k s ≤ dk k := by
  rw [← bk_one hk, ← sub_nonneg]
  have hs := (b_summable (s := 1) (by norm_num) le_rfl k).hasSum.sub (b_summable h0 h1 k).hasSum
  refine ge_of_tendsto' hs.tendsto_sum_nat fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : dk k ≤ ∑ n ∈ range m, (-2 * an n * an (n + k)) := by
    have hh := (b_summable (s := 1) (by norm_num) le_rfl k).hasSum
    have e : bk k 1 = _ := bk_one hk
    unfold bk at e; rw [e] at hh
    simp only [one_pow, mul_one] at hh
    have h2 := (hasSum_nat_add_iff' m).2 hh
    have : dk k - ∑ n ∈ range m, (-2 * an n * an (n + k)) ≤ 0 := by
      refine hasSum_le (fun n => ?_) h2 hasSum_zero
      obtain ⟨j, hj⟩ : ∃ j, n + m = j + 1 := ⟨n + m - 1, by omega⟩
      rw [hj]; exact c_nonpos k j hk
    linarith
  have hder : 0 ≤ ∑ n ∈ range m, ((k : ℝ) + 2 * n) * (-2 * an n * an (n + k)) := by
    rw [sum_deriv]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h2 := c_nonpos k j hk
    have h3 : 0 ≤ an (j + 1) * an (j + 1 + k) := by nlinarith
    have := (dk_pos hk).le.trans hd
    positivity
  have key : (1 - s ^ k) * ∑ n ∈ range m, ((k : ℝ) + 2 * n) * (-2 * an n * an (n + k))
      ≤ k * ∑ n ∈ range m, (-2 * an n * an (n + k) * 1 ^ (k + 2 * n)
        - -2 * an n * an (n + k) * s ^ (k + 2 * n)) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun n _ => ?_
    cases n with
    | zero => simp; linarith
    | succ n =>
      have h2 := c_nonpos k n hk
      have h3 := rho_anti h0 h1 k hk (2 * (n + 1))
      push_cast at h3 ⊢
      rw [one_pow]
      nlinarith [mul_le_mul_of_nonpos_left h3 h2]
  have h5 : 0 ≤ 1 - s ^ k := by linarith [pow_le_one₀ h0 h1 (n := k)]
  exact nonneg_of_mul_nonneg_right (a := (k : ℝ)) ((mul_nonneg h5 hder).trans key) hk'

theorem Es_mono {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : Es s ≤ Es t := by
  refine tsum_le_tsum (fun n => ?_) (E_summable h0 (hst.trans h1)) (E_summable (h0.trans hst) h1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hst _) (sq_nonneg _)

/-- the gain `c - E(s)` is at least each partial sum -/
theorem gain_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : ℕ) :
    ∑ n ∈ range m, an n ^ 2 * (1 - s ^ (2 * n)) ≤ cc - Es s := by
  rw [← Es_one]
  have h := (E_summable (s := 1) (by norm_num) le_rfl).hasSum.sub (E_summable h0 h1).hasSum
  have h2 := sum_le_hasSum (range m) (fun n _ => ?_) h
  · refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h2
    rw [one_pow]; ring
  · have := pow_le_one₀ h0 h1 (n := 2 * n)
    rw [one_pow]; nlinarith [sq_nonneg (an n)]

/-- `∑ d_k = c` -/
theorem dk_hasSum : HasSum (fun k : ℕ => dk (k + 1)) cc := by
  have := eqN 1 (by simp)
  simpa using this

end Hub

#print axioms Hub.series
#print axioms Hub.bk_one
#print axioms Hub.bk_le
#print axioms Hub.gain_ge
