/-
Statement.lean: the main theorem of the paper (label thm:main) as a proposition, and the reductions
of Section 2 (existence of a best hub, best hub = 0, best hub is a site, balance condition eq:grad).
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.ProperSpace

open Finset

namespace Hub

/-- `C(y) = ∑ m_i |p_i - y|`. -/
noncomputable def cost {ι : Type} [Fintype ι] (p : ι → ℂ) (m : ι → ℝ) (y : ℂ) : ℝ :=
  ∑ i, m i * ‖p i - y‖

/-- Theorem thm:main.  `R` is the minimum of the cost, so `C(p_i) < 4/π R` for a best hub is the
same as: for every point `o` some site costs less than `4/π` times the cost of `o`. -/
def MainTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℂ) (m : Fin n → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    ∀ o : ℂ, ∃ i, cost p m (p i) < 4 / Real.pi * cost p m o

/-- What remains after Section 2: the best hub is `0`, it is not a site, and eq:grad holds. -/
def MainAtZero : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℂ) (m : Fin n → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    (∀ i, p i ≠ 0) → ∑ i, (m i / ‖p i‖ : ℝ) • p i = 0 →
    ∃ i, cost p m (p i) < 4 / Real.pi * cost p m 0

lemma one_lt_c : 1 < 4 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]

section
variable {ι : Type} [Fintype ι] (p : ι → ℂ) (m : ι → ℝ)

lemma cost_continuous : Continuous (cost p m) := by
  unfold cost; fun_prop

lemma cost_nonneg (hm : ∀ i, 0 < m i) (y : ℂ) : 0 ≤ cost p m y :=
  sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)

/-- With two distinct sites every point has positive cost. -/
lemma cost_pos [Nontrivial ι] (hp : Function.Injective p) (hm : ∀ i, 0 < m i) (y : ℂ) :
    0 < cost p m y := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have : ∃ k, p k ≠ y := by
    by_contra h; push_neg at h; exact hij (hp ((h i).trans (h j).symm))
  obtain ⟨k, hk⟩ := this
  exact sum_pos' (fun i _ => mul_nonneg (hm i).le (norm_nonneg _))
    ⟨k, mem_univ _, mul_pos (hm k) (norm_pos_iff.2 (sub_ne_zero.2 hk))⟩

/-- A best hub exists. -/
theorem exists_bestHub [Nonempty ι] (hm : ∀ i, 0 < m i) : ∃ o, ∀ y, cost p m o ≤ cost p m y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply (cost_continuous p m).exists_forall_le
  have h1 : Filter.Tendsto (fun y : ℂ => m i * (‖y‖ - ‖p i‖)) (Filter.cocompact ℂ) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (hm i)
      (Filter.tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop (E := ℂ)))
  refine Filter.tendsto_atTop_mono (fun y => ?_) h1
  calc m i * (‖y‖ - ‖p i‖) ≤ m i * ‖p i - y‖ := by
        apply mul_le_mul_of_nonneg_left _ (hm i).le
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    _ ≤ cost p m y := single_le_sum (f := fun i => m i * ‖p i - y‖)
        (fun i _ => mul_nonneg (hm i).le (norm_nonneg _)) (mem_univ i)

lemma cost_translate (o y : ℂ) : cost (fun i => p i - o) m y = cost p m (y + o) := by
  unfold cost; refine sum_congr rfl fun i _ => ?_
  rw [show p i - o - y = p i - (y + o) by ring]

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]; ring

/-- `|p - s v| ≤ |p| - s Re(p̄ v)/|p| + s²|v|²/(2|p|)`. -/
lemma norm_sub_smul_le {a v : ℂ} (ha : a ≠ 0) (s : ℝ) :
    ‖a - s • v‖ ≤ ‖a‖ - s * (a.re * v.re + a.im * v.im) / ‖a‖ + s ^ 2 * ‖v‖ ^ 2 / (2 * ‖a‖) := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h2 : ‖a - s • v‖ ^ 2 = ‖a‖ ^ 2 - 2 * s * (a.re * v.re + a.im * v.im) + s ^ 2 * ‖v‖ ^ 2 := by
    simp only [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h3 : 2 * ‖a‖ * ‖a - s • v‖ ≤ ‖a‖ ^ 2 + ‖a - s • v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖a - s • v‖)]
  have h4 : ‖a - s • v‖ ≤ (‖a‖ ^ 2 + ‖a - s • v‖ ^ 2) / (2 * ‖a‖) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h4.trans (le_of_eq ?_)
  rw [h2]; generalize ‖a‖ = r at h0; field_simp; ring

/-- eq:grad.  If `0` is a best hub and not a site, then `∑ m_i p_i/|p_i| = 0`. -/
theorem balance_of_bestHub (hm : ∀ i, 0 < m i) (hp0 : ∀ i, p i ≠ 0)
    (hbest : ∀ y, cost p m 0 ≤ cost p m y) : ∑ i, (m i / ‖p i‖ : ℝ) • p i = 0 := by
  set g : ℂ := ∑ i, (m i / ‖p i‖ : ℝ) • p i with hg
  set K : ℝ := ∑ i, m i * (‖g‖ ^ 2 / (2 * ‖p i‖)) with hK
  have hK0 : 0 ≤ K := sum_nonneg fun i _ => mul_nonneg (hm i).le (by positivity)
  have hgre : g.re = ∑ i, m i / ‖p i‖ * (p i).re := by simp [hg, Complex.re_sum]
  have hgim : g.im = ∑ i, m i / ‖p i‖ * (p i).im := by simp [hg, Complex.im_sum]
  have hgs : ‖g‖ ^ 2 = ∑ i, m i * ((p i).re * g.re + (p i).im * g.im) / ‖p i‖ := by
    calc ‖g‖ ^ 2 = g.re * g.re + g.im * g.im := by rw [norm_sq_eq]; ring
      _ = (∑ i, m i / ‖p i‖ * (p i).re) * g.re + (∑ i, m i / ‖p i‖ * (p i).im) * g.im := by
          rw [← hgre, ← hgim]
      _ = _ := by
          rw [sum_mul, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have key : ∀ s : ℝ, 0 < s → ‖g‖ ^ 2 ≤ s * K := by
    intro s hs
    have h1 : cost p m (s • g) ≤ cost p m 0 - s * ‖g‖ ^ 2 + s ^ 2 * K := by
      calc cost p m (s • g) ≤ ∑ i, (m i * ‖p i - 0‖
              - s * (m i * ((p i).re * g.re + (p i).im * g.im) / ‖p i‖)
              + s ^ 2 * (m i * (‖g‖ ^ 2 / (2 * ‖p i‖)))) := by
            unfold cost; refine sum_le_sum fun i _ => ?_
            refine (mul_le_mul_of_nonneg_left (norm_sub_smul_le (hp0 i) s) (hm i).le).trans
              (le_of_eq ?_)
            rw [sub_zero]; ring
        _ = _ := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hgs, hK]; rfl
    have h2 := hbest (s • g)
    have h3 : s * ‖g‖ ^ 2 ≤ s * (s * K) := by nlinarith
    exact le_of_mul_le_mul_left h3 hs
  by_contra hne
  have hpos : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
  have h := key (‖g‖ ^ 2 / (2 * (K + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  nlinarith

end

/-- Section 2: Theorem thm:main follows from the case "best hub 0, not a site, eq:grad". -/
theorem mainTheorem_of_atZero (H : MainAtZero) : MainTheorem := by
  intro n hn p m hp hm o'
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨o, ho⟩ := exists_bestHub p m hm
  suffices h : ∃ i, cost p m (p i) < 4 / Real.pi * cost p m o by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi.trans_le (mul_le_mul_of_nonneg_left (ho o') (by linarith [one_lt_c]))⟩
  by_cases hs : ∃ i, p i = o
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, ?_⟩
    rw [hi]; nlinarith [cost_pos p m hp hm o, one_lt_c]
  · push_neg at hs
    have h0 : ∀ i, p i - o ≠ 0 := fun i => sub_ne_zero.2 (hs i)
    obtain ⟨i, hi⟩ := H n hn (fun i => p i - o) m (fun a b hab => hp (sub_left_injective hab)) hm h0
      (balance_of_bestHub _ m hm h0 fun y => by
        rw [cost_translate, cost_translate, zero_add]; exact ho _)
    refine ⟨i, ?_⟩
    rw [cost_translate, cost_translate, zero_add, sub_add_cancel] at hi
    exact hi

end Hub

#print axioms Hub.exists_bestHub
#print axioms Hub.balance_of_bestHub
#print axioms Hub.mainTheorem_of_atZero
