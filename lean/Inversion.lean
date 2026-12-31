/-
Inversion.lean: Section 2, "Mirror points".  X_i = p_i/|p_i|², q_i = m_i |p_i|,
C(p_i) = Φ(X_i)/|X_i|, eq:delta, eq:hub, and the freedom of scaling.
-/
import Statement

open Finset

namespace Hub

noncomputable def cc : ℝ := 4 / Real.pi

/-- mirror point -/
noncomputable def mir (p : ℂ) : ℂ := (1 / ‖p‖ ^ 2 : ℝ) • p

section
variable {ι : Type} [Fintype ι]

/-- `Φ(Y) = ∫ |X - Y| dq(X)` -/
noncomputable def Phi (X : ι → ℂ) (q : ι → ℝ) (Y : ℂ) : ℝ := ∑ j, q j * ‖X j - Y‖

/-- eq:delta: `δ(Y) = Φ(Y) - c ρ_Y q(all)` -/
noncomputable def delta (X : ι → ℂ) (q : ι → ℝ) (Y : ℂ) : ℝ := Phi X q Y - cc * ‖Y‖ * ∑ j, q j

lemma norm_mir {p : ℂ} (hp : p ≠ 0) : ‖mir p‖ = 1 / ‖p‖ := by
  have h : 0 < ‖p‖ := norm_pos_iff.2 hp
  unfold mir
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  generalize ‖p‖ = r at h; field_simp; ring

lemma mir_ne_zero {p : ℂ} (hp : p ≠ 0) : mir p ≠ 0 := by
  have h : 0 < ‖p‖ := norm_pos_iff.2 hp
  exact smul_ne_zero (by positivity) hp

/-- `|p - p'| = |X - X'| / (ρ ρ')`, written without division. -/
lemma norm_mir_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖mir a - mir b‖ * (‖a‖ * ‖b‖) = ‖a - b‖ := by
  have h1 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h2 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have key : (‖mir a - mir b‖ * (‖a‖ * ‖b‖)) ^ 2 = ‖a - b‖ ^ 2 := by
    have e1 : ‖mir a - mir b‖ ^ 2
        = 1 / ‖a‖ ^ 2 + 1 / ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      have ea := norm_sq_eq a
      have eb := norm_sq_eq b
      have : ‖mir a - mir b‖ ^ 2 = (1 / ‖a‖ ^ 2) ^ 2 * (a.re ^ 2 + a.im ^ 2)
          + (1 / ‖b‖ ^ 2) ^ 2 * (b.re ^ 2 + b.im ^ 2)
          - 2 * (1 / ‖a‖ ^ 2) * (1 / ‖b‖ ^ 2) * (a.re * b.re + a.im * b.im) := by
        rw [norm_sq_eq]; unfold mir
        simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [this, ← ea, ← eb]
      generalize ‖a‖ = r at h1; generalize ‖b‖ = s at h2; field_simp; ring
    have e2 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
      simp only [norm_sq_eq, Complex.sub_re, Complex.sub_im]; ring
    rw [mul_pow, e1, e2]
    generalize ‖a‖ = r at h1; generalize ‖b‖ = s at h2; field_simp; ring
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key

variable (p : ι → ℂ) (m : ι → ℝ)

/-- `C(p_i) ρ_i = Φ(X_i)` -/
theorem cost_eq_Phi (hp0 : ∀ i, p i ≠ 0) (i : ι) :
    cost p m (p i) * ‖mir (p i)‖ = Phi (fun j => mir (p j)) (fun j => m j * ‖p j‖) (mir (p i)) := by
  have h : 0 < ‖p i‖ := norm_pos_iff.2 (hp0 i)
  rw [norm_mir (hp0 i)]
  unfold cost Phi
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← norm_mir_sub (hp0 j) (hp0 i)]
  generalize ‖p i‖ = r at h; field_simp; ring

/-- `R = q(all)` -/
theorem cost_zero_eq : cost p m 0 = ∑ j, m j * ‖p j‖ := by simp [cost]

/-- `C(p_i) < c R` if and only if `δ(X_i) < 0`. -/
theorem cost_lt_iff (hp0 : ∀ i, p i ≠ 0) (i : ι) :
    cost p m (p i) < cc * cost p m 0 ↔
      delta (fun j => mir (p j)) (fun j => m j * ‖p j‖) (mir (p i)) < 0 := by
  have h : 0 < ‖mir (p i)‖ := norm_pos_iff.2 (mir_ne_zero (hp0 i))
  unfold delta
  rw [← cost_eq_Phi p m hp0 i, ← cost_zero_eq p m, sub_neg,
    show cc * ‖mir (p i)‖ * cost p m 0 = cc * cost p m 0 * ‖mir (p i)‖ by ring,
    mul_lt_mul_right h]

/-- eq:hub: `∫ ρ e^{iθ} dq = ∑ q_i X_i = 0` -/
theorem hub_condition (hp0 : ∀ i, p i ≠ 0) (hb : ∑ i, (m i / ‖p i‖ : ℝ) • p i = 0) :
    ∑ i, (m i * ‖p i‖ : ℝ) • mir (p i) = 0 := by
  rw [← hb]; refine sum_congr rfl fun i _ => ?_
  have h : 0 < ‖p i‖ := norm_pos_iff.2 (hp0 i)
  unfold mir; rw [smul_smul]; congr 1
  generalize ‖p i‖ = r at h; field_simp; ring

/-- Lengths and masses may be scaled. -/
theorem delta_scale (X : ι → ℂ) (q : ι → ℝ) (l r : ℝ) (hl : 0 < l) (Y : ℂ) :
    delta (fun j => (l : ℝ) • X j) (fun j => r * q j) (l • Y) = l * r * delta X q Y := by
  unfold delta Phi
  have : ∀ j, r * q j * ‖l • X j - l • Y‖ = l * r * (q j * ‖X j - Y‖) := fun j => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]; ring
  simp only [this, ← mul_sum]
  rw [norm_smul, Real.norm_of_nonneg hl.le]; ring

end

lemma mir_injOn {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : mir a = mir b) : a = b := by
  have := norm_mir_sub ha hb
  rw [h, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

/-- The main theorem in mirror form: finitely many distinct points `X_i ≠ 0`, masses `q_i > 0`,
eq:hub; then `δ(X_i) < 0` for some `i`. -/
def MirrorMain : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Fin n → ℂ) (q : Fin n → ℝ), Function.Injective X → (∀ i, X i ≠ 0) →
    (∀ i, 0 < q i) → ∑ i, q i • X i = 0 → ∃ i, delta X q (X i) < 0

theorem mainTheorem_of_mirror (H : MirrorMain) : MainTheorem := by
  apply mainTheorem_of_atZero
  intro n hn p m hp hm hp0 hb
  obtain ⟨i, hi⟩ := H n hn (fun j => mir (p j)) (fun j => m j * ‖p j‖)
    (fun a b h => hp (mir_injOn (hp0 a) (hp0 b) h)) (fun i => mir_ne_zero (hp0 i))
    (fun i => mul_pos (hm i) (norm_pos_iff.2 (hp0 i))) (hub_condition p m hp0 hb)
  exact ⟨i, (cost_lt_iff p m hp0 i).2 hi⟩

end Hub

#print axioms Hub.cost_eq_Phi
#print axioms Hub.hub_condition
#print axioms Hub.delta_scale
#print axioms Hub.mainTheorem_of_mirror
