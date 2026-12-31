/-
Ring.lean: a normalised ring configuration (Section 6, "Coordinates in the ring"), the weights of
Section 7 and the exact splitting of J (items (i) to (iii) before any estimate).
-/
import Weights

open Finset
set_option linter.unusedVariables false

namespace Hub

/-! constants of Table tab:par -/
noncomputable def bet : ℝ := 5.4
noncomputable def aa : ℝ := 0.373
noncomputable def kap : ℝ := 1 / Real.sin 0.835
noncomputable def ebar : ℝ := 0.42
noncomputable def y0 : ℝ := 2 * (1 + ebar)

lemma kap_pos : 0 < kap :=
  one_div_pos.2 (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))

lemma two_kap_lt : 2 * kap < y0 := by
  have h := Real.sin_bound (x := 0.835) (by rw [abs_of_pos] <;> norm_num)
  rw [abs_of_pos (a := (0.835 : ℝ)) (by norm_num), abs_le] at h
  have hs : (0.7126 : ℝ) < Real.sin 0.835 := by norm_num at h ⊢; linarith [h.1]
  unfold kap y0 ebar
  rw [mul_one_div, div_lt_iff₀ (by linarith)]; norm_num; linarith

/-- Sites in the ring `X_i = σ_i² e_i` with masses `q_i`, normalised by `q(S) = 1`, `∫σ dq = 1`;
sites outside `Xo_k` with masses `qo_k`; `us = u_*`, `mub = μ̄`, `so = s_*`. -/
structure Cfg (ι κ : Type) [Fintype ι] [Fintype κ] where
  q : ι → ℝ
  σ : ι → ℝ
  e : ι → ℂ
  qo : κ → ℝ
  Xo : κ → ℂ
  us : ℝ
  mub : ℝ
  so : ℝ
  hq : ∀ i, 0 < q i
  hq1 : ∑ i, q i = 1
  hσ1 : ∑ i, q i * σ i = 1
  he : ∀ i, ‖e i‖ = 1
  hus : us ≤ 0.01077
  hu : ∀ i, |σ i - 1| ≤ us
  hmub : ∑ i, q i * (σ i - 1) ^ 2 ≤ mub
  hqo : ∀ k, 0 < qo k
  hso : ∀ k, ‖Xo k‖ ≤ so
  hso1 : so < 1
  hub : ∑ i, q i • ((σ i ^ 2 : ℝ) • e i) + ∑ k, qo k • Xo k = 0

lemma dot_le (a b : ℂ) : |a.re * b.re + a.im * b.im| ≤ ‖a‖ * ‖b‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq_eq, norm_sq_eq]; nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]

namespace Cfg
variable {ι κ : Type} [Fintype ι] [Fintype κ] (C : Cfg ι κ)

noncomputable def u (i : ι) : ℝ := C.σ i - 1
noncomputable def X (i : ι) : ℂ := (C.σ i ^ 2 : ℝ) • C.e i
noncomputable def N (i j : ι) : ℝ := ‖C.e i - C.e j‖
/-- `cos(θ_i - θ_j)` -/
noncomputable def co (i j : ι) : ℝ := (C.e i).re * (C.e j).re + (C.e i).im * (C.e j).im
noncomputable def H (i j : ι) : ℝ := cc - C.N i j - dk 1 * C.co i j
/-- the `e` of eq:e -/
noncomputable def er (i j : ι) : ℝ := ‖C.X i - C.X j‖ - C.σ i * C.σ j * C.N i j
noncomputable def hs : ℝ := 1 / (1 - C.us)
noncomputable def z0 : ℝ := 1 + C.us ^ 2 / (1 - C.us) ^ 2
noncomputable def Th : ℝ := 4 * (1 + C.us) / cc
noncomputable def yb (i j : ι) : ℝ := y0 - kap * C.N i j
noncomputable def ph (v : ℝ) (i j : ι) : ℝ := psi (C.N i j) (2 * C.hs * v)
noncomputable def eps (Y : ι) : ℝ :=
  C.hs * (bet * |C.u Y| + C.Th * ∑ X, C.q X * (C.yb Y X * (C.ph |C.u Y| Y X + C.ph |C.u X| Y X)))
noncomputable def eP (i j : ι) : ℝ := (C.eps i + C.eps j) / 2
noncomputable def y (i j : ι) : ℝ := max 0 (2 * (1 + C.eP i j) - kap * C.N i j)
/-- eq:h; division by zero is zero in Lean, as the paper prescribes for `σ_X = σ_Y` -/
noncomputable def h (Y X : ι) : ℝ := 2 * C.y Y X * C.er Y X / (cc * (C.σ Y - C.σ X))
noncomputable def eta (Y : ι) : ℝ := ∑ X, C.q X * C.h Y X
noncomputable def W (Y : ι) : ℝ := 1 + (bet * C.u Y + C.eta Y) / C.σ Y
noncomputable def Qo : ℝ := ∑ k, C.qo k
/-- `δ(Y)` of eq:delta for a site of the ring; the total mass is `1 + q(O)` -/
noncomputable def del (Y : ι) : ℝ :=
  ∑ X, C.q X * ‖C.X X - C.X Y‖ + ∑ k, C.qo k * ‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2 * (1 + C.Qo)
/-- eq:J -/
noncomputable def J : ℝ := ∑ Y, C.q Y * (C.W Y * C.del Y)
/-- `∬ f dq dq'` -/
noncomputable def EE (f : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, C.q i * C.q j * f i j
noncomputable def P (Y : ι) : ℝ := ∑ X, C.q X * (C.σ X * C.N X Y)
noncomputable def G : ℝ := C.EE fun i j => C.σ i * C.σ j * C.H i j
noncomputable def U : ℝ := C.EE fun i j => (C.σ i - C.σ j) ^ 2
noncomputable def mu : ℝ := ∑ i, C.q i * C.u i ^ 2
noncomputable def s1 : ℂ := ∑ i, (C.q i * C.σ i) • C.e i
noncomputable def u1 : ℂ := ∑ i, (C.q i * C.u i) • C.e i
noncomputable def q2 : ℂ := ∑ i, C.q i • C.e i ^ 2
noncomputable def Ups : ℝ := √(C.EE fun i j => C.y i j ^ 2)
noncomputable def Psi : ℝ := 1 / cc ^ 2 * C.EE fun i j => C.y i j * (2 - dk 1 * C.N i j)

/-! ### calculus of double sums -/
lemma EE_mono {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) : C.EE f ≤ C.EE g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_pos (C.hq i) (C.hq j)).le
lemma EE_nonneg {f : ι → ι → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ C.EE f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_pos (C.hq i) (C.hq j)).le (h i j)
lemma EE_add (f g : ι → ι → ℝ) : C.EE (fun i j => f i j + g i j) = C.EE f + C.EE g := by
  unfold EE; simp only [mul_add, sum_add_distrib]
lemma EE_mul (c : ℝ) (f : ι → ι → ℝ) : C.EE (fun i j => c * f i j) = c * C.EE f := by
  unfold EE; simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma EE_comm (f : ι → ι → ℝ) : C.EE f = C.EE fun i j => f j i := by
  unfold EE; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma EE_prod (f g : ι → ℝ) :
    C.EE (fun i j => f i * g j) = (∑ i, C.q i * f i) * ∑ j, C.q j * g j := by
  unfold EE; rw [sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma EE_left (f : ι → ℝ) : C.EE (fun i _ => f i) = ∑ i, C.q i * f i := by
  have := C.EE_prod f (fun _ => 1)
  simpa [C.hq1] using this
lemma EE_iter (f : ι → ι → ℝ) : C.EE f = ∑ i, C.q i * ∑ j, C.q j * f i j := by
  unfold EE; simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma EE_cs (f g : ι → ι → ℝ) :
    C.EE (fun i j => f i j * g i j) ^ 2 ≤ C.EE (fun i j => f i j ^ 2) * C.EE fun i j => g i j ^ 2 := by
  unfold EE; simp only [← Fintype.sum_prod_type']
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro z _; have := (mul_pos (C.hq z.1) (C.hq z.2)).le; positivity
  · intro z _; have := (mul_pos (C.hq z.1) (C.hq z.2)).le; positivity
  · intro z _; ring
lemma E_cs (f g : ι → ℝ) :
    (∑ i, C.q i * (f i * g i)) ^ 2 ≤ (∑ i, C.q i * f i ^ 2) * ∑ i, C.q i * g i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i _; have := (C.hq i).le; positivity
  · intro i _; have := (C.hq i).le; positivity
  · intro i _; ring

/-! ### first facts -/
include C in
lemma nonemp : Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h
  have := C.hq1; simp at this
lemma us0 : 0 ≤ C.us := by
  obtain ⟨i⟩ := C.nonemp; exact (abs_nonneg _).trans (C.hu i)
lemma us1 : C.us < 1 := C.hus.trans_lt (by norm_num)
lemma σ_ge (i : ι) : 1 - C.us ≤ C.σ i := by linarith [(abs_le.1 (C.hu i)).1]
lemma σ_le (i : ι) : C.σ i ≤ 1 + C.us := by linarith [(abs_le.1 (C.hu i)).2]
lemma σ_pos (i : ι) : 0 < C.σ i := by linarith [C.σ_ge i, C.us1]
lemma hs_pos : 0 < C.hs := one_div_pos.2 (by linarith [C.us1])
lemma inv_σ_le (i : ι) : 1 / C.σ i ≤ C.hs :=
  one_div_le_one_div_of_le (by linarith [C.us1]) (C.σ_ge i)
lemma z0_ge : 1 ≤ C.z0 := by unfold z0; have := C.us1; linarith [show 0 ≤ C.us ^ 2 / (1 - C.us) ^ 2 by positivity]
lemma N_nonneg (i j : ι) : 0 ≤ C.N i j := norm_nonneg _
lemma N_symm (i j : ι) : C.N i j = C.N j i := norm_sub_rev _ _
lemma N_le (i j : ι) : C.N i j ≤ 2 := by
  have := norm_sub_le (C.e i) (C.e j); rw [C.he, C.he] at this; unfold N; linarith
lemma co_symm (i j : ι) : C.co i j = C.co j i := by unfold co; ring
lemma N_sq (i j : ι) : C.N i j ^ 2 = 2 - 2 * C.co i j := by
  have h1 := norm_sq_eq (C.e i); have h2 := norm_sq_eq (C.e j)
  rw [C.he] at h1 h2
  unfold N co; rw [norm_sq_eq, Complex.sub_re, Complex.sub_im]; linarith
lemma H_symm (i j : ι) : C.H i j = C.H j i := by unfold H; rw [C.N_symm, C.co_symm]
lemma X_sq (i j : ι) : ‖C.X i - C.X j‖ ^ 2
    = (C.σ i ^ 2 - C.σ j ^ 2) ^ 2 + (C.σ i * C.σ j * C.N i j) ^ 2 := by
  rw [mul_pow, C.N_sq]
  have h1 := norm_sq_eq (C.e i); have h2 := norm_sq_eq (C.e j)
  rw [C.he] at h1 h2
  rw [norm_sq_eq]; unfold X co
  simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (-(C.σ i ^ 4)) * h1 - (C.σ j ^ 4) * h2
lemma er_symm (i j : ι) : C.er i j = C.er j i := by
  unfold er; rw [norm_sub_rev, C.N_symm]; ring
lemma er_nonneg (i j : ι) : 0 ≤ C.er i j :=
  e_nonneg (C.σ_pos i) (C.σ_pos j) (C.N_nonneg i j) (norm_nonneg _) (C.X_sq i j)
lemma er_mul_N (i j : ι) : C.er i j * C.N i j ≤ 2 * C.z0 * (C.σ i - C.σ j) ^ 2 :=
  e_mul_N (C.N_nonneg i j) (norm_nonneg _) C.us0 C.us1 (C.hu i) (C.hu j) (C.X_sq i j)
lemma er_eq_zero {i j : ι} (h : C.σ i = C.σ j) : C.er i j = 0 := by
  have h1 := e_le_D (C.σ_pos i) (C.σ_pos j) (C.N_nonneg i j) (C.X_sq i j)
  rw [h, sub_self, abs_zero] at h1
  have h2 := C.er_nonneg i j
  unfold er at h2 ⊢; rw [h] at h2 ⊢; linarith
lemma y_symm (i j : ι) : C.y i j = C.y j i := by unfold y eP; rw [C.N_symm, add_comm (C.eps i)]
lemma y_nonneg (i j : ι) : 0 ≤ C.y i j := le_max_left _ _
/-- `h_{YX} = -h_{XY}` -/
lemma h_antisymm (Y X : ι) : C.h Y X = -C.h X Y := by
  unfold h; rw [C.y_symm, C.er_symm, ← neg_sub (C.σ X), mul_neg, div_neg]
lemma h_mul (Y X : ι) : cc * (C.h Y X * (C.σ Y - C.σ X)) = 2 * (C.y Y X * C.er Y X) := by
  by_cases hh : C.σ Y = C.σ X
  · rw [C.er_eq_zero hh, hh]; ring
  · have := cc_pos.ne'; have := sub_ne_zero.2 hh; unfold h; field_simp; ring
lemma abs_h (Y X : ι) : |C.h Y X| = 2 * (C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|)) := by
  unfold h; rw [abs_div, abs_mul cc, abs_of_pos cc_pos,
    abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (C.y_nonneg _ _)) (C.er_nonneg _ _))]; ring

lemma Eu : ∑ i, C.q i * C.u i = 0 := by
  unfold u; simp only [mul_sub, sum_sub_distrib, mul_one]; rw [C.hσ1, C.hq1, sub_self]
lemma Eσ2 : ∑ i, C.q i * C.σ i ^ 2 = 1 + C.mu := by
  have : ∀ i, C.q i * C.σ i ^ 2 = C.q i * C.u i ^ 2 + 2 * (C.q i * C.u i) + C.q i := fun i => by
    unfold u; ring
  simp only [this, sum_add_distrib, ← mul_sum]; rw [C.Eu, C.hq1]; unfold mu; ring
lemma Euσ : ∑ i, C.q i * (C.u i * C.σ i) = C.mu := by
  have : ∀ i, C.q i * (C.u i * C.σ i) = C.q i * C.u i ^ 2 + C.q i * C.u i := fun i => by
    unfold u; ring
  simp only [this, sum_add_distrib]; rw [C.Eu]; unfold mu; ring
/-- `U = 2μ` -/
lemma U_eq : C.U = 2 * C.mu := by
  have : ∀ i j, (C.σ i - C.σ j) ^ 2
      = C.u i ^ 2 + (C.u j ^ 2 + (-2) * (C.u i * C.u j)) := fun i j => by unfold u; ring
  unfold U; simp only [this]
  rw [EE_add, EE_add, EE_mul, EE_prod, C.Eu, EE_left, C.EE_comm fun i j => C.u j ^ 2, EE_left]
  unfold mu; ring
lemma mu_nonneg : 0 ≤ C.mu := sum_nonneg fun i _ => mul_nonneg (C.hq i).le (sq_nonneg _)
lemma U_nonneg : 0 ≤ C.U := by rw [U_eq]; linarith [C.mu_nonneg]
lemma U_le : C.U ≤ 2 * C.mub := by rw [U_eq]; linarith [C.hmub, show C.mu = _ from rfl, show ∑ i, C.q i * (C.σ i - 1) ^ 2 = C.mu from rfl]

lemma re_sum_smul (f : ι → ℝ) : (∑ i, (f i) • C.e i).re = ∑ i, f i * (C.e i).re := by
  simp [Complex.re_sum]
lemma im_sum_smul (f : ι → ℝ) : (∑ i, (f i) • C.e i).im = ∑ i, f i * (C.e i).im := by
  simp [Complex.im_sum]

/-- `∬ f_X g_Y N = c∫f∫g - d₁ (f̂₁·ĝ₁) - ∬ f_X g_Y H` -/
lemma EE_N (f g : ι → ℝ) : C.EE (fun i j => f i * g j * C.N i j)
    = cc * ((∑ i, C.q i * f i) * ∑ j, C.q j * g j)
      - dk 1 * ((∑ i, (C.q i * f i) • C.e i).re * (∑ i, (C.q i * g i) • C.e i).re
        + (∑ i, (C.q i * f i) • C.e i).im * (∑ i, (C.q i * g i) • C.e i).im)
      - C.EE fun i j => f i * g j * C.H i j := by
  have h1 : ∀ i j, f i * g j * C.N i j = cc * (f i * g j)
      + ((-dk 1) * ((f i * (C.e i).re) * (g j * (C.e j).re) + (f i * (C.e i).im) * (g j * (C.e j).im))
      + (-1) * (f i * g j * C.H i j)) := fun i j => by unfold H co; ring
  simp only [h1]
  rw [EE_add, EE_add, EE_mul, EE_mul, EE_mul, EE_add, EE_prod, EE_prod, EE_prod,
    re_sum_smul, re_sum_smul, im_sum_smul, im_sum_smul]
  simp only [mul_assoc]; ring

/-- item (i) without `e`: `∫σP = c - d₁|σ̂₁|² - G` -/
lemma E_σP : ∑ Y, C.q Y * (C.σ Y * C.P Y) = cc - dk 1 * ‖C.s1‖ ^ 2 - C.G := by
  have h1 : ∑ Y, C.q Y * (C.σ Y * C.P Y) = C.EE fun i j => C.σ i * C.σ j * C.N i j := by
    rw [EE_iter]; refine sum_congr rfl fun i _ => ?_
    unfold P; rw [mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_
    rw [C.N_symm]; ring
  rw [h1, EE_N, C.hσ1, norm_sq_eq]; unfold s1 G; ring

/-- item (ii) without `e`: `∫uP = -d₁ (σ̂₁·û₁) - ∬ σ_X u_Y H` -/
lemma E_uP : ∑ Y, C.q Y * (C.u Y * C.P Y)
    = - dk 1 * (C.s1.re * C.u1.re + C.s1.im * C.u1.im)
      - C.EE fun i j => C.σ i * C.u j * C.H i j := by
  have h1 : ∑ Y, C.q Y * (C.u Y * C.P Y) = C.EE fun i j => C.σ i * C.u j * C.N i j := by
    rw [EE_comm, EE_iter]; refine sum_congr rfl fun i _ => ?_
    unfold P; rw [mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_
    ring
  rw [h1, EE_N, C.Eu]; unfold s1 u1; ring

/-- item (iii) without `e` -/
lemma E_etaP : ∑ Y, C.q Y * (C.eta Y * (C.P Y - cc * C.σ Y))
    = C.EE fun Y X => 1 / 2 * (C.h Y X * (C.P Y - C.P X)) - C.y Y X * C.er Y X := by
  have h1 : ∑ Y, C.q Y * (C.eta Y * (C.P Y - cc * C.σ Y))
      = C.EE fun Y X => C.h Y X * (C.P Y - cc * C.σ Y) := by
    rw [EE_iter]; refine sum_congr rfl fun i _ => ?_
    unfold eta; rw [sum_mul]; congr 1; exact sum_congr rfl fun j _ => by ring
  have h2 := C.EE_comm fun Y X => C.h Y X * (C.P Y - cc * C.σ Y)
  have h3 : C.EE (fun Y X => C.h Y X * (C.P Y - cc * C.σ Y))
      = C.EE fun Y X => 1 / 2 * (C.h Y X * (C.P Y - cc * C.σ Y)
          + C.h X Y * (C.P X - cc * C.σ X)) := by
    rw [EE_mul, EE_add, ← h2]; ring
  rw [h1, h3]; unfold EE
  refine sum_congr rfl fun Y _ => sum_congr rfl fun X _ => ?_
  congr 1
  have := C.h_mul Y X
  beta_reduce
  rw [C.h_antisymm X Y]; linear_combination (-1 / 2) * this

/-- The splitting of `J` by the three weights and by ring/outside. -/
theorem J_split : C.J =
    (cc - dk 1 * ‖C.s1‖ ^ 2 - C.G - cc * (1 + C.mu))
    + bet * (- dk 1 * (C.s1.re * C.u1.re + C.s1.im * C.u1.im)
        - (C.EE fun i j => C.σ i * C.u j * C.H i j) - cc * C.mu)
    + (C.EE fun Y X => 1 / 2 * (C.h Y X * (C.P Y - C.P X)) - C.y Y X * C.er Y X)
    + (C.EE fun Y X => C.W Y * C.er Y X)
    + ∑ k, C.qo k * ∑ Y, C.q Y * (C.W Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)) := by
  rw [← C.E_etaP, ← C.E_σP, ← C.Eσ2, ← C.E_uP, ← C.Euσ]
  have h4 : (C.EE fun Y X => C.W Y * C.er Y X) = ∑ Y, C.q Y * (C.W Y * ∑ X, C.q X * C.er X Y) := by
    rw [EE_iter]; refine sum_congr rfl fun i _ => ?_
    congr 1; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [C.er_symm i j]; ring
  have h5 : ∑ k, C.qo k * ∑ Y, C.q Y * (C.W Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2))
      = ∑ Y, C.q Y * (C.W Y * ∑ k, C.qo k * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)) := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h4, h5]
  have site : ∀ Y, C.q Y * (C.W Y * C.del Y) = C.q Y * (C.σ Y * C.P Y)
      - cc * (C.q Y * C.σ Y ^ 2) + bet * (C.q Y * (C.u Y * C.P Y))
      - bet * cc * (C.q Y * (C.u Y * C.σ Y)) + C.q Y * (C.eta Y * (C.P Y - cc * C.σ Y))
      + C.q Y * (C.W Y * ∑ X, C.q X * C.er X Y)
      + C.q Y * (C.W Y * ∑ k, C.qo k * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)) := by
    intro Y
    have hY := (C.σ_pos Y).ne'
    have d1 : C.del Y = C.σ Y * C.P Y - cc * C.σ Y ^ 2 + ∑ X, C.q X * C.er X Y
        + ∑ k, C.qo k * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2) := by
      have a1 : ∑ X, C.q X * ‖C.X X - C.X Y‖ = C.σ Y * C.P Y + ∑ X, C.q X * C.er X Y := by
        unfold P er; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun X _ => by ring
      have a2 : ∑ k, C.qo k * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)
          = ∑ k, C.qo k * ‖C.Xo k - C.X Y‖ - C.Qo * (cc * C.σ Y ^ 2) := by
        unfold Qo; rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun X _ => by ring
      unfold del; rw [a1, a2]; ring
    have d2 : C.W Y * (C.σ Y * C.P Y - cc * C.σ Y ^ 2)
        = C.σ Y * C.P Y - cc * C.σ Y ^ 2 + (bet * C.u Y + C.eta Y) * (C.P Y - cc * C.σ Y) := by
      unfold W; field_simp; ring
    rw [d1, mul_add (C.W Y), mul_add (C.W Y), d2]; ring
  unfold J
  rw [sum_congr rfl fun Y _ => site Y]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; ring

end Cfg
end Hub

#print axioms Hub.Cfg.J_split
