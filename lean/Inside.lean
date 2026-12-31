/-
Inside.lean: Lemma lem:weights for a configuration, eq:Pdiff, eq:p1, eq:harm, the last term of
item (ii) and the integrated pair inequality (Section 7.2).
-/
import Ring

open Finset
set_option linter.unusedVariables false

namespace Hub
namespace Cfg
variable {ι κ : Type} [Fintype ι] [Fintype κ] (C : Cfg ι κ)

/-! ### Lemma lem:weights -/
lemma yb_nonneg (i j : ι) : 0 ≤ C.yb i j := by
  unfold yb; nlinarith [C.N_le i j, kap_pos, two_kap_lt]
lemma y0_pos : 0 < y0 := by unfold y0 ebar; norm_num
lemma yb_le (i j : ι) : C.yb i j ≤ y0 := by
  unfold yb; nlinarith [C.N_nonneg i j, kap_pos]
lemma Th_pos : 0 < C.Th := by
  unfold Th; have := C.us0; have := cc_pos; positivity
lemma ph_nonneg {v : ℝ} (hv : 0 ≤ v) (i j : ι) : 0 ≤ C.ph v i j :=
  psi_nonneg (by have := C.hs_pos; positivity)
lemma ph_le_one {v : ℝ} (hv : 0 ≤ v) (i j : ι) : C.ph v i j ≤ 1 :=
  psi_le_one (by have := C.hs_pos; positivity)
lemma ph_mono {v w : ℝ} (hv : 0 ≤ v) (h : v ≤ w) (i j : ι) : C.ph v i j ≤ C.ph w i j :=
  psi_mono (by have := C.hs_pos; positivity)
    (mul_le_mul_of_nonneg_left h (by have := C.hs_pos; positivity))
lemma ph_subadd {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (i j : ι) :
    C.ph (v + w) i j ≤ C.ph v i j + C.ph w i j := by
  have := C.hs_pos
  unfold ph; rw [mul_add]; exact psi_subadd (by positivity) (by positivity)
lemma Delta_le (i j : ι) : |C.σ i - C.σ j| ≤ |C.u i| + |C.u j| := by
  rw [show C.σ i - C.σ j = C.u i - C.u j by unfold u; ring]; exact abs_sub _ _
lemma Delta_le' (i j : ι) : |C.σ i - C.σ j| ≤ 2 * C.us := by
  have h1 : |C.u i| ≤ C.us := C.hu i
  have h2 : |C.u j| ≤ C.us := C.hu j
  linarith [C.Delta_le i j]
lemma eps_nonneg (Y : ι) : 0 ≤ C.eps Y := by
  unfold eps
  have h1 : 0 ≤ ∑ X, C.q X * (C.yb Y X * (C.ph |C.u Y| Y X + C.ph |C.u X| Y X)) :=
    sum_nonneg fun X _ => mul_nonneg (C.hq X).le (mul_nonneg (C.yb_nonneg _ _)
      (add_nonneg (C.ph_nonneg (abs_nonneg _) _ _) (C.ph_nonneg (abs_nonneg _) _ _)))
  have := C.hs_pos; have := C.Th_pos
  have hb : 0 < bet := by unfold bet; norm_num
  positivity
lemma eP_nonneg (i j : ι) : 0 ≤ C.eP i j := by
  unfold eP; linarith [C.eps_nonneg i, C.eps_nonneg j]

variable (heps : ∀ Y, C.eps Y ≤ ebar)
include heps

lemma y_le_yb (i j : ι) : C.y i j ≤ C.yb i j := by
  apply max_le (C.yb_nonneg i j)
  have h1 := heps i; have h2 := heps j
  unfold yb y0 eP; linarith

/-- Lemma lem:weights, first claim -/
theorem abs_h_le (Y X : ι) : |C.h Y X| ≤ C.Th * (C.yb Y X * C.ph |C.σ Y - C.σ X| Y X) := by
  have hp := C.ph_nonneg (abs_nonneg (C.σ Y - C.σ X)) Y X
  have hyb := C.yb_nonneg Y X
  rcases eq_or_ne (C.σ Y) (C.σ X) with hh | hh
  · have : C.h Y X = 0 := by unfold h; rw [hh, sub_self, mul_zero, div_zero]
    rw [this, abs_zero]; exact mul_nonneg C.Th_pos.le (mul_nonneg hyb hp)
  have hd : 0 < |C.σ Y - C.σ X| := abs_pos.2 (sub_ne_zero.2 hh)
  have hc := cc_pos
  have e1 : C.er Y X ≤ |C.σ Y ^ 2 - C.σ X ^ 2| * C.ph |C.σ Y - C.σ X| Y X :=
    e_le_psi (C.N_nonneg Y X) (norm_nonneg _) C.us1 (C.hu Y) (C.hu X) (C.X_sq Y X)
  have e2 : |C.σ Y ^ 2 - C.σ X ^ 2| ≤ |C.σ Y - C.σ X| * (2 * (1 + C.us)) := by
    rw [show C.σ Y ^ 2 - C.σ X ^ 2 = (C.σ Y - C.σ X) * (C.σ Y + C.σ X) by ring, abs_mul,
      abs_of_pos (a := C.σ Y + C.σ X) (by linarith [C.σ_pos Y, C.σ_pos X])]
    exact mul_le_mul_of_nonneg_left (by linarith [C.σ_le Y, C.σ_le X]) hd.le
  set D := |C.σ Y - C.σ X|
  set p := C.ph D Y X
  have e3 : C.y Y X * C.er Y X ≤ C.yb Y X * (D * (2 * (1 + C.us)) * p) :=
    mul_le_mul (C.y_le_yb heps Y X) (e1.trans (mul_le_mul_of_nonneg_right e2 hp))
      (C.er_nonneg _ _) hyb
  rw [abs_h, ← le_div_iff₀' two_pos, div_le_iff₀ (by positivity)]
  refine e3.trans (le_of_eq ?_)
  unfold Th; field_simp; ring

/-- Lemma lem:weights, second claim -/
theorem weight_le (Y : ι) : |(bet * C.u Y + C.eta Y) / C.σ Y| ≤ C.eps Y := by
  have hb : 0 < bet := by unfold bet; norm_num
  have h1 : |C.eta Y| ≤ C.Th * ∑ X, C.q X * (C.yb Y X * (C.ph |C.u Y| Y X + C.ph |C.u X| Y X)) := by
    unfold eta; refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]; refine sum_le_sum fun X _ => ?_
    rw [abs_mul, abs_of_pos (C.hq X)]
    have h2 := C.abs_h_le heps Y X
    have h3 : C.ph |C.σ Y - C.σ X| Y X ≤ C.ph |C.u Y| Y X + C.ph |C.u X| Y X :=
      (C.ph_mono (abs_nonneg _) (C.Delta_le Y X) Y X).trans
        (C.ph_subadd (abs_nonneg _) (abs_nonneg _) Y X)
    have h4 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 (C.yb_nonneg Y X)) C.Th_pos.le
    calc C.q X * |C.h Y X| ≤ C.q X * _ := mul_le_mul_of_nonneg_left (h2.trans h4) (C.hq X).le
      _ = _ := by ring
  rw [abs_div, abs_of_pos (C.σ_pos Y), div_eq_mul_one_div, mul_comm]
  unfold eps
  apply mul_le_mul (C.inv_σ_le Y) _ (abs_nonneg _) C.hs_pos.le
  refine (abs_add _ _).trans (add_le_add ?_ h1)
  rw [abs_mul, abs_of_pos hb]

/-- Lemma lem:weights, last claim -/
theorem W_pos (Y : ι) : 0 < C.W Y := by
  have h1 := (abs_le.1 (C.weight_le heps Y)).1
  have h2 := heps Y
  unfold ebar at h2; unfold W; linarith

omit heps

/-! ### eq:Pdiff -/
/-- eq:Pdiff, from positive semidefiniteness of `H` -/
theorem Pdiff (hH : PSD C.H) (Y X : ι) : |C.P Y - C.P X|
    ≤ dk 1 * ‖C.s1‖ * C.N Y X + √(C.G * (2 * C.N Y X - dk 1 * C.N Y X ^ 2)) := by
  have e1 : C.P Y - C.P X = -(dk 1 * (C.s1.re * (C.e Y - C.e X).re + C.s1.im * (C.e Y - C.e X).im))
      - ∑ Z, (C.q Z * C.σ Z) * (C.H Z Y - C.H Z X) := by
    unfold s1; rw [re_sum_smul, im_sum_smul]
    unfold P; simp only [Complex.sub_re, Complex.sub_im, sum_mul, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun Z _ => ?_
    unfold H co; ring
  have e2 := hH.cs_diff C.H_symm (fun Z => C.q Z * C.σ Z) Y X
  have e3 : Qf C.H (fun Z => C.q Z * C.σ Z) (fun Z => C.q Z * C.σ Z) = C.G := by
    unfold Qf G EE
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hself : ∀ i, C.H i i = cc - dk 1 := fun i => by
    have h1 := norm_sq_eq (C.e i); rw [C.he] at h1
    have : C.N i i = 0 := by unfold N; rw [sub_self, norm_zero]
    unfold H co; rw [this]; linear_combination dk 1 * h1
  have e4 : C.H Y Y - 2 * C.H Y X + C.H X X = 2 * C.N Y X - dk 1 * C.N Y X ^ 2 := by
    rw [hself, hself, C.N_sq]; unfold H; ring
  rw [e3, e4] at e2
  have e5 := Real.abs_le_sqrt e2
  have e6 := dot_le C.s1 (C.e Y - C.e X)
  have hd := d1_pos
  rw [e1]
  refine (abs_sub _ _).trans (add_le_add ?_ e5)
  rw [abs_neg, abs_mul, abs_of_pos hd, mul_assoc]
  exact mul_le_mul_of_nonneg_left e6 hd.le

/-! ### the first harmonic: eq:p1, eq:harm -/
lemma norm_sum_le_mass (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : ‖∑ i, f i • C.e i‖ ≤ ∑ i, f i := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [norm_smul, C.he, mul_one, Real.norm_of_nonneg (hf i)]

/-- eq:p1: `σ̂₁ = -(û₁ + w)` with `|w| ≤ q(O) + U/2` -/
theorem s1_eq : ∃ w : ℂ, C.s1 = -(C.u1 + w) ∧ ‖w‖ ≤ C.Qo + C.U / 2 := by
  refine ⟨∑ k, C.qo k • C.Xo k + ∑ i, (C.q i * C.u i ^ 2) • C.e i, ?_, ?_⟩
  · have h1 : ∑ i, C.q i • ((C.σ i ^ 2 : ℝ) • C.e i)
        = C.s1 + C.u1 + ∑ i, (C.q i * C.u i ^ 2) • C.e i := by
      unfold s1 u1; rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul, ← add_smul]; congr 1; unfold u; ring
    have h2 := C.hub
    rw [h1] at h2; linear_combination h2
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · unfold Qo; refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (C.hqo k).le]
      have := (C.hso k).trans C.hso1.le
      nlinarith [C.hqo k]
    · refine (C.norm_sum_le_mass _ fun i => mul_nonneg (C.hq i).le (sq_nonneg _)).trans ?_
      rw [U_eq]; unfold mu; linarith

/-- `|û₁|² ≤ (U/4)(1+|q₂|)` -/
theorem u1_sq_le : ‖C.u1‖ ^ 2 ≤ C.U / 4 * (1 + ‖C.q2‖) := by
  set w := C.u1 with hw
  have h1 : ‖w‖ ^ 2 = ∑ i, C.q i * (C.u i * (w.re * (C.e i).re + w.im * (C.e i).im)) := by
    have hr : w.re = ∑ i, C.q i * C.u i * (C.e i).re := by rw [hw]; exact C.re_sum_smul _
    have hi : w.im = ∑ i, C.q i * C.u i * (C.e i).im := by rw [hw]; exact C.im_sum_smul _
    calc ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [norm_sq_eq]; ring
      _ = w.re * (∑ i, C.q i * C.u i * (C.e i).re) + w.im * ∑ i, C.q i * C.u i * (C.e i).im := by
        rw [← hr, ← hi]
      _ = _ := by rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have h2 := C.E_cs C.u (fun i => w.re * (C.e i).re + w.im * (C.e i).im)
  rw [← h1] at h2
  have h3 : ∑ i, C.q i * (w.re * (C.e i).re + w.im * (C.e i).im) ^ 2
      = (‖w‖ ^ 2 + ((w ^ 2).re * C.q2.re + (w ^ 2).im * C.q2.im)) / 2 := by
    have a1 : C.q2.re = ∑ i, C.q i * (C.e i ^ 2).re := by simp [q2, Complex.re_sum]
    have a2 : C.q2.im = ∑ i, C.q i * (C.e i ^ 2).im := by simp [q2, Complex.im_sum]
    have a3 : ‖w‖ ^ 2 = ∑ i, C.q i * ‖w‖ ^ 2 := by rw [← sum_mul, C.hq1, one_mul]
    rw [a1, a2, a3, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have h1 := norm_sq_eq (C.e i); rw [C.he] at h1
    rw [norm_sq_eq w]; simp only [sq, Complex.mul_re, Complex.mul_im]
    linear_combination (-(C.q i) * (w.re ^ 2 + w.im ^ 2) / 2) * h1
  have h4 : (w ^ 2).re * C.q2.re + (w ^ 2).im * C.q2.im ≤ ‖w‖ ^ 2 * ‖C.q2‖ := by
    rw [← norm_pow]; exact (le_abs_self _).trans (dot_le _ _)
  have h5 : (‖w‖ ^ 2) ^ 2 ≤ C.mu * ((‖w‖ ^ 2 + ‖w‖ ^ 2 * ‖C.q2‖) / 2) := by
    rw [h3] at h2; refine h2.trans (mul_le_mul_of_nonneg_left (by linarith) C.mu_nonneg)
  rw [U_eq]
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0]; have := C.mu_nonneg; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc _ = (‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h5
      _ = _ := by ring

/-- eq:harm, with `|ζ|` replaced by `q(O)` as in item (viii) -/
theorem harm : - (bet * dk 1 * (C.s1.re * C.u1.re + C.s1.im * C.u1.im)) - dk 1 * ‖C.s1‖ ^ 2
    ≤ (bet - 1) * dk 1 * ‖C.u1‖ ^ 2 + (bet + 2) * dk 1 * ‖C.u1‖ * (C.Qo + C.U / 2) := by
  obtain ⟨w, h1, h2⟩ := C.s1_eq
  have hd := d1_pos
  have h3 := (abs_le.1 (dot_le w C.u1))
  have h4 : ‖w‖ * ‖C.u1‖ ≤ (C.Qo + C.U / 2) * ‖C.u1‖ :=
    mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h5 : 0 ≤ ‖w‖ * ‖C.u1‖ := by positivity
  have e1 : - (bet * (C.s1.re * C.u1.re + C.s1.im * C.u1.im)) - ‖C.s1‖ ^ 2
      = (bet - 1) * ‖C.u1‖ ^ 2 + (bet - 2) * (w.re * C.u1.re + w.im * C.u1.im) - ‖w‖ ^ 2 := by
    rw [h1, norm_sq_eq, norm_sq_eq, norm_sq_eq]
    simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]; ring
  have hb : bet = 5.4 := rfl
  have e2 : - (bet * (C.s1.re * C.u1.re + C.s1.im * C.u1.im)) - ‖C.s1‖ ^ 2
      ≤ (bet - 1) * ‖C.u1‖ ^ 2 + (bet + 2) * ‖C.u1‖ * (C.Qo + C.U / 2) := by
    rw [e1, hb]; nlinarith [sq_nonneg ‖w‖]
  have := mul_le_mul_of_nonneg_left e2 hd.le
  linarith

/-! ### last term of item (ii) -/
/-- `β |∬ u_Y σ_X H| ≤ a G + β²Λ/(8a) U` -/
theorem lambda_term (hH : PSD C.H) {Λ : ℝ}
    (hΛ : ∀ v : ι → ℝ, C.EE (fun i j => v i * v j * C.H i j) ≤ Λ * ∑ i, C.q i * v i ^ 2) :
    |bet * C.EE fun i j => C.σ i * C.u j * C.H i j| ≤ aa * C.G + bet ^ 2 * Λ / (8 * aa) * C.U := by
  have conv : ∀ f g : ι → ℝ, Qf C.H (fun i => C.q i * f i) (fun i => C.q i * g i)
      = C.EE fun i j => f i * g j * C.H i j := fun f g => by
    unfold Qf EE; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h1 := hH.cs C.H_symm (fun i => C.q i * C.σ i) (fun i => C.q i * C.u i)
  rw [conv, conv, conv] at h1
  have hG : 0 ≤ C.G := by have := hH (fun i => C.q i * C.σ i); rwa [conv] at this
  have hu0 := hH (fun i => C.q i * C.u i)
  rw [conv] at hu0
  have h2 : (C.EE fun i j => C.u i * C.u j * C.H i j) ≤ Λ * C.mu := hΛ C.u
  have h3 : (C.EE fun i j => C.σ i * C.u j * C.H i j) ^ 2 ≤ C.G * (Λ * C.mu) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hG)
  have h4 : 0 ≤ Λ * C.mu := hu0.trans h2
  rw [U_eq]
  set T := C.EE fun i j => C.σ i * C.u j * C.H i j
  have ha : aa = 0.373 := rfl
  have hb : bet = 5.4 := rfl
  rw [ha, hb]
  apply abs_le_of_sq_le_sq _ (by
    rw [show (5.4:ℝ) ^ 2 * Λ / (8 * 0.373) * (2 * C.mu) = 5.4 ^ 2 / (4 * 0.373) * (Λ * C.mu) by ring]
    positivity)
  rw [show (5.4:ℝ) ^ 2 * Λ / (8 * 0.373) * (2 * C.mu) = 5.4 ^ 2 / (4 * 0.373) * (Λ * C.mu) by ring]
  set M := Λ * C.mu
  nlinarith [sq_nonneg (0.373 * C.G - 5.4 ^ 2 / (4 * 0.373) * M)]

/-! ### item (iii), item (iv) and the pair inequality, integrated -/
lemma z0_pos : 0 < C.z0 := by linarith [C.z0_ge]

lemma y_er_N (Y X : ι) : C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|) * C.N Y X
    ≤ 2 * C.z0 / cc * (C.y Y X * |C.σ Y - C.σ X|) := by
  have hc := cc_pos
  rcases eq_or_ne (C.σ Y) (C.σ X) with hh | hh
  · rw [C.er_eq_zero hh, hh]; simp
  have hd : 0 < |C.σ Y - C.σ X| := abs_pos.2 (sub_ne_zero.2 hh)
  have h1 := C.er_mul_N Y X
  rw [← sq_abs] at h1
  set D := |C.σ Y - C.σ X|
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc C.y Y X * C.er Y X * C.N Y X = C.y Y X * (C.er Y X * C.N Y X) := by ring
    _ ≤ C.y Y X * (2 * C.z0 * D ^ 2) := mul_le_mul_of_nonneg_left h1 (C.y_nonneg _ _)
    _ = _ := by field_simp; ring

lemma pair_all (hG : 0 ≤ C.G) (Y X : ι) :
    (1 + C.eP Y X - C.y Y X) * C.er Y X + C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|)
        * √(C.G * (2 * C.N Y X - dk 1 * C.N Y X ^ 2))
      ≤ C.z0 * (kap * (C.σ Y - C.σ X) ^ 2 + C.y Y X * (2 - dk 1 * C.N Y X) / cc ^ 2 * C.G) := by
  have hy : C.y Y X = max 0 (2 * (1 + C.eP Y X) - kap * C.N Y X) := rfl
  rcases (C.N_nonneg Y X).eq_or_lt with h0 | h0
  · rw [← h0] at hy ⊢
    exact pairineq_zero C.z0_pos.le (C.er_nonneg _ _) (C.eP_nonneg _ _) hy hG kap_pos.le
  · exact pairineq cc_pos h0 (C.N_le _ _) C.z0_pos.le (C.er_nonneg _ _) (C.er_mul_N _ _) hy hG
      d1_pos.le (by linarith [d1_lt]) kap_pos.le

lemma EE_y_Delta : (C.EE fun Y X => C.y Y X * |C.σ Y - C.σ X|) ≤ C.Ups * √C.U := by
  have h := C.EE_cs C.y (fun Y X => |C.σ Y - C.σ X|)
  simp only [sq_abs] at h
  refine (le_abs_self _).trans ((Real.abs_le_sqrt h).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (C.EE_nonneg fun i j => sq_nonneg _)]; rfl

lemma G_nonneg (hH : PSD C.H) : 0 ≤ C.G := by
  have := hH (fun i => C.q i * C.σ i)
  convert this using 1; unfold G EE Qf
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- All terms with `h` and `e` inside the ring -/
theorem inside_e (heps : ∀ Y, C.eps Y ≤ ebar) (hH : PSD C.H) :
    (C.EE fun Y X => 1 / 2 * (C.h Y X * (C.P Y - C.P X)) - C.y Y X * C.er Y X)
      + (C.EE fun Y X => C.W Y * C.er Y X)
    ≤ 2 * C.z0 * dk 1 / cc * ‖C.s1‖ * (C.Ups * √C.U) + C.z0 * kap * C.U + C.z0 * C.Psi * C.G := by
  have hc := cc_pos; have hz := C.z0_pos; have hd := d1_pos
  have h1 : (C.EE fun Y X => C.W Y * C.er Y X) ≤ C.EE fun Y X => (1 + C.eP Y X) * C.er Y X := by
    have a1 : (C.EE fun Y X => C.W Y * C.er Y X) ≤ C.EE fun Y X => (1 + C.eps Y) * C.er Y X := by
      refine C.EE_mono fun Y X => mul_le_mul_of_nonneg_right ?_ (C.er_nonneg _ _)
      unfold W; linarith [(abs_le.1 (C.weight_le heps Y)).2]
    have a2 : (C.EE fun Y X => (1 + C.eP Y X) * C.er Y X)
        = C.EE fun Y X => 1 / 2 * ((1 + C.eps Y) * C.er Y X + (1 + C.eps X) * C.er X Y) := by
      congr 1; funext Y X; rw [C.er_symm X Y]; unfold eP; ring
    rw [a2, EE_mul, EE_add, ← C.EE_comm fun Y X => (1 + C.eps Y) * C.er Y X]; linarith
  have h2 : ∀ Y X, (1 / 2 * (C.h Y X * (C.P Y - C.P X)) - C.y Y X * C.er Y X)
      + (1 + C.eP Y X) * C.er Y X
      ≤ 2 * C.z0 * dk 1 / cc * ‖C.s1‖ * (C.y Y X * |C.σ Y - C.σ X|)
        + (C.z0 * kap * (C.σ Y - C.σ X) ^ 2
          + C.z0 * (1 / cc ^ 2) * C.G * (C.y Y X * (2 - dk 1 * C.N Y X))) := by
    intro Y X
    have b1 := C.pair_all (C.G_nonneg hH) Y X
    have b2 := C.Pdiff hH Y X
    have b3 := C.y_er_N Y X
    have b4 : 1 / 2 * (C.h Y X * (C.P Y - C.P X)) ≤ C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|)
        * (dk 1 * ‖C.s1‖ * C.N Y X + √(C.G * (2 * C.N Y X - dk 1 * C.N Y X ^ 2))) := by
      have c1 := le_abs_self (C.h Y X * (C.P Y - C.P X))
      rw [abs_mul, C.abs_h] at c1
      have c2 : 0 ≤ C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|) := by
        have := C.y_nonneg Y X; have := C.er_nonneg Y X; positivity
      have c3 := mul_le_mul_of_nonneg_left b2 c2
      linarith
    have b5 := mul_le_mul_of_nonneg_left b3 (mul_nonneg hd.le (norm_nonneg C.s1))
    set R := √(C.G * (2 * C.N Y X - dk 1 * C.N Y X ^ 2))
    set Z := C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|)
    have e1 : dk 1 * ‖C.s1‖ * (2 * C.z0 / cc * (C.y Y X * |C.σ Y - C.σ X|))
        = 2 * C.z0 * dk 1 / cc * ‖C.s1‖ * (C.y Y X * |C.σ Y - C.σ X|) := by ring
    have e2 : C.z0 * (kap * (C.σ Y - C.σ X) ^ 2 + C.y Y X * (2 - dk 1 * C.N Y X) / cc ^ 2 * C.G)
        = C.z0 * kap * (C.σ Y - C.σ X) ^ 2
          + C.z0 * (1 / cc ^ 2) * C.G * (C.y Y X * (2 - dk 1 * C.N Y X)) := by ring
    rw [e1] at b5; rw [e2] at b1
    linarith
  have h3 := C.EE_mono h2
  rw [EE_add, EE_add, EE_add, EE_mul, EE_mul, EE_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left C.EE_y_Delta
    (show 0 ≤ 2 * C.z0 * dk 1 / cc * ‖C.s1‖ by positivity)
  have h5 : C.z0 * C.Psi * C.G
      = C.z0 * (1 / cc ^ 2) * C.G * C.EE fun Y X => C.y Y X * (2 - dk 1 * C.N Y X) := by
    unfold Psi; ring
  have h6 : C.U = C.EE fun Y X => (C.σ Y - C.σ X) ^ 2 := rfl
  rw [h5]; rw [← h6] at h3; linarith

end Cfg
end Hub

#print axioms Hub.Cfg.weight_le
#print axioms Hub.Cfg.Pdiff
#print axioms Hub.Cfg.harm
#print axioms Hub.Cfg.lambda_term
#print axioms Hub.Cfg.inside_e
