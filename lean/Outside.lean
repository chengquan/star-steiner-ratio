/-
Outside.lean: terms with sites outside the ring (Section 7.3, items (v) to (viii)) and the final
bound  J ≤ c_G G + c_U U + c_O q(O)  with eq:cG and eq:cU.
-/
import Inside

open Finset
set_option linter.unusedVariables false

namespace Hub
namespace Cfg
variable {ι κ : Type} [Fintype ι] [Fintype κ] (C : Cfg ι κ)

/-- `C₁` of item (vii) -/
noncomputable def C1 : ℝ := 2 * (1 + C.us) * C.hs + (C.so + (1 + C.us) ^ 2) * C.hs ^ 2 + cc
/-- `∬ ȳ φ(2u_*)`, the double mean in item (vii) -/
noncomputable def K7 : ℝ := C.EE fun i j => C.yb i j * C.ph (2 * C.us) i j
/-- bound of item (v) without the main part; `r5` stands for `(r_N + cω)/(1-ω)` -/
noncomputable def l5 (r5 : ℝ) : ℝ := r5 + 2 * √C.mub + C.mub
noncomputable def l6 : ℝ := bet * cc * (1 + C.us) * √C.mub
noncomputable def l7 : ℝ :=
  √(2 * C.mub) * (2 * C.z0 * (1 + C.us) / cc * C.Ups + C.Th * C.C1 / 2 * √(y0 * C.K7))
noncomputable def l8 : ℝ :=
  √(2 * C.mub) * (1 / 2 * (bet + 2) * dk 1 * √(1 + ‖C.q2‖) + 2 * C.z0 * dk 1 / cc * C.Ups)

lemma mub_nonneg : 0 ≤ C.mub := C.mu_nonneg.trans C.hmub
lemma sqrtU_le : √C.U ≤ √(2 * C.mub) := Real.sqrt_le_sqrt C.U_le
lemma bet_pos : 0 < bet := by unfold bet; norm_num

/-- `∫|u| dq ≤ √μ̄` -/
lemma E_abs_u : ∑ i, C.q i * |C.u i| ≤ √C.mub := by
  have h := C.E_cs (fun i => |C.u i|) (fun _ => 1)
  simp only [mul_one, one_pow, sq_abs, C.hq1] at h
  exact (le_abs_self _).trans ((Real.abs_le_sqrt h).trans (Real.sqrt_le_sqrt C.hmub))

lemma norm_X (Y : ι) : ‖C.X Y‖ = C.σ Y ^ 2 := by
  unfold X; rw [norm_smul, C.he, mul_one, Real.norm_of_nonneg (sq_nonneg _)]

/-- item (v): weight `1` -/
theorem out5 (k : κ) {Es r5 : ℝ} (h5 : ∑ Y, C.q Y * ‖C.Xo k - C.e Y‖ ≤ Es + r5) :
    ∑ Y, C.q Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2) ≤ -(cc - Es) + C.l5 r5 := by
  have h1 : ∀ Y, C.q Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)
      ≤ C.q Y * ‖C.Xo k - C.e Y‖ + 2 * (C.q Y * |C.u Y|) + C.q Y * C.u Y ^ 2
        - cc * (C.q Y * C.σ Y ^ 2) := by
    intro Y
    have a1 : ‖C.e Y - C.X Y‖ ≤ 2 * |C.u Y| + C.u Y ^ 2 := by
      have : C.e Y - C.X Y = (1 - C.σ Y ^ 2 : ℝ) • C.e Y := by unfold X; rw [sub_smul, one_smul]
      rw [this, norm_smul, C.he, mul_one, Real.norm_eq_abs,
        show 1 - C.σ Y ^ 2 = -(2 * C.u Y + C.u Y ^ 2) by unfold u; ring, abs_neg]
      refine (abs_add _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg (C.u Y))]
    have a2 := norm_sub_le_norm_sub_add_norm_sub (C.Xo k) (C.e Y) (C.X Y)
    have := mul_le_mul_of_nonneg_left (a2.trans (add_le_add_left a1 _)) (C.hq Y).le
    linarith
  have h2 := sum_le_sum fun Y (_ : Y ∈ univ) => h1 Y
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h2
  rw [C.Eσ2] at h2
  have h3 := C.E_abs_u
  have h4 : ∑ i, C.q i * C.u i ^ 2 ≤ C.mub := C.hmub
  have h6 := mul_nonneg cc_pos.le C.mu_nonneg
  unfold l5; linarith

/-- `v(Y) = |X - Y|/σ_Y - c σ_Y` -/
noncomputable def vv (k : κ) (Y : ι) : ℝ := ‖C.Xo k - C.X Y‖ / C.σ Y - cc * C.σ Y

/-- item (vi): weight `βu/σ` -/
theorem out6 (k : κ) : bet * ∑ Y, C.q Y * (C.u Y * C.vv k Y) ≤ C.l6 := by
  have hc := cc_pos; have hc1 := cc_gt
  have hu := C.us0
  have h1 : ∀ Y, |C.vv k Y| ≤ cc * (1 + C.us) := by
    intro Y
    have hY := C.σ_pos Y
    have h0 : 0 ≤ ‖C.Xo k - C.X Y‖ / C.σ Y := by positivity
    have h2 : ‖C.Xo k - C.X Y‖ / C.σ Y ≤ 1 / C.σ Y + C.σ Y := by
      have := norm_sub_le (C.Xo k) (C.X Y)
      rw [norm_X] at this
      rw [div_le_iff₀ hY]
      have h3 : (1 / C.σ Y + C.σ Y) * C.σ Y = 1 + C.σ Y ^ 2 := by field_simp; ring
      rw [h3]; linarith [C.hso k, C.hso1]
    have h4 : C.hs ≤ 1.0109 := by
      unfold hs; rw [div_le_iff₀ (by linarith [C.us1])]; linarith [C.hus]
    have h5 := C.inv_σ_le Y
    have h6 := mul_le_mul_of_nonneg_left (C.σ_le Y) hc.le
    unfold vv; rw [abs_le]; constructor
    · linarith
    · nlinarith
  have h2 : ∑ Y, C.q Y * (C.u Y * C.vv k Y) ≤ cc * (1 + C.us) * ∑ Y, C.q Y * |C.u Y| := by
    rw [mul_sum]; refine sum_le_sum fun Y _ => ?_
    have a1 : C.u Y * C.vv k Y ≤ |C.u Y| * (cc * (1 + C.us)) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 Y) (abs_nonneg _))
    have := mul_le_mul_of_nonneg_left a1 (C.hq Y).le
    linarith
  have h3 := mul_le_mul_of_nonneg_left C.E_abs_u (show 0 ≤ cc * (1 + C.us) by positivity)
  have := mul_le_mul_of_nonneg_left (h2.trans h3) bet_pos.le
  unfold l6; linarith

lemma vv_diff (k : κ) (Y X : ι) :
    |C.vv k Y - C.vv k X| ≤ (1 + C.us) * C.N Y X + C.C1 * |C.σ Y - C.σ X| := by
  have hc := cc_pos; have hu := C.us0; have hh := C.hs_pos
  have hY := C.σ_pos Y; have hX := C.σ_pos X
  have iY := C.inv_σ_le Y; have iX := C.inv_σ_le X
  have hN := C.N_nonneg Y X
  set D := |C.σ Y - C.σ X| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have e0 : C.vv k Y - C.vv k X = (‖C.Xo k - C.X Y‖ - ‖C.Xo k - C.X X‖) * (1 / C.σ Y)
      + ‖C.Xo k - C.X X‖ * (1 / C.σ Y - 1 / C.σ X) - cc * (C.σ Y - C.σ X) := by unfold vv; ring
  have e1 : |‖C.Xo k - C.X Y‖ - ‖C.Xo k - C.X X‖| ≤ D * (2 * (1 + C.us)) + C.σ Y * C.σ X * C.N Y X := by
    have a1 := abs_norm_sub_norm_le (C.Xo k - C.X Y) (C.Xo k - C.X X)
    rw [sub_sub_sub_cancel_left, norm_sub_rev (C.X X)] at a1
    have a2 := e_le_D (C.σ_pos Y) (C.σ_pos X) hN (C.X_sq Y X)
    have a3 : |C.σ Y ^ 2 - C.σ X ^ 2| ≤ D * (2 * (1 + C.us)) := by
      rw [show C.σ Y ^ 2 - C.σ X ^ 2 = (C.σ Y - C.σ X) * (C.σ Y + C.σ X) by ring, abs_mul,
        abs_of_pos (a := C.σ Y + C.σ X) (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith [C.σ_le Y, C.σ_le X]) hD0
    linarith
  have p1 : |(‖C.Xo k - C.X Y‖ - ‖C.Xo k - C.X X‖) * (1 / C.σ Y)|
      ≤ D * (2 * (1 + C.us)) * C.hs + (1 + C.us) * C.N Y X := by
    have i0 : 0 ≤ 1 / C.σ Y := by positivity
    rw [abs_mul, abs_of_nonneg i0]
    refine (mul_le_mul_of_nonneg_right e1 i0).trans ?_
    have b1 : D * (2 * (1 + C.us)) * (1 / C.σ Y) ≤ D * (2 * (1 + C.us)) * C.hs :=
      mul_le_mul_of_nonneg_left iY (by positivity)
    have b2 : C.σ Y * C.σ X * C.N Y X * (1 / C.σ Y) = C.σ X * C.N Y X := by field_simp; ring
    have b3 := mul_le_mul_of_nonneg_right (C.σ_le X) hN
    rw [add_mul, b2]; linarith
  have p2 : |‖C.Xo k - C.X X‖ * (1 / C.σ Y - 1 / C.σ X)|
      ≤ (C.so + (1 + C.us) ^ 2) * C.hs ^ 2 * D := by
    have b1 : ‖C.Xo k - C.X X‖ ≤ C.so + (1 + C.us) ^ 2 := by
      have a1 := norm_sub_le (C.Xo k) (C.X X); rw [norm_X] at a1
      have a2 := pow_le_pow_left₀ hX.le (C.σ_le X) 2
      linarith [C.hso k]
    have b2 : |1 / C.σ Y - 1 / C.σ X| = D * ((1 / C.σ Y) * (1 / C.σ X)) := by
      rw [show 1 / C.σ Y - 1 / C.σ X = -(C.σ Y - C.σ X) * ((1 / C.σ Y) * (1 / C.σ X)) by
        field_simp, abs_mul, abs_neg, abs_of_pos (a := (1 / C.σ Y) * (1 / C.σ X)) (by positivity)]
    have b3 : (1 / C.σ Y) * (1 / C.σ X) ≤ C.hs * C.hs :=
      mul_le_mul iY iX (by positivity) hh.le
    rw [abs_mul, abs_norm, b2]
    calc _ ≤ (C.so + (1 + C.us) ^ 2) * (D * (C.hs * C.hs)) :=
          mul_le_mul b1 (mul_le_mul_of_nonneg_left b3 hD0) (by positivity)
            ((norm_nonneg _).trans b1)
      _ = _ := by ring
  have p3 : |cc * (C.σ Y - C.σ X)| = cc * D := by rw [abs_mul, abs_of_pos hc]
  rw [e0]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add _ _).trans (add_le_add p1 p2)) p3.le).trans
    (le_of_eq ?_))
  unfold C1; ring

lemma C1_nonneg (k : κ) : 0 ≤ C.C1 := by
  have := C.us0; have := C.hs_pos; have := cc_pos
  have h : 0 ≤ C.so := (norm_nonneg _).trans (C.hso k)
  unfold C1; positivity

/-- item (vii): weight `η/σ` -/
theorem out7 (heps : ∀ Y, C.eps Y ≤ ebar) (k : κ) : ∑ Y, C.q Y * (C.eta Y * C.vv k Y) ≤ C.l7 := by
  have hc := cc_pos; have hu := C.us0; have hz := C.z0_pos; have hT := C.Th_pos
  have hC1 := C.C1_nonneg k
  have h1 : ∑ Y, C.q Y * (C.eta Y * C.vv k Y) = C.EE fun Y X => C.h Y X * C.vv k Y := by
    rw [EE_iter]; refine sum_congr rfl fun i _ => ?_
    unfold eta; rw [sum_mul]; congr 1; exact sum_congr rfl fun j _ => by ring
  have h2 := C.EE_comm fun Y X => C.h Y X * C.vv k Y
  have h3 : (C.EE fun Y X => C.h Y X * C.vv k Y)
      = C.EE fun Y X => 1 / 2 * (C.h Y X * C.vv k Y + C.h X Y * C.vv k X) := by
    rw [EE_mul, EE_add, ← h2]; ring
  have h4 : ∀ Y X, 1 / 2 * (C.h Y X * C.vv k Y + C.h X Y * C.vv k X)
      ≤ 2 * C.z0 * (1 + C.us) / cc * (C.y Y X * |C.σ Y - C.σ X|)
        + C.Th * C.C1 / 2 * (C.yb Y X * C.ph |C.σ Y - C.σ X| Y X * |C.σ Y - C.σ X|) := by
    intro Y X
    have a1 : C.h Y X * C.vv k Y + C.h X Y * C.vv k X = C.h Y X * (C.vv k Y - C.vv k X) := by
      rw [C.h_antisymm X Y]; ring
    have a2 := le_abs_self (C.h Y X * (C.vv k Y - C.vv k X))
    rw [abs_mul] at a2
    have a3 := mul_le_mul_of_nonneg_left (C.vv_diff k Y X) (abs_nonneg (C.h Y X))
    have a4 : |C.h Y X| * ((1 + C.us) * C.N Y X)
        ≤ 2 * (2 * C.z0 * (1 + C.us) / cc * (C.y Y X * |C.σ Y - C.σ X|)) := by
      have b := mul_le_mul_of_nonneg_left (C.y_er_N Y X) (show 0 ≤ 2 * (1 + C.us) by positivity)
      rw [C.abs_h]
      calc _ = 2 * (1 + C.us) * (C.y Y X * C.er Y X / (cc * |C.σ Y - C.σ X|) * C.N Y X) := by ring
        _ ≤ _ := b
        _ = _ := by ring
    have a5 := mul_le_mul_of_nonneg_right (C.abs_h_le heps Y X)
      (show 0 ≤ C.C1 * |C.σ Y - C.σ X| by positivity)
    rw [a1]; linarith
  have h5 := C.EE_mono h4
  rw [EE_add, EE_mul _ (2 * C.z0 * (1 + C.us) / cc), EE_mul _ (C.Th * C.C1 / 2)] at h5
  have hy00 := y0_pos
  have h6 : (C.EE fun Y X => C.yb Y X * C.ph |C.σ Y - C.σ X| Y X * |C.σ Y - C.σ X|)
      ≤ √(y0 * C.K7) * √C.U := by
    have b1 := C.EE_cs (fun Y X => C.yb Y X * C.ph |C.σ Y - C.σ X| Y X)
      (fun Y X => |C.σ Y - C.σ X|)
    simp only [sq_abs] at b1
    have b2 : (C.EE fun Y X => (C.yb Y X * C.ph |C.σ Y - C.σ X| Y X) ^ 2) ≤ y0 * C.K7 := by
      unfold K7; rw [← EE_mul]
      refine C.EE_mono fun Y X => ?_
      have c1 := C.ph_nonneg (abs_nonneg (C.σ Y - C.σ X)) Y X
      have c2 := C.ph_le_one (abs_nonneg (C.σ Y - C.σ X)) Y X
      have c3 := C.ph_mono (abs_nonneg (C.σ Y - C.σ X)) (C.Delta_le' Y X) Y X
      have c4 := C.yb_nonneg Y X
      have c5 := C.yb_le Y X
      set p := C.ph |C.σ Y - C.σ X| Y X
      calc (C.yb Y X * p) ^ 2 = C.yb Y X * C.yb Y X * (p * p) := by ring
        _ ≤ y0 * C.yb Y X * (1 * C.ph (2 * C.us) Y X) :=
            mul_le_mul (mul_le_mul_of_nonneg_right c5 c4) (mul_le_mul c2 c3 c1 zero_le_one)
              (by positivity) (by positivity)
        _ = _ := by ring
    refine (le_abs_self _).trans ((Real.abs_le_sqrt
      (b1.trans (mul_le_mul_of_nonneg_right b2 C.U_nonneg))).trans (le_of_eq ?_))
    have b3 : 0 ≤ C.K7 := C.EE_nonneg fun i j => mul_nonneg (C.yb_nonneg _ _)
      (C.ph_nonneg (by positivity) _ _)
    rw [Real.sqrt_mul (mul_nonneg hy00.le b3)]; rfl
  have hUps : 0 ≤ C.Ups := Real.sqrt_nonneg _
  have h7 := mul_le_mul_of_nonneg_left
    (C.EE_y_Delta.trans (mul_le_mul_of_nonneg_left C.sqrtU_le hUps))
    (show 0 ≤ 2 * C.z0 * (1 + C.us) / cc by positivity)
  have h8 := mul_le_mul_of_nonneg_left
    (h6.trans (mul_le_mul_of_nonneg_left C.sqrtU_le (Real.sqrt_nonneg _)))
    (show 0 ≤ C.Th * C.C1 / 2 by positivity)
  rw [h1, h3]; unfold l7; linarith

/-- items (v) to (vii) together, for one outer site -/
theorem outside (heps : ∀ Y, C.eps Y ≤ ebar) (k : κ) {Es r5 : ℝ}
    (h5 : ∑ Y, C.q Y * ‖C.Xo k - C.e Y‖ ≤ Es + r5) :
    ∑ Y, C.q Y * (C.W Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2))
      ≤ -(cc - Es) + C.l5 r5 + C.l6 + C.l7 := by
  have h1 : ∑ Y, C.q Y * (C.W Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2))
      = ∑ Y, C.q Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2)
        + bet * ∑ Y, C.q Y * (C.u Y * C.vv k Y) + ∑ Y, C.q Y * (C.eta Y * C.vv k Y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    have := (C.σ_pos Y).ne'
    unfold W vv; field_simp; ring
  rw [h1]; linarith [C.out5 k h5, C.out6 k, C.out7 heps k]

/-! ### The sum -/
/-- eq:cG -/
noncomputable def cG : ℝ := -1 + aa + C.z0 * C.Psi
/-- eq:cU -/
noncomputable def cU (Λ : ℝ) : ℝ :=
  -(cc / 2) - cc * bet / 2 + (bet - 1) * dk 1 * (1 + ‖C.q2‖) / 4
    + C.z0 * dk 1 / cc * √(1 + ‖C.q2‖) * C.Ups + bet ^ 2 * Λ / (8 * aa) + C.z0 * kap
    + (bet + 2) * dk 1 * √(2 * C.mub)

/-- the arithmetic of the paragraph "Sum" (products with `U/2`, and `|σ̂₁| ≤ |û₁| + q(O) + U/2`) -/
lemma assemble {S a r s m Q U Up K d q2 : ℝ} (hK : 0 ≤ K) (hKU : K * Up ≤ 3) (hUp : 0 ≤ Up)
    (hd : 0.848 < d) (hr0 : 0 ≤ r) (hr1 : r ≤ 1.0016) (hs0 : 0 ≤ s) (hs2 : s ^ 2 = U)
    (hsm : s ≤ m) (hQ : 0 ≤ Q) (ha : a ≤ r * s / 2) (hS : S ≤ a + (Q + U / 2))
    (ha2 : a ^ 2 ≤ U / 4 * (1 + q2)) :
    K * S * (Up * s) + (5.4 + 2) * d * a * (Q + U / 2) + (5.4 - 1) * d * a ^ 2
      ≤ (5.4 - 1) * d * (U / 4 * (1 + q2)) + K * (r / 2) * Up * U + (5.4 + 2) * d * m * U
        + m * (1 / 2 * (5.4 + 2) * d * r + K * Up) * Q := by
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hU : 0 ≤ U := by rw [← hs2]; positivity
  have hd0 : 0 ≤ d := by linarith
  have w1 : K * S * (Up * s)
      ≤ K * (r / 2) * Up * U + K * Up * m * Q + K * Up * m * (U / 2) := by
    have a1 : K * S * (Up * s) ≤ K * (r * s / 2 + (Q + U / 2)) * (Up * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) (by positivity)
    have a2 : K * (Q + U / 2) * Up * s ≤ K * (Q + U / 2) * Up * m :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    have a3 : K * (r * s / 2 + (Q + U / 2)) * (Up * s)
        = K * (r / 2) * Up * s ^ 2 + K * (Q + U / 2) * Up * s := by ring
    rw [a3, hs2] at a1; linarith
  have w2 : (5.4 + 2) * d * a * (Q + U / 2) ≤ (5.4 + 2) * d * (r * m / 2) * (Q + U / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsm hr0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have w3 := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ (5.4 - 1) * d by linarith)
  have w4 : (5.4 + 2) * d * (r * m / 2) * (U / 2) + K * Up * m * (U / 2)
      ≤ (5.4 + 2) * d * m * U := by
    have b1 := mul_le_mul_of_nonneg_left hr1 hd0
    have b4 : (5.4 + 2) * d * (r / 4) + K * Up / 2 ≤ (5.4 + 2) * d := by linarith
    calc _ = ((5.4 + 2) * d * (r / 4) + K * Up / 2) * (m * U) := by ring
      _ ≤ (5.4 + 2) * d * (m * U) := mul_le_mul_of_nonneg_right b4 (by positivity)
      _ = _ := by ring
  linarith

/-- The bound for `J` of Section 7. Hypotheses: `heps` (first line of Table tab:num), `hH` (`H` is
positive semidefinite, from eq:N), `hΛ` (Section 7.2), `h5` (item (v), from eq:single and eq:bk). -/
theorem J_le (heps : ∀ Y, C.eps Y ≤ ebar) (hH : PSD C.H) {Λ Es r5 : ℝ}
    (hΛ : ∀ v : ι → ℝ, C.EE (fun i j => v i * v j * C.H i j) ≤ Λ * ∑ i, C.q i * v i ^ 2)
    (hq2 : ‖C.q2‖ ≤ 0.0024) (hUps : C.Ups ≤ 2)
    (h5 : ∀ k, ∑ Y, C.q Y * ‖C.Xo k - C.e Y‖ ≤ Es + r5) :
    C.J ≤ C.cG * C.G + C.cU Λ * C.U + (-(cc - Es) + C.l5 r5 + C.l6 + C.l7 + C.l8) * C.Qo := by
  have hc := cc_pos; have hz := C.z0_pos; have hd := d1_pos
  have hU := C.U_nonneg
  have hQ : 0 ≤ C.Qo := sum_nonneg fun k _ => (C.hqo k).le
  have hU0 : 0 ≤ C.Ups := Real.sqrt_nonneg _
  have t1 := C.harm
  have t2 := (abs_le.1 (C.lambda_term hH hΛ)).1
  have t3 := C.inside_e heps hH
  have t4 : ∑ k, C.qo k * ∑ Y, C.q Y * (C.W Y * (‖C.Xo k - C.X Y‖ - cc * C.σ Y ^ 2))
      ≤ C.Qo * (-(cc - Es) + C.l5 r5 + C.l6 + C.l7) := by
    unfold Qo; rw [sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (C.outside heps k (h5 k)) (C.hqo k).le
  have t5 : ‖C.s1‖ ≤ ‖C.u1‖ + (C.Qo + C.U / 2) := by
    obtain ⟨w, h1, h2⟩ := C.s1_eq
    rw [h1, norm_neg]; exact (norm_add_le _ _).trans (by linarith)
  have t6 := C.u1_sq_le
  have hmu : C.mu = C.U / 2 := by rw [U_eq]; ring
  have hr1 : √(1 + ‖C.q2‖) ≤ 1.0016 := by
    apply Real.sqrt_le_iff.2; constructor
    · norm_num
    · have : (1.0016 : ℝ) ^ 2 = 1.00320256 := by norm_num
      rw [this]; linarith
  have t7 : ‖C.u1‖ ≤ √(1 + ‖C.q2‖) * √C.U / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hU]; linarith
  have hz1 : C.z0 ≤ 1.0002 := by
    unfold z0
    have h0 := C.us0; have h1 := C.hus
    have h2 : C.us ^ 2 / (1 - C.us) ^ 2 ≤ 0.0002 := by
      rw [div_le_iff₀ (by have := C.us1; exact pow_pos (by linarith) 2)]
      nlinarith
    linarith
  have hK0 : 0 ≤ 2 * C.z0 * dk 1 / cc := by positivity
  have hKv : 2 * C.z0 * dk 1 / cc = 4 / 3 * C.z0 := by rw [dk_one]; field_simp; ring
  have hKU : 2 * C.z0 * dk 1 / cc * C.Ups ≤ 3 := by
    rw [hKv]
    have := mul_le_mul hz1 hUps hU0 (by norm_num)
    linarith
  have hd8 : 0.848 < dk 1 := by rw [dk_one]; linarith [cc_gt]
  have key := assemble hK0 hKU hU0 hd8 (Real.sqrt_nonneg _) hr1
    (Real.sqrt_nonneg _) (Real.sq_sqrt hU) C.sqrtU_le hQ t7 t5 t6
  rw [C.J_split, hmu]
  have hb : bet = 5.4 := rfl
  have e8 : C.l8 = √(2 * C.mub) * (1 / 2 * (bet + 2) * dk 1 * √(1 + ‖C.q2‖)
      + 2 * C.z0 * dk 1 / cc * C.Ups) := rfl
  have eU : C.cU Λ * C.U = -(cc / 2) * C.U - cc * bet / 2 * C.U
      + (bet - 1) * dk 1 * (C.U / 4 * (1 + ‖C.q2‖))
      + 2 * C.z0 * dk 1 / cc * (√(1 + ‖C.q2‖) / 2) * C.Ups * C.U
      + bet ^ 2 * Λ / (8 * aa) * C.U + C.z0 * kap * C.U
      + (bet + 2) * dk 1 * √(2 * C.mub) * C.U := by
    unfold cU; ring
  have eG : C.cG * C.G = -C.G + aa * C.G + C.z0 * C.Psi * C.G := by unfold cG; ring
  rw [← hb] at key
  rw [e8, eU, eG]
  generalize bet = b at *
  linarith

end Cfg
end Hub

#print axioms Hub.Cfg.out7
#print axioms Hub.Cfg.outside
#print axioms Hub.Cfg.J_le
