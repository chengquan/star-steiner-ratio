/-
Final.lean: `RingReduction` and the main theorem from
(a) `Section5` (eq:spread and eq:moments), and
(b) the named numerical statements, which are closed statements about explicit numbers.
-/
import YPsi
import Lambda

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- Table tab:num, `ε_Y`: the right side of eq:epsmax (prove.py D, `epsmax` = 0.382967) -/
def NumEps : Prop := epsmax ≤ 0.3830
/-- the right side of eq:epsmean (prove.py D, `em` = 0.0931424; printed in the paper: 0.09315) -/
def NumEm : Prop := epsm ≤ 0.09315
/-- Table tab:num, loss of item (vii), with `Υ = 1.0086` (prove.py D, `oeta` = 0.00174592) -/
def NumL7 : Prop :=
  √(2 * mubar) * (2 * z0x * (1 + ust) / cc * 1.0086 + Thx * C1x / 2 * √(y0 * Dmaj 3)) ≤ 0.00175

/-- All numerical statements that are used.  No configuration occurs in them. -/
structure Numerics : Prop where
  tk : TkPos
  rN : NumRN
  r0 : NumR0
  maj : NumMaj
  eps : NumEps
  em : NumEm
  l7 : NumL7
  lam : NumLam

lemma mubar_le' : mubar ≤ 4.079e-8 := by
  have h1 := dst_le; have h0 := dst_nonneg; have h2 := om_le
  have h3 : Real.exp ((1 + Mx) * tau0) ≤ 1.08535 := by
    refine (exp_bds (by unfold Mx tau0; norm_num) (by unfold Mx tau0; norm_num)).2.trans ?_
    unfold Mx tau0; norm_num
  have h4 : (0.99979170 : ℝ) ^ 2 ≤ (1 - dst) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num at h1 ⊢; linarith) 2
  have h5 : (0.99850178 : ℝ) ≤ 1 - om := by norm_num at h2 ⊢; linarith
  have h6 : 4 * (0.99850178 * 0.99979170 ^ 2 : ℝ) ≤ 4 * (1 - om) * (1 - dst) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul h5 h4 (by norm_num) (by linarith)) (by norm_num)
  unfold mubar; rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h6)]
  calc _ ≤ 1.08535 * Asp := mul_le_mul_of_nonneg_right h3 Asp_pos.le
    _ ≤ 4.079e-8 * (4 * (0.99850178 * 0.99979170 ^ 2)) := by unfold Asp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- `(r_N + cω)/(1-ω)` -/
noncomputable def r5x : ℝ := (7.84e-4 + cc * om) / (1 - om)

lemma loss5_num : r5x + 2 * √mubar + mubar ≤ 0.00310 := by
  have h1 := mubar_le'
  have h2 : √mubar ≤ 2.0197e-4 := by
    apply Real.sqrt_le_iff.2; refine ⟨by norm_num, h1.trans (by norm_num)⟩
  have h3 := om_le
  have h4 : cc * om ≤ 1.27325 * 0.00149822 := mul_le_mul cc_lt.le h3 om_nonneg (by norm_num)
  have h5 : r5x ≤ 0.0026957 := by
    unfold r5x; rw [div_le_iff₀ (by linarith [om_lt])]; norm_num at h3 h4 ⊢; linarith
  norm_num at h1 h2 h5 ⊢; linarith

namespace Raw
variable {ι : Type} [Fintype ι] (W : Raw ι)

lemma q2_le (hT : TkPos) : ‖W.cfg.q2‖ ≤ 0.0024 := by
  refine (W.qk_le hT 2 (by norm_num)).trans ?_
  have hV : Vk 0 2 = 50 := by unfold Vk; simp
  have hl : lk 0 2 = 100 * Asp := by unfold lk; simp
  have h1 := om_le
  have h2 : √(50 * eps0) ≤ 8.6603e-4 := by
    apply Real.sqrt_le_iff.2; unfold eps0; constructor <;> norm_num
  rw [hV, hl, div_le_iff₀ (by linarith [om_lt])]
  unfold Asp; norm_num at h1 h2 ⊢; linarith

/-- the mean in item (v) -/
lemma mean5 (hT : TkPos) (hRN : NumRN) (k : W.Oi) :
    ∑ Y, W.cfg.q Y * ‖W.cfg.Xo k - W.cfg.e Y‖ ≤ Es sst + r5x := by
  have hn := W.nu_pos
  set s : ℝ := 1 / W.nu ^ 2 * Real.exp (W.t k) with hs
  have hs0 : 0 ≤ s := by positivity
  have hX : W.cfg.Xo k = (s : ℝ) • W.e k := by
    show (1 / W.nu ^ 2 : ℝ) • (Real.exp (W.t k) • W.e k) = _
    rw [smul_smul]
  have hss : s ≤ sst := by
    have := W.cfg.hso k
    rw [hX, norm_smul, W.he, mul_one, Real.norm_of_nonneg hs0] at this; exact this
  have hs1 : s ≤ 1 := hss.trans (sst_le.trans (by norm_num))
  have hc0 : ‖(starRingEnd ℂ) (W.e k)‖ = 1 := by rw [RCLike.norm_conj, W.he]
  set F : ι → ℝ := fun i => ‖1 - (s : ℂ) * (W.e i * (starRingEnd ℂ) (W.e k))‖ with hF
  have e1 : ∀ i, ‖(s : ℝ) • W.e k - W.e i‖ = F i := fun i => by
    have a1 := conj_mul_one (W.he i)
    have a2 : (s : ℝ) • W.e k - W.e i
        = -(W.e i) * (starRingEnd ℂ) (1 - (s : ℂ) * (W.e i * (starRingEnd ℂ) (W.e k))) := by
      simp only [map_sub, map_one, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.real_smul]
      linear_combination (-(s : ℂ) * W.e k) * a1
    rw [a2, norm_mul, norm_neg, W.he, one_mul, RCLike.norm_conj]
  have hsingle := single hT W.hx0 W.hx1 W.he W.R (ser_dist hs0 hs1) hc0
  have hmean := mean_le W.hx0 W.hx1 W.R.spread (f := F) (f0 := Es s) (r := 7.84e-4) (c' := cc)
    (fun i => dist_dev hs0 hs1 (W.unit_mul i k)) (hsingle.trans ((err1_dist hT hs0 hs1).trans hRN))
  have e2 : ∑ Y, W.cfg.q Y * ‖W.cfg.Xo k - W.cfg.e Y‖
      = Es s + (∑ i, W.x i * gS (W.t i) * (F i - Es s)) / W.Q := by
    have a1 : ∑ Y, W.cfg.q Y * ‖W.cfg.Xo k - W.cfg.e Y‖ = ∑ i : W.Si, W.qr i * F i :=
      sum_congr rfl fun Y _ => by rw [hX]; exact congrArg _ (e1 Y)
    rw [a1, ← W.sumS' fun i => F i - Es s]
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, W.q_sum]; ring
  rw [e2]
  refine add_le_add (Es_mono hs0 hss (sst_le.trans (by norm_num))) ?_
  exact div_helper om_lt W.Q_ge hmean (add_nonneg (by norm_num) (mul_nonneg cc_pos.le om_nonneg))

theorem numbers (H : Numerics) : W.cfg.Numbers 0.1111 (Es sst) r5x where
  eps Y := (W.eps_le H.tk H.maj Y).trans H.eps
  ups := W.Ups_le H.tk H.r0 (fun Y => ((W.eps_le H.tk H.maj Y).trans H.eps).trans
    (by unfold ebar; norm_num)) (W.epsm_le H.tk H.maj) H.em
  psi := W.Psi_le H.tk H.r0 H.rN (W.epsm_le H.tk H.maj) H.em
  lam := W.lam_le H.tk H.lam
  lam_le := le_rfl
  q2 := W.q2_le H.tk
  mub := mubar_le
  mean := W.mean5 H.tk H.rN
  gain := gain_sst
  loss5 := loss5_num
  loss7 := by
    have hU := W.Ups_le H.tk H.r0 (fun Y => ((W.eps_le H.tk H.maj Y).trans H.eps).trans
      (by unfold ebar; norm_num)) (W.epsm_le H.tk H.maj) H.em
    have hK := W.K7_le H.tk H.maj
    refine le_trans ?_ H.l7
    show √(2 * mubar) * (2 * z0x * (1 + ust) / cc * W.cfg.Ups + Thx * C1x / 2 * √(y0 * W.cfg.K7)) ≤ _
    have h0 := ust_nonneg; have h1 := cc_pos
    have hz : 0 ≤ z0x := W.cfg.z0_pos.le
    have hTh : 0 ≤ Thx := W.cfg.Th_pos.le
    have hC : 0 ≤ C1x := by
      have := hsx_pos; have := sst_nonneg; unfold C1x; positivity
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hU (by positivity)) ?_)
      (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK Cfg.y0_pos.le))
      (by positivity)

end Raw

/-- `RingReduction` from Section 5 and the numerical statements -/
theorem ringReduction (h5 : Section5) (H : Numerics) : RingReduction := by
  intro n hn X q hX hX0 hq hhub hδ
  obtain ⟨l, D, hl, R⟩ := h5 n hn X q hX hX0 hq hhub hδ
  have hr : ∀ i, 0 < ‖X i‖ := fun i => norm_pos_iff.2 (hX0 i)
  have hlr : ∀ i, 0 < l * ‖X i‖ := fun i => mul_pos hl (hr i)
  set Z := ∑ j, (l * ‖X j‖) ^ Mx * q j with hZ
  have hpos : ∀ i, 0 < (l * ‖X i‖) ^ Mx * q i := fun i =>
    mul_pos (Real.rpow_pos_of_pos (hlr i) _) (hq i)
  have hZ0 : 0 < Z := sum_pos (fun i _ => hpos i) ⟨⟨0, by omega⟩, mem_univ _⟩
  set x : Fin n → ℝ := fun i => (l * ‖X i‖) ^ Mx * q i / Z with hx
  set t : Fin n → ℝ := fun i => Real.log (l * ‖X i‖) with ht
  set e : Fin n → ℂ := fun i => (1 / ‖X i‖ : ℝ) • X i with he
  have hx0 : ∀ i, 0 < x i := fun i => div_pos (hpos i) hZ0
  have hx1 : ∑ i, x i = 1 := by simp only [hx]; rw [← sum_div]; exact div_self hZ0.ne'
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => by
    simp only [he]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_cancel₀ (hr i).ne']
  have hexp : ∀ i, Real.exp (t i) = l * ‖X i‖ := fun i => Real.exp_log (hlr i)
  have hP : ∀ i, Real.exp (t i) • e i = l • X i := fun i => by
    rw [hexp]; simp only [he]; rw [smul_smul]; congr 1; rw [mul_one_div]; exact mul_div_cancel_right₀ l (hr i).ne'
  have hm : ∀ i, x i * Real.exp (-(Mx * t i)) = q i / Z := fun i => by
    have h1 : (l * ‖X i‖) ^ Mx = Real.exp (Mx * t i) := by
      rw [Real.rpow_def_of_pos (hlr i), mul_comm]
    have h2 : Real.exp (Mx * t i) * Real.exp (-(Mx * t i)) = 1 := by rw [← Real.exp_add]; simp
    simp only [hx]; rw [h1]; linear_combination (q i / Z) * h2
  have hbal : ∑ i, (x i * Real.exp (-(Mx * t i))) • (Real.exp (t i) • e i) = 0 := by
    have : ∀ i, (x i * Real.exp (-(Mx * t i))) • (Real.exp (t i) • e i) = (l / Z : ℝ) • (q i • X i) :=
      fun i => by rw [hm, hP, smul_smul, smul_smul]; congr 1; ring
    simp only [this]; rw [← smul_sum, hhub, smul_zero]
  have hout : ∀ i, t i ≤ tau0 := outer H.tk H.rN hx0 hx1 he1 R fun Y => by
    have h1 : ∑ i, x i * Real.exp (-(Mx * t i)) *
        (‖Real.exp (t i) • e i - Real.exp (t Y) • e Y‖ - cc * Real.exp (t Y))
        = l / Z * delta X q (X Y) := by
      unfold delta Phi
      rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hm, hP, hP, hexp, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]; ring
    rw [h1]; exact mul_nonneg (div_pos hl hZ0).le (hδ Y)
  let W : Raw (Fin n) := ⟨x, t, e, D, hx0, hx1, he1, R, hbal, hout⟩
  have hn0 := W.nu_pos; have hQ0 := W.Q_pos
  have hq' : ∀ i, W.qr i = 1 / (Z * W.Q) * q i := fun i => by
    show x i * Real.exp (-(Mx * t i)) / W.Q = _
    rw [hm]; field_simp
  refine ⟨W.Si, W.Oi, inferInstance, inferInstance, W.cfg, Equiv.sumCompl fun i => |t i| ≤ tau0,
    l / W.nu ^ 2, 1 / (Z * W.Q), by positivity, by positivity, fun i => ?_, fun i => hq' i,
    fun k => ?_, fun k => hq' k, 0.1111, Es sst, r5x, W.numbers H⟩
  · show (W.sg i ^ 2 : ℝ) • e i = _
    rw [W.sg_sq, Equiv.sumCompl_apply_inl, div_eq_mul_inv, mul_comm, mul_smul]
    show (W.nu ^ 2)⁻¹ • (Real.exp (t i) • e i) = _
    rw [hP, smul_smul]; congr 1; ring
  · show (1 / W.nu ^ 2 : ℝ) • (Real.exp (t k) • e k) = _
    rw [hP, smul_smul, Equiv.sumCompl_apply_inr]; congr 1; ring

/-- **The main theorem from Section 5 and the numerical statements.** -/
theorem mainTheorem_of_section5 (h5 : Section5) (H : Numerics) : MainTheorem :=
  mainTheorem_of_ringReduction' (ringReduction h5 H)

end Hub

#print axioms Hub.Raw.numbers
#print axioms Hub.ringReduction
#print axioms Hub.mainTheorem_of_section5
