/-
YSer.lean: Section 8.1, numbers for the three functions with y⁰ = max{0, 2-κN}: sin 0.835 and cos 0.835,
the means, the constants C_f, and f₀ + err₁ from r₀ = 9.46e-4.
-/
import Bounds
import Y0

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- Numerical statement (prove.py D, `rho`): `r₀ = 9.46e-4`, err₁ for the coefficients `1/k²`. -/
def NumR0 : Prop := err1 (fun k => 1 / (k : ℝ) ^ 2) ≤ 9.46e-4

/-! ### sin 0.835 and cos 0.835 -/
lemma dbl_sc {x a b p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hs : a ≤ Real.sin x ∧ Real.sin x ≤ b) (hc : p ≤ Real.cos x ∧ Real.cos x ≤ q)
    {a' b' p' q' : ℝ} (h1 : a' ≤ 2 * a * p) (h2 : 2 * b * q ≤ b') (h3 : p' ≤ 1 - 2 * b ^ 2)
    (h4 : 1 - 2 * a ^ 2 ≤ q') :
    (a' ≤ Real.sin (2 * x) ∧ Real.sin (2 * x) ≤ b') ∧ (p' ≤ Real.cos (2 * x) ∧ Real.cos (2 * x) ≤ q') := by
  have hs0 := ha.trans hs.1
  have hc0 := hp.trans hc.1
  have e : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq x]
  rw [Real.sin_two_mul, e]
  have m1 := mul_le_mul hs.1 hc.1 hp hs0
  have m2 := mul_le_mul hs.2 hc.2 hc0 (hs0.trans hs.2)
  have m3 := pow_le_pow_left₀ ha hs.1 2
  have m4 := pow_le_pow_left₀ hs0 hs.2 2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma trig : ((0.7412964 : ℝ) ≤ Real.sin 0.835 ∧ Real.sin 0.835 ≤ 0.7412967) ∧
    ((0.6711776 : ℝ) ≤ Real.cos 0.835 ∧ Real.cos 0.835 ≤ 0.6711778) := by
  have h1 := abs_le.1 (Real.sin_bound (x := 0.835 / 64) (by rw [abs_of_pos] <;> norm_num))
  have h2 := abs_le.1 (Real.cos_bound (x := 0.835 / 64) (by rw [abs_of_pos] <;> norm_num))
  rw [abs_of_pos (a := (0.835 / 64 : ℝ)) (by norm_num)] at h1 h2
  have s0 : (0.013046503348 : ℝ) ≤ Real.sin (0.835 / 64) ∧ Real.sin (0.835 / 64) ≤ 0.013046506368 := by
    constructor
    · refine le_trans ?_ (sub_le_iff_le_add'.1 (by linarith [h1.1] : (0.835 / 64 : ℝ) - (0.835 / 64) ^ 3 / 6 - Real.sin (0.835 / 64) ≤ (0.835 / 64) ^ 4 * (5 / 96)) |> fun h => (by linarith : (0.835 / 64 : ℝ) - (0.835 / 64) ^ 3 / 6 - (0.835 / 64) ^ 4 * (5 / 96) ≤ Real.sin (0.835 / 64)))
      norm_num
    · refine le_trans (by linarith [h1.2] : Real.sin (0.835 / 64) ≤ (0.835 / 64 : ℝ) - (0.835 / 64) ^ 3 / 6 + (0.835 / 64) ^ 4 * (5 / 96)) ?_
      norm_num
  have c0 : (0.999914888017 : ℝ) ≤ Real.cos (0.835 / 64) ∧ Real.cos (0.835 / 64) ≤ 0.999914891036 := by
    constructor
    · refine le_trans ?_ (by linarith [h2.1] : (1 : ℝ) - (0.835 / 64) ^ 2 / 2 - (0.835 / 64) ^ 4 * (5 / 96) ≤ Real.cos (0.835 / 64))
      norm_num
    · refine le_trans (by linarith [h2.2] : Real.cos (0.835 / 64) ≤ (1 : ℝ) - (0.835 / 64) ^ 2 / 2 + (0.835 / 64) ^ 4 * (5 / 96)) ?_
      norm_num
  obtain ⟨s1, c1⟩ := dbl_sc (by norm_num) (by norm_num) s0 c0 (a' := 0.026090785868) (b' := 0.026090791987)
    (p' := 0.999659577343) (q' := 0.999659577501) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := dbl_sc (by norm_num) (by norm_num) s1 c1 (a' := 0.052163807946) (b' := 0.052163820189)
    (p' := 0.998638541146) (q' := 0.998638541786) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s3, c3⟩ := dbl_sc (by norm_num) (by norm_num) s2 c2 (a' := 0.104185578135) (b' := 0.104185602656)
    (p' := 0.994557871726) (q' := 0.994557874282) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s4, c4⟩ := dbl_sc (by norm_num) (by norm_num) s3 c3 (a' := 0.207237173708) (b' := 0.207237223017)
    (p' := 0.978290720398) (q' := 0.978290730618) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s5, c5⟩ := dbl_sc (by norm_num) (by norm_num) s4 c4 (a' := 0.40547640792) (b' := 0.405476508634)
    (p' := 0.914105466792) (q' := 0.914105507668) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s6, c6⟩ := dbl_sc (by norm_num) (by norm_num) s5 c5 (a' := 0.7412964) (b' := 0.7412967)
    (p' := 0.6711776) (q' := 0.6711778) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (2 * (2 * (2 * (2 * (2 * (2 * (0.835 / 64)))))) : ℝ) = 0.835 := by norm_num
  rw [e] at s6 c6
  exact ⟨s6, c6⟩

lemma kap_bd : (1.3489875 : ℝ) ≤ kap ∧ kap ≤ 1.3489882 := by
  have h := trig.1
  have h0 : 0 < Real.sin 0.835 := lt_of_lt_of_le (by norm_num) h.1
  unfold kap; constructor
  · rw [le_div_iff₀ h0]
    calc _ ≤ (1.3489875 : ℝ) * 0.7412967 := mul_le_mul_of_nonneg_left h.2 (by norm_num)
      _ ≤ 1 := by norm_num
  · rw [div_le_iff₀ h0]
    calc (1 : ℝ) ≤ 1.3489882 * 0.7412964 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (by norm_num)
lemma d1_bd : (0.8488261 : ℝ) ≤ dk 1 ∧ dk 1 ≤ 0.8488266 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6; have h0 := Real.pi_pos
  rw [dk_one, show 2 / 3 * cc = (8 / 3) / Real.pi by unfold cc; ring]
  norm_num at h1 h2
  constructor
  · rw [le_div_iff₀ h0]; norm_num; linarith
  · rw [div_le_iff₀ h0]; norm_num; linarith
lemma kap_S : kap * Real.sin 0.835 = 1 := by
  have h0 : 0 < Real.sin 0.835 := lt_of_lt_of_le (by norm_num) trig.1.1
  unfold kap; field_simp

/-! ### y⁰ and the three functions -/
/-- `y⁰ = max{0, 2-κN}` -/
noncomputable def yz (N : ℝ) : ℝ := max 0 (2 - kap * N)
lemma yz_nonneg (N : ℝ) : 0 ≤ yz N := le_max_left _ _
lemma yz_le {N : ℝ} (h : 0 ≤ N) : yz N ≤ 2 := max_le (by norm_num) (by nlinarith [kap_pos])
lemma yz_cont : Continuous yz := by unfold yz; fun_prop
noncomputable def ph0 : ℝ := 1.67
lemma ph0_nn : 0 ≤ ph0 := by unfold ph0; norm_num
lemma ph0_pi : ph0 ≤ Real.pi := by unfold ph0; linarith [Real.pi_gt_three]
lemma ph0_half : ph0 / 2 = 0.835 := by unfold ph0; norm_num

lemma yz_in {φ : ℝ} (h : φ ∈ Set.Icc 0 ph0) :
    yz (2 * Real.sin (φ / 2)) = 2 - 2 * kap * Real.sin (φ / 2) := by
  have h1 : Real.sin (φ / 2) ≤ Real.sin 0.835 := by
    rw [← ph0_half]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [h.1, Real.pi_pos]
    · linarith [ph0_pi]
    · linarith [h.2]
  have h2 := mul_le_mul_of_nonneg_left h1 kap_pos.le
  rw [kap_S] at h2
  unfold yz; rw [max_eq_right (by linarith)]; ring
lemma yz_out {φ : ℝ} (h : φ ∈ Set.Icc ph0 Real.pi) : yz (2 * Real.sin (φ / 2)) = 0 := by
  have h1 : Real.sin 0.835 ≤ Real.sin (φ / 2) := by
    rw [← ph0_half]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [ph0_nn, Real.pi_pos]
    · linarith [h.2]
    · linarith [h.1]
  have h2 := mul_le_mul_of_nonneg_left h1 kap_pos.le
  rw [kap_S] at h2
  unfold yz; exact max_eq_left (by linarith)

/-- bound of the second derivative -/
lemma gq2_abs {Q R B : ℝ} (hQ : Q ≤ 0) (hR : 0 ≤ R) (hB : -(Q / 4) + R / 2 ≤ B) {φ : ℝ}
    (h : φ ∈ Set.Icc 0 ph0) : |gq2 Q R φ| ≤ B := by
  have h0 : 0 ≤ Real.sin (φ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1])
    (by linarith [h.2, ph0_pi, Real.pi_pos])
  have h1 := Real.sin_le_one (φ / 2)
  have h2 := Real.sin_sq_add_cos_sq (φ / 2)
  set S := Real.sin (φ / 2)
  set K := Real.cos (φ / 2)
  have h3 : S ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ -(Q / 4) * S := mul_nonneg (by linarith) h0
  have h5 : -(Q / 4) * S ≤ -(Q / 4) := mul_le_of_le_one_right (by linarith) h1
  have h6 : R / 2 * (K ^ 2 - S ^ 2) ≤ R / 2 := mul_le_of_le_one_right (by linarith) (by nlinarith)
  have h7 : -(R / 2) ≤ R / 2 * (K ^ 2 - S ^ 2) := by nlinarith [sq_nonneg K]
  unfold gq2; rw [abs_le]; constructor <;> linarith

lemma gq1_z (Q R : ℝ) : gq1 Q R 0 = Q / 2 := by unfold gq1; simp
lemma gq1_e (Q R : ℝ) : gq1 Q R ph0 = Real.cos 0.835 * (Q / 2 + R * Real.sin 0.835) := by
  unfold gq1; rw [ph0_half]; ring

/-- error for coefficients at most `C/k²` -/
lemma err_y0 (hT : TkPos) (hR0 : NumR0) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, |f (k + 1)| ≤ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) : err1 f ≤ C * 9.46e-4 := by
  have hsq : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : ∀ k : ℕ, |C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)| = C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := fun k =>
    abs_of_nonneg (by positivity)
  have h1 : err1 f ≤ err1 fun k => C * (1 / (k : ℝ) ^ 2) :=
    err1_mono hT (fun k => by rw [ha]; exact h k) (by simp only [ha]; exact hsq.mul_left _)
  exact h1.trans ((err1_smul hT hC _).trans (mul_le_mul_of_nonneg_left hR0 hC))

lemma SupF_le {f0 r fm a v : ℝ} (h : f0 + r ≤ a) (hm : 0 ≤ fm)
    (hv : a + 0.00149822 * fm ≤ v * (1 - 0.00149822)) (hv0 : 0 ≤ v) : SupF f0 r fm ≤ v := by
  have h1 := om_le
  unfold SupF; rw [div_le_iff₀ (by linarith [om_lt])]
  refine (min_le_left _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_right h1 hm
  have h3 := mul_le_mul_of_nonneg_left h1 hv0
  linarith
lemma DblF_le {f0 r fm a v : ℝ} (h : f0 + r ≤ a) (hm : 0 ≤ fm)
    (hv : a + (2 * 0.00149822 + 0.00149822 ^ 2) * fm ≤ v * (1 - 0.00149822) ^ 2) (hv0 : 0 ≤ v) :
    DblF f0 r fm ≤ v := by
  have h1 := om_le; have h0 := om_nonneg
  have hs := pow_le_pow_left₀ h0 h1 2
  have hs2 : (1 - 0.00149822 : ℝ) ^ 2 ≤ (1 - om) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  unfold DblF; rw [div_le_iff₀ (pow_pos (by linarith [om_lt]) 2)]
  refine (min_le_left _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_right hs hm
  have h3 := mul_le_mul_of_nonneg_left hs2 hv0
  have h4 := mul_le_mul_of_nonneg_right h1 hm
  linarith

/-- products of the constants -/
lemma prods : (1.8197672 : ℝ) ≤ kap ^ 2 ∧ kap ^ 2 ≤ 1.8197692 ∧
    0.9054101 ≤ kap * Real.cos 0.835 ∧ kap * Real.cos 0.835 ≤ 0.9054113 ∧
    1.1450557 ≤ kap * dk 1 ∧ kap * dk 1 ≤ 1.1450574 ∧
    0.5697130 ≤ dk 1 * Real.cos 0.835 ∧ dk 1 * Real.cos 0.835 ≤ 0.5697136 := by
  have hk := kap_bd; have hc := trig.2; have hd := d1_bd
  have k0 : (0 : ℝ) ≤ kap := kap_pos.le
  have d0 : (0 : ℝ) ≤ dk 1 := d1_pos.le
  have c0 : (0 : ℝ) ≤ Real.cos 0.835 := le_trans (by norm_num) hc.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hk.1 2)
  · exact (pow_le_pow_left₀ k0 hk.2 2).trans (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hk.1 hc.1 (by norm_num) k0)
  · exact (mul_le_mul hk.2 hc.2 c0 (by norm_num)).trans (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hk.1 hd.1 (by norm_num) k0)
  · exact (mul_le_mul hk.2 hd.2 d0 (by norm_num)).trans (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hd.1 hc.1 (by norm_num) d0)
  · exact (mul_le_mul hd.2 hc.2 c0 (by norm_num)).trans (by norm_num)

lemma sin_ph0 : Real.sin ph0 = 2 * Real.sin 0.835 * Real.cos 0.835 := by
  rw [← Real.sin_two_mul]; unfold ph0; norm_num

lemma gq_end {P Q R : ℝ} (h : P + Q * Real.sin 0.835 + R * Real.sin 0.835 ^ 2 = 0) :
    gq P Q R ph0 = 0 := by unfold gq; rw [ph0_half]; exact h

/-- the constant `C_f` from the values of the coefficients -/
lemma two_div_pi_le {x C : ℝ} (h : 2 * x ≤ C * 3.141592) (hC : 0 ≤ C) : 2 / Real.pi * x ≤ C := by
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  have h1 := Real.pi_gt_d6; norm_num at h1 h ⊢
  nlinarith
lemma div_pi_le {x C : ℝ} (h : x ≤ C * 3.141592) (hC : 0 ≤ C) : x / Real.pi ≤ C := by
  rw [div_le_iff₀ Real.pi_pos]
  have h1 := Real.pi_gt_d6; norm_num at h1 h ⊢
  nlinarith

/-- `(y⁰)²` -/
theorem ser1 (hT : TkPos) (hR0 : NumR0) : ∃ f0 f, Ser (fun u => yz ‖1 - u‖ ^ 2) f0 f ∧
    f0 + err1 f ≤ 0.658712 := by
  have hk := kap_bd; have hk0 := kap_pos; have hp := prods; have hS := kap_S; have hc := trig.2
  obtain ⟨hs, hb⟩ := ser_G (P := 4) (Q := -8 * kap) (R := 4 * kap ^ 2) (G := fun N => yz N ^ 2)
    (yz_cont.pow 2) ph0_nn ph0_pi
    (fun φ hφ => by simp only []; rw [yz_in hφ]; unfold gq; ring)
    (fun φ hφ => by simp only []; rw [yz_out hφ]; ring)
    (B := 2 * kap + 2 * kap ^ 2)
    (gq_end (by linear_combination (4 * kap * Real.sin 0.835 - 4) * hS))
    (fun φ hφ => gq2_abs (by linarith) (by positivity) (by linarith) hφ)
  refine ⟨_, _, hs, ?_⟩
  have z1 : gq1 (-8 * kap) (4 * kap ^ 2) ph0 = 0 := by
    rw [gq1_e]; linear_combination 4 * kap * Real.cos 0.835 * hS
  have hC : 2 / Real.pi * (|gq1 (-8 * kap) (4 * kap ^ 2) 0| + |gq1 (-8 * kap) (4 * kap ^ 2) ph0|
      + ph0 * (2 * kap + 2 * kap ^ 2)) ≤ 10.17297 := by
    rw [z1, gq1_z, abs_zero, abs_of_nonpos (by linarith)]
    refine two_div_pi_le ?_ (by norm_num)
    unfold ph0; norm_num at hk hp ⊢; linarith
  have he := err_y0 hT hR0 (C := 10.17297) (by norm_num) (f := fun k => 2 / Real.pi * cI 4 (-8 * kap) (4 * kap ^ 2) ph0 k)
    fun k => (hb k).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have h0 : cI 4 (-8 * kap) (4 * kap ^ 2) ph0 0 / Real.pi ≤ 0.649088 := by
    refine div_pi_le ?_ (by norm_num)
    rw [cI_zero, ph0_half, sin_ph0]
    have e : 4 * ph0 + 2 * (-8 * kap) * (1 - Real.cos 0.835)
        + 4 * kap ^ 2 * (ph0 - 2 * Real.sin 0.835 * Real.cos 0.835) / 2
        = 4 * ph0 - 16 * kap + 12 * (kap * Real.cos 0.835) + 2 * ph0 * kap ^ 2 := by
      linear_combination (-4 * kap * Real.cos 0.835) * hS
    rw [e]; unfold ph0; norm_num at hk hp ⊢; linarith
  norm_num at he h0 ⊢; linarith

/-- `4y⁰` -/
theorem ser2 (hT : TkPos) (hR0 : NumR0) : ∃ f0 f, Ser (fun u => 4 * yz ‖1 - u‖) f0 f ∧
    f0 + err1 f ≤ 2.002720 := by
  have hk := kap_bd; have hk0 := kap_pos; have hp := prods; have hS := kap_S; have hc := trig.2
  obtain ⟨hs, hb⟩ := ser_G (P := 8) (Q := -8 * kap) (R := 0) (G := fun N => 4 * yz N)
    (continuous_const.mul yz_cont) ph0_nn ph0_pi
    (fun φ hφ => by simp only []; rw [yz_in hφ]; unfold gq; ring)
    (fun φ hφ => by simp only []; rw [yz_out hφ]; ring)
    (B := 2 * kap)
    (gq_end (by linear_combination (-8) * hS))
    (fun φ hφ => gq2_abs (by linarith) le_rfl (by linarith) hφ)
  refine ⟨_, _, hs, ?_⟩
  have hC : 2 / Real.pi * (|gq1 (-8 * kap) 0 0| + |gq1 (-8 * kap) 0 ph0|
      + ph0 * (2 * kap)) ≤ 9.73874 := by
    have hc1 := Real.cos_le_one 0.835
    have hkc : 0 ≤ kap * Real.cos 0.835 := le_trans (by norm_num) hp.2.2.1
    have hkc1 : kap * Real.cos 0.835 ≤ kap := mul_le_of_le_one_right hk0.le hc1
    rw [gq1_e, gq1_z, abs_of_nonpos (by linarith : -8 * kap / 2 ≤ 0), abs_of_nonpos (by linarith)]
    refine two_div_pi_le ?_ (by norm_num)
    unfold ph0; norm_num at hk hp ⊢; linarith
  have he := err_y0 hT hR0 (C := 9.73874) (by norm_num) (f := fun k => 2 / Real.pi * cI 8 (-8 * kap) 0 ph0 k)
    fun k => (hb k).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have h0 : cI 8 (-8 * kap) 0 ph0 0 / Real.pi ≤ 1.993507 := by
    refine div_pi_le ?_ (by norm_num)
    rw [cI_zero, ph0_half]
    have e : 8 * ph0 + 2 * (-8 * kap) * (1 - Real.cos 0.835) + 0 * (ph0 - Real.sin ph0) / 2
        = 8 * ph0 - 16 * kap + 16 * (kap * Real.cos 0.835) := by ring
    rw [e]; unfold ph0; norm_num at hk hp ⊢; linarith
  norm_num at he h0 ⊢; linarith

/-- `(2-d₁N) y⁰` -/
theorem ser3 (hT : TkPos) (hR0 : NumR0) :
    ∃ f0 f, Ser (fun u => (2 - dk 1 * ‖1 - u‖) * yz ‖1 - u‖) f0 f ∧ f0 + err1 f ≤ 0.785755 := by
  have hk := kap_bd; have hk0 := kap_pos; have hp := prods; have hS := kap_S; have hc := trig.2
  have hd := d1_bd; have hd0 := d1_pos
  have hkd : 0 ≤ kap * dk 1 := by positivity
  obtain ⟨hs, hb⟩ := ser_G (P := 4) (Q := -4 * (kap + dk 1)) (R := 4 * (kap * dk 1))
    (G := fun N => (2 - dk 1 * N) * yz N)
    (((continuous_const.sub (continuous_const.mul continuous_id)).mul yz_cont)) ph0_nn ph0_pi
    (fun φ hφ => by simp only []; rw [yz_in hφ]; unfold gq; ring)
    (fun φ hφ => by simp only []; rw [yz_out hφ]; ring)
    (B := kap + dk 1 + 2 * (kap * dk 1))
    (gq_end (by linear_combination (4 * dk 1 * Real.sin 0.835 - 4) * hS))
    (fun φ hφ => gq2_abs (by linarith) (by linarith) (by linarith) hφ)
  refine ⟨_, _, hs, ?_⟩
  have z1 : gq1 (-4 * (kap + dk 1)) (4 * (kap * dk 1)) ph0
      = -(2 * (kap * Real.cos 0.835) - 2 * (dk 1 * Real.cos 0.835)) := by
    rw [gq1_e]; linear_combination 4 * dk 1 * Real.cos 0.835 * hS
  have hC : 2 / Real.pi * (|gq1 (-4 * (kap + dk 1)) (4 * (kap * dk 1)) 0|
      + |gq1 (-4 * (kap + dk 1)) (4 * (kap * dk 1)) ph0|
      + ph0 * (kap + dk 1 + 2 * (kap * dk 1))) ≤ 8.20655 := by
    rw [z1, gq1_z, abs_neg, abs_of_nonpos (by linarith),
      abs_of_nonneg (by norm_num at hp ⊢; linarith)]
    refine two_div_pi_le ?_ (by norm_num)
    unfold ph0; norm_num at hk hp hd ⊢; linarith
  have he := err_y0 hT hR0 (C := 8.20655) (by norm_num)
    (f := fun k => 2 / Real.pi * cI 4 (-4 * (kap + dk 1)) (4 * (kap * dk 1)) ph0 k)
    fun k => (hb k).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have h0 : cI 4 (-4 * (kap + dk 1)) (4 * (kap * dk 1)) ph0 0 / Real.pi ≤ 0.777991 := by
    refine div_pi_le ?_ (by norm_num)
    rw [cI_zero, ph0_half, sin_ph0]
    have e : 4 * ph0 + 2 * (-4 * (kap + dk 1)) * (1 - Real.cos 0.835)
        + 4 * (kap * dk 1) * (ph0 - 2 * Real.sin 0.835 * Real.cos 0.835) / 2
        = 4 * ph0 - 8 * kap - 8 * dk 1 + 8 * (kap * Real.cos 0.835) + 4 * (dk 1 * Real.cos 0.835)
          + 2 * ph0 * (kap * dk 1) := by
      linear_combination (-4 * dk 1 * Real.cos 0.835) * hS
    rw [e]; unfold ph0; norm_num at hk hp hd ⊢; linarith
  norm_num at he h0 ⊢; linarith

/-- `2 - d₁N`, with the coefficients `d₁ d_k` -/
lemma ser4 : Ser (fun u => 2 - dk 1 * ‖1 - u‖) (2 - dk 1 * cc) (fun k => dk 1 * dk k) where
  summ := by
    refine (dk_hasSum.summable.mul_left (dk 1)).congr fun k => ?_
    rw [abs_of_nonneg (mul_nonneg d1_pos.le (dk_pos (by omega)).le)]
  has := fun u hu => by
    have := (eqN u hu).mul_left (dk 1)
    convert this using 1
    · funext k; ring
    · ring

end Hub

#print axioms Hub.trig
#print axioms Hub.ser1
#print axioms Hub.ser2
#print axioms Hub.ser3
#print axioms Hub.ser4
