/-
Config.lean: Section 6.2 (Lemma lem:outer with eq:C6) and Section 6.3 (normalisations): from the
measure ξ of Section 5 to the ring configuration `Cfg` with u_*, μ̄, s_*.
-/
import Const

open Finset
set_option linter.unusedVariables false

namespace Hub

/-- Numerical statement (prove.py D, `errd`): `r_N = 7.84e-4` bounds err₁ for the coefficients `d_k`. -/
def NumRN : Prop := err1 dk ≤ 7.84e-4

lemma pw417 : (0.0791 : ℝ) ≤ (0.417 : ℝ) ^ (2.9 : ℝ) := by
  have h0 : (0 : ℝ) ≤ (0.417 : ℝ) ^ (2.9 : ℝ) := Real.rpow_nonneg (by norm_num) _
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) h0 ?_
  rw [← Real.rpow_natCast ((0.417 : ℝ) ^ (2.9 : ℝ)), ← Real.rpow_mul (by norm_num),
    show (2.9 : ℝ) * ((10 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `(v - c + 1) v^{-M} ≤ 1.85`, with `v = e^t` -/
lemma max185 (t : ℝ) : Real.exp t - (cc - 1) ≤ 1.85 * Real.exp (Mx * t) := by
  have hv := Real.exp_pos t
  have hc := Cfg.cc_gt'
  rcases le_total (Real.exp t) (cc - 1) with h | h
  · have := Real.exp_pos (Mx * t); linarith
  have h1 : Real.exp (Mx * t) = Real.exp t ^ (2.9 : ℝ) := by
    rw [← Real.exp_mul, mul_comm]; rfl
  have h2 := one_add_mul_self_le_rpow_one_add (s := Real.exp t / 0.417 - 1)
    (by have : 0 ≤ Real.exp t / 0.417 := by positivity
        linarith) (p := 2.9) (by norm_num)
  rw [add_sub_cancel] at h2
  have h3 : Real.exp t ^ (2.9 : ℝ) = (0.417 : ℝ) ^ (2.9 : ℝ) * (Real.exp t / 0.417) ^ (2.9 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
  have h4 : (0.0791 : ℝ) * (Real.exp t / 0.417) ^ (2.9 : ℝ) ≤ Real.exp t ^ (2.9 : ℝ) := by
    rw [h3]; exact mul_le_mul_of_nonneg_right pw417 (Real.rpow_nonneg (by positivity) _)
  rw [h1]
  set v := Real.exp t
  set z := (v / 0.417) ^ (2.9 : ℝ)
  have h5 : v / 0.417 = v * (1000 / 417) := by norm_num; ring
  rw [h5] at h2
  norm_num at h2 h4 hc ⊢
  linarith

section
variable {ι : Type} [Fintype ι] {x t : ι → ℝ} {e : ι → ℂ} {D : ℕ → ℝ}

lemma exp_sub_one_le {t : ℝ} (h : |t| ≤ tau0) : |Real.exp t - 1| ≤ Real.exp tau0 * |t| := by
  refine (exp_chord tau0_pos h).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [div_le_iff₀ tau0_pos]
  have h1 : 1 - tau0 ≤ Real.exp (-tau0) := by linarith [Real.add_one_le_exp (-tau0)]
  have h2 : Real.exp (-tau0) * Real.exp tau0 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos tau0).le]

lemma norm_ring {a b : ℂ} (hb : ‖b‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖a - (r : ℝ) • b‖ = r * ‖1 - ((r⁻¹ : ℝ) : ℂ) * (a * (starRingEnd ℂ) b)‖ := by
  have hc := conj_mul_one hb
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : a - (r : ℝ) • b = -((r : ℂ) * b) * (1 - ((r⁻¹ : ℝ) : ℂ) * (a * (starRingEnd ℂ) b)) := by
    rw [Complex.real_smul]; push_cast
    have : (r : ℂ) * b * ((r : ℂ)⁻¹ * (a * (starRingEnd ℂ) b)) = a * (b * (starRingEnd ℂ) b) := by
      field_simp; ring
    linear_combination (-1 : ℂ) * this - a * hc
  rw [e, norm_mul, norm_neg, norm_mul, hb, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- Lemma lem:outer -/
theorem outer (hT : TkPos) (hRN : NumRN) (hx : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1)
    (he : ∀ i, ‖e i‖ = 1) (R : ThinRing x t e D)
    (hδ : ∀ Y, 0 ≤ ∑ i, x i * Real.exp (-(Mx * t i)) *
      (‖Real.exp (t i) • e i - Real.exp (t Y) • e Y‖ - cc * Real.exp (t Y))) :
    ∀ i, t i ≤ tau0 := by
  by_contra hcon; push_neg at hcon
  obtain ⟨i0, hi0⟩ := hcon
  -- any site with `ρ > e^{τ₀}` works; the paper takes the one with the largest `ρ`
  set r := Real.exp (t i0) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : 1 ≤ r := Real.one_le_exp (tau0_pos.le.trans hi0.le)
  set s := r⁻¹ with hs
  have hs0 : 0 ≤ s := inv_nonneg.2 hr0.le
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hsE : s ≤ Real.exp (-tau0) := by
    rw [hs, hr, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  set F : ι → ℝ := fun i => ‖1 - (s : ℂ) * (e i * (starRingEnd ℂ) (e i0))‖ with hF
  have hc0 : ‖(starRingEnd ℂ) (e i0)‖ = 1 := by rw [RCLike.norm_conj, he]
  have hu : ∀ i, ‖e i * (starRingEnd ℂ) (e i0)‖ = 1 := fun i => by rw [norm_mul, he, hc0, one_mul]
  have hsingle := single hT hx0 hx1 he R (ser_dist hs0 hs1) hc0
  have hmean := mean_le hx0 hx1 R.spread (f := F) (f0 := Es s) (r := 7.84e-4) (c' := cc)
    (fun i => dist_dev hs0 hs1 (hu i)) (hsingle.trans ((err1_dist hT hs0 hs1).trans hRN))
  set K := Real.exp (Mx * tau0) * Real.exp tau0 with hK
  have term : ∀ i, x i * Real.exp (-(Mx * t i)) *
      (‖Real.exp (t i) • e i - r • e i0‖ - cc * r) ≤
      r * (x i * gS (t i) * (F i - Es s) + x i * gS (t i) * (Es s - cc)
        + K * (x i * (if |t i| ≤ tau0 then |t i| else 0))
        + 1.85 * (x i * (if |t i| ≤ tau0 then 0 else 1))) := fun i => by
    have hxi := (hx i).le
    by_cases h : |t i| ≤ tau0
    · have hg : gS (t i) = Real.exp (-(Mx * t i)) := by unfold gS; rw [if_pos h]
      rw [if_pos h, if_pos h, hg]
      have h1 : ‖Real.exp (t i) • e i - r • e i0‖ ≤ r * F i + |Real.exp (t i) - 1| := by
        have e1 : Real.exp (t i) • e i - r • e i0
            = (e i - r • e i0) + (Real.exp (t i) - 1) • e i := by rw [sub_smul, one_smul]; ring
        rw [e1]; refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_ring (he i0) hr0)) ?_)
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      have h2 := exp_sub_one_le h
      have h3 : Real.exp (-(Mx * t i)) * |Real.exp (t i) - 1| ≤ K * |t i| := by
        rw [hK, mul_assoc]
        exact mul_le_mul (hg ▸ gS_le (t i)) h2 (abs_nonneg _) (Real.exp_pos _).le
      have h4 : K * |t i| ≤ r * (K * |t i|) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) (abs_nonneg _)) hr1
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hxi
      have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hxi (Real.exp_pos (-(Mx * t i))).le)
      linarith
    · have hg : gS (t i) = 0 := by unfold gS; rw [if_neg h]
      rw [if_neg h, if_neg h, hg]
      have h1 : ‖Real.exp (t i) • e i - r • e i0‖ ≤ Real.exp (t i) + r := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, he, he, mul_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg hr0.le]
      have h2 : Real.exp (t i) ≤ r * Real.exp (t i) := le_mul_of_one_le_left (Real.exp_pos _).le hr1
      have h3 : ‖Real.exp (t i) • e i - r • e i0‖ - cc * r ≤ r * (1.85 * Real.exp (Mx * t i)) := by
        have := mul_le_mul_of_nonneg_left (max185 (t i)) hr0.le
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hxi (Real.exp_pos (-(Mx * t i))).le)
      have h5 : Real.exp (-(Mx * t i)) * Real.exp (Mx * t i) = 1 := by rw [← Real.exp_add]; simp
      refine h4.trans (le_of_eq ?_)
      linear_combination x i * r * 1.85 * h5
  have hsum := (hδ i0).trans (sum_le_sum fun i _ => term i)
  rw [← mul_sum] at hsum
  have hsum2 := nonneg_of_mul_nonneg_right hsum hr0
  simp only [sum_add_distrib, ← mul_sum] at hsum2
  rw [← sum_mul univ (fun i => x i * gS (t i)) (Es s - cc)] at hsum2
  have hQ : 1 - om ≤ ∑ i, x i * gS (t i) := QS_ge hx0 hx1 R.spread
  have hg : 0.01285 ≤ cc - Es s := gain_out.trans
    (by linarith [Es_mono hs0 hsE (Real.exp_le_one_iff.2 (by linarith [tau0_pos]))])
  have h1 := abs_S hx0 hx1 R.spread
  have h2 := mass_O hx0 R.spread
  have h3 : K ≤ 1.0854 := by
    rw [hK, ← Real.exp_add]
    refine (exp_bds (by unfold Mx tau0; norm_num) (by unfold Mx tau0; norm_num)).2.trans ?_
    unfold Mx tau0; norm_num
  have hK0 : 0 ≤ K := by positivity
  have h4 : K * ∑ i, x i * (if |t i| ≤ tau0 then |t i| else 0) ≤ 1.0854 * 3.8729834e-4 :=
    (mul_le_mul_of_nonneg_left (h1.trans sqrtA_le) hK0).trans
      (mul_le_mul_of_nonneg_right h3 (by norm_num))
  have h5 : Asp / tau0 ^ 2 ≤ 3.401361e-4 := by unfold Asp tau0; norm_num
  have h6 := om_le
  have h7 : cc * om ≤ 1.27325 * 0.00149822 := mul_le_mul cc_lt.le h6 om_nonneg (by norm_num)
  have h8 : 0.01285 * (1 - 0.00149822) ≤ (cc - Es s) * ∑ i, x i * gS (t i) :=
    mul_le_mul hg (by linarith) (by norm_num) (by linarith)
  norm_num at h2 h4 h5 h7 h8 hmean hsum2
  linarith

end

/-- The data after Section 6.2. -/
structure Raw (ι : Type) [Fintype ι] where
  x : ι → ℝ
  t : ι → ℝ
  e : ι → ℂ
  D : ℕ → ℝ
  hx : ∀ i, 0 < x i
  hx1 : ∑ i, x i = 1
  he : ∀ i, ‖e i‖ = 1
  R : ThinRing x t e D
  bal : ∑ i, (x i * Real.exp (-(Mx * t i))) • (Real.exp (t i) • e i) = 0
  out : ∀ i, t i ≤ tau0

namespace Raw
variable {ι : Type} [Fintype ι] (W : Raw ι)

lemma hx0 (i : ι) : 0 ≤ W.x i := (W.hx i).le
/-- the sites of the ring, and the others -/
abbrev Si : Type := {i : ι // |W.t i| ≤ tau0}
abbrev Oi : Type := {i : ι // ¬ |W.t i| ≤ tau0}
noncomputable instance : Fintype W.Si := by classical exact Subtype.fintype _
noncomputable instance : Fintype W.Oi := by classical exact Subtype.fintype _

noncomputable def Q : ℝ := QS W.x W.t
lemma Q_pos : 0 < W.Q := QS_pos W.hx0 W.hx1 W.R.spread
lemma Q_ge : 1 - om ≤ W.Q := QS_ge W.hx0 W.hx1 W.R.spread

noncomputable def qr (i : ι) : ℝ := W.x i * Real.exp (-(Mx * W.t i)) / W.Q
lemma qr_pos (i : ι) : 0 < W.qr i := div_pos (mul_pos (W.hx i) (Real.exp_pos _)) W.Q_pos

/-- sums over the ring as sums over all sites with the density `1_S ρ^{-M}` -/
lemma sumS {E : Type} [AddCommGroup E] [Module ℝ E] (h : ι → E) :
    ∑ i : W.Si, W.qr i • h i = ∑ i, (W.x i * gS (W.t i) / W.Q) • h i := by
  classical
  have h1 := Finset.sum_subtype (F := W.instFintypeSi) (univ.filter fun i => |W.t i| ≤ tau0)
    (p := fun i => |W.t i| ≤ tau0) (by simp) (fun i => W.qr i • h i)
  rw [← h1, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold gS qr; split_ifs <;> simp
lemma sumS' (h : ι → ℝ) : ∑ i : W.Si, W.qr i * h i = (∑ i, W.x i * gS (W.t i) * h i) / W.Q := by
  have := W.sumS h
  simp only [smul_eq_mul] at this
  rw [this, sum_div]; exact sum_congr rfl fun i _ => by ring

lemma q_sum : ∑ i : W.Si, W.qr i = 1 := by
  have := W.sumS' fun _ => 1
  simp only [mul_one] at this
  rw [this]; exact div_self W.Q_pos.ne'

/-- old mean of `σ = √ρ` -/
noncomputable def nu : ℝ := ∑ i : W.Si, W.qr i * Real.exp (W.t i / 2)

lemma half_le {t : ℝ} (h : |t| ≤ tau0) :
    |Real.exp (t / 2) - 1| ≤ 1 / 2 * Real.exp (tau0 / 2) * |t| := by
  have h2 : |t / 2| ≤ tau0 / 2 := by rw [abs_div, abs_two]; linarith
  have h3 : 0 < tau0 / 2 := by linarith [tau0_pos]
  refine (exp_chord h3 h2).trans ?_
  rw [abs_div, abs_two]
  have h4 : (Real.exp (tau0 / 2) - 1) / (tau0 / 2) ≤ Real.exp (tau0 / 2) := by
    rw [div_le_iff₀ h3]
    have h1 : 1 - tau0 / 2 ≤ Real.exp (-(tau0 / 2)) := by linarith [Real.add_one_le_exp (-(tau0 / 2))]
    have h2 : Real.exp (-(tau0 / 2)) * Real.exp (tau0 / 2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (tau0 / 2)).le]
  have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ |t| / 2 by positivity)
  linarith

/-- `∫_S |t| dq ≤ e^{Mτ₀} √A/(1-ω)` -/
lemma q_abs : ∑ i : W.Si, W.qr i * |W.t i| ≤ Real.exp (Mx * tau0) * √Asp / (1 - om) := by
  rw [W.sumS' fun i => |W.t i|]
  have h : ∑ i, W.x i * gS (W.t i) * |W.t i| ≤ Real.exp (Mx * tau0) * √Asp := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_S W.hx0 W.hx1 W.R.spread) (Real.exp_pos _).le)
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (gS_le (W.t i)) (mul_nonneg (W.hx0 i) (abs_nonneg (W.t i)))
      linarith
    · unfold gS; rw [if_neg h]; simp
  exact div_helper om_lt W.Q_ge h (by positivity)

/-- `∫_S t² dq ≤ e^{Mτ₀} A/(1-ω)` -/
lemma q_sq : ∑ i : W.Si, W.qr i * W.t i ^ 2 ≤ Real.exp (Mx * tau0) * Asp / (1 - om) := by
  rw [W.sumS' fun i => W.t i ^ 2]
  have h : ∑ i, W.x i * gS (W.t i) * W.t i ^ 2 ≤ Real.exp (Mx * tau0) * Asp := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sq_S W.hx0 W.R.spread) (Real.exp_pos _).le)
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (gS_le (W.t i)) (mul_nonneg (W.hx0 i) (sq_nonneg (W.t i)))
      linarith
    · unfold gS; rw [if_neg h]; simp
  exact div_helper om_lt W.Q_ge h (by have := Asp_pos; positivity)

lemma nu_dev : |W.nu - 1| ≤ dst := by
  have e1 : W.nu - 1 = ∑ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]; rw [W.q_sum]; rfl
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i : W.Si, |W.qr i * (Real.exp (W.t i / 2) - 1)|
      ≤ 1 / 2 * Real.exp (tau0 / 2) * (W.qr i * |W.t i|) := fun i => by
    rw [abs_mul, abs_of_pos (W.qr_pos i)]
    have := mul_le_mul_of_nonneg_left (half_le i.2) (W.qr_pos i).le
    linarith
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left W.q_abs (by positivity)).trans (le_of_eq ?_)
  unfold dst
  rw [show (Mx + 1 / 2) * tau0 = tau0 / 2 + Mx * tau0 by ring, Real.exp_add]; ring

lemma nu_ge : 1 - dst ≤ W.nu := by linarith [(abs_le.1 W.nu_dev).1]
lemma nu_le : W.nu ≤ 1 + dst := by linarith [(abs_le.1 W.nu_dev).2]
lemma d_lt : 0 < 1 - dst := by have := dst_le; norm_num at this; linarith
lemma nu_pos : 0 < W.nu := d_lt.trans_le W.nu_ge

noncomputable def sg (i : ι) : ℝ := Real.exp (W.t i / 2) / W.nu

lemma sg_sq (i : ι) : W.sg i ^ 2 = Real.exp (W.t i) / W.nu ^ 2 := by
  unfold sg; rw [div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

lemma sg_sum : ∑ i : W.Si, W.qr i * W.sg i = 1 := by
  have : ∑ i : W.Si, W.qr i * W.sg i = W.nu / W.nu := by
    unfold sg; rw [show W.nu / W.nu = (∑ i : W.Si, W.qr i * Real.exp (W.t i / 2)) / W.nu from rfl, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [this, div_self W.nu_pos.ne']

lemma sg_dev (i : W.Si) : |W.sg i - 1| ≤ ust := by
  have h1 := (abs_le.1 i.2)
  have hn := W.nu_pos
  have hd := d_lt
  have hu : W.sg i ≤ Real.exp (tau0 / 2) / (1 - dst) :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [h1.2])) hd W.nu_ge
  have hl : Real.exp (-(tau0 / 2)) / (1 + dst) ≤ W.sg i :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith [h1.1])) hn W.nu_le
  rw [abs_le]; constructor
  · have := le_max_right (Real.exp (tau0 / 2) / (1 - dst) - 1) (1 - Real.exp (-(tau0 / 2)) / (1 + dst))
    unfold ust; linarith
  · have := le_max_left (Real.exp (tau0 / 2) / (1 - dst) - 1) (1 - Real.exp (-(tau0 / 2)) / (1 + dst))
    unfold ust; linarith

/-- `μ ≤ μ̄`: a variance is at most the second moment about any point -/
lemma mu_le : ∑ i : W.Si, W.qr i * (W.sg i - 1) ^ 2 ≤ mubar := by
  have hn := W.nu_pos
  have hd := d_lt
  have ho : 0 < 1 - om := by linarith [om_lt]
  have e1 : ∑ i : W.Si, W.qr i * (W.sg i - 1) ^ 2
      ≤ (∑ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - 1) ^ 2) / W.nu ^ 2 := by
    have a1 : ∑ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - 1) ^ 2
        = ∑ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - W.nu) ^ 2 + (W.nu - 1) ^ 2 := by
      have b1 : ∀ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - 1) ^ 2
          = W.qr i * (Real.exp (W.t i / 2) - W.nu) ^ 2
            + (2 * (W.nu - 1) * (W.qr i * Real.exp (W.t i / 2)) + (1 - W.nu ^ 2) * W.qr i) :=
        fun i => by ring
      rw [sum_congr rfl fun i _ => b1 i, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        W.q_sum, show (∑ i : W.Si, W.qr i * Real.exp (W.t i / 2)) = W.nu from rfl]
      ring
    rw [a1, le_div_iff₀ (pow_pos hn 2), sum_mul]
    have a2 : ∀ i : W.Si, W.qr i * (W.sg i - 1) ^ 2 * W.nu ^ 2
        = W.qr i * (Real.exp (W.t i / 2) - W.nu) ^ 2 := fun i => by
      unfold sg; field_simp
    rw [sum_congr rfl fun i _ => a2 i]; linarith [sq_nonneg (W.nu - 1)]
  have e2 : ∑ i : W.Si, W.qr i * (Real.exp (W.t i / 2) - 1) ^ 2
      ≤ 1 / 4 * Real.exp tau0 * (Real.exp (Mx * tau0) * Asp / (1 - om)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left W.q_sq (by positivity))
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (half_le i.2) 2
    rw [sq_abs, mul_pow, sq_abs, mul_pow, ← Real.exp_nat_mul] at h1
    have e3 : ((2 : ℕ) : ℝ) * (tau0 / 2) = tau0 := by push_cast; ring
    rw [e3] at h1
    have := mul_le_mul_of_nonneg_left h1 (W.qr_pos i).le
    linarith
  refine e1.trans ((div_le_div₀ (by have := Asp_pos; positivity) e2 (pow_pos hd 2)
    (pow_le_pow_left₀ hd.le W.nu_ge 2)).trans (le_of_eq ?_))
  unfold mubar
  rw [show (1 + Mx) * tau0 = tau0 + Mx * tau0 by ring, Real.exp_add]
  have h1 := ho.ne'; have h2 := hd.ne'
  field_simp; ring

/-- The configuration of Sections 6.3 and 7. -/
noncomputable def cfg : Cfg W.Si W.Oi where
  q i := W.qr i
  σ i := W.sg i
  e i := W.e i
  qo k := W.qr k
  Xo k := (1 / W.nu ^ 2 : ℝ) • (Real.exp (W.t k) • W.e k)
  us := ust
  mub := mubar
  so := sst
  hq i := W.qr_pos i
  hq1 := W.q_sum
  hσ1 := W.sg_sum
  he i := W.he i
  hus := ust_le
  hu i := W.sg_dev i
  hmub := W.mu_le
  hqo k := W.qr_pos k
  hso k := by
    have h1 : W.t k ≤ -tau0 := by
      by_contra h; push_neg at h; exact k.2 (abs_le.2 ⟨h.le, W.out k⟩)
    have hn := W.nu_pos; have hd := d_lt
    rw [norm_smul, norm_smul, W.he, mul_one, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_div, inv_mul_eq_div]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 h1) (pow_pos hd 2)
      (pow_le_pow_left₀ hd.le W.nu_ge 2)
  hso1 := sst_le.trans_lt (by norm_num)
  hub := by
    classical
    have key : ∀ i, W.qr i • ((W.sg i ^ 2 : ℝ) • W.e i) = (1 / (W.Q * W.nu ^ 2) : ℝ) •
        ((W.x i * Real.exp (-(Mx * W.t i))) • (Real.exp (W.t i) • W.e i)) := fun i => by
      rw [W.sg_sq, smul_smul, smul_smul, smul_smul]; congr 1
      unfold qr; have := W.Q_pos.ne'; have := W.nu_pos.ne'; field_simp
    have key2 : ∀ i, W.qr i • ((1 / W.nu ^ 2 : ℝ) • (Real.exp (W.t i) • W.e i))
        = W.qr i • ((W.sg i ^ 2 : ℝ) • W.e i) := fun i => by
      rw [W.sg_sq, smul_smul (1 / W.nu ^ 2)]; congr 2; ring
    simp only [key2]
    have h := (Equiv.sumCompl fun i => |W.t i| ≤ tau0).sum_comp
      fun i => W.qr i • ((W.sg i ^ 2 : ℝ) • W.e i)
    rw [Fintype.sum_sum_type] at h
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] at h
    refine Eq.trans ?_ (h.trans ?_)
    · congr!
    · simp only [key]; rw [← smul_sum, W.bal, smul_zero]

end Raw
end Hub

#print axioms Hub.max185
#print axioms Hub.outer
#print axioms Hub.Raw.mu_le
#print axioms Hub.Raw.cfg
