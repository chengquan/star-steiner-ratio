/-
NumCell.lean: the functions of eq:C5 on one cell [a,b] against their chords (in t, or in z = t² for the Gaussians).
-/
import Sec5Def
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv

open Finset

namespace Hub.C5

/-- chord bound for `e^{-y}`: the loss is at most `u²/8` -/
lemma exp_low {u θ : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 - θ + θ * Real.exp (-u) - u ^ 2 / 8 ≤ Real.exp (-(θ * u)) := by
  have hc : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y => y ^ 2 / 2 - Real.exp (-y)) := by
    have d1 : ∀ y : ℝ, HasDerivAt (fun y => y ^ 2 / 2 - Real.exp (-y)) (y + Real.exp (-y)) y := fun y => by
      have h := ((hasDerivAt_pow 2 y).div_const 2).sub ((hasDerivAt_neg y).exp)
      convert h using 1; push_cast; ring
    have d2 : ∀ y : ℝ, HasDerivAt (fun y => y + Real.exp (-y)) (1 - Real.exp (-y)) y := fun y => by
      have h := (hasDerivAt_id y).add ((hasDerivAt_neg y).exp)
      convert h using 1; ring
    have e1 : deriv (fun y : ℝ => y ^ 2 / 2 - Real.exp (-y)) = fun y => y + Real.exp (-y) := funext fun y => (d1 y).deriv
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun y _ => (d1 y).differentiableAt.differentiableWithinAt)
      (by rw [e1]; exact fun y _ => (d2 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, e1, (d2 y).deriv]
    rw [interior_Ici] at hy
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Set.mem_Ioi.1 hy])
    linarith
  have h := hc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, neg_zero, Real.exp_zero] at h
  nlinarith [mul_nonneg (sq_nonneg (2 * θ - 1)) (sq_nonneg u)]

lemma exp_chord (κ a b : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp (κ * ((1 - θ) * a + θ * b)) ≤ (1 - θ) * Real.exp (κ * a) + θ * Real.exp (κ * b) := by
  have h := convexOn_exp.2 (Set.mem_univ (κ * a)) (Set.mem_univ (κ * b)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

/-- decreasing exponential -/
lemma exp_chord_low {κ a b θ : ℝ} (hκ : 0 ≤ κ) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Real.exp (-(κ * a)) + θ * Real.exp (-(κ * b)) - κ ^ 2 * (b - a) ^ 2 / 8 * Real.exp (-(κ * a))
      ≤ Real.exp (-(κ * ((1 - θ) * a + θ * b))) := by
  have h := mul_le_mul_of_nonneg_left (exp_low (mul_nonneg hκ (sub_nonneg.2 hab)) h0 h1) (Real.exp_pos (-(κ * a))).le
  rw [← Real.exp_add] at h
  have e1 : Real.exp (-(κ * b)) = Real.exp (-(κ * a)) * Real.exp (-(κ * (b - a))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : -(κ * ((1 - θ) * a + θ * b)) = -(κ * a) + -(θ * (κ * (b - a))) := by ring
  rw [e2, e1]; refine le_trans (le_of_eq ?_) h; ring

/-- increasing exponential -/
lemma exp_chord_low' {κ a b θ : ℝ} (hκ : 0 ≤ κ) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Real.exp (κ * a) + θ * Real.exp (κ * b) - κ ^ 2 * (b - a) ^ 2 / 8 * Real.exp (κ * b)
      ≤ Real.exp (κ * ((1 - θ) * a + θ * b)) := by
  have h := exp_chord_low (a := -b) (b := -a) (θ := 1 - θ) hκ (by linarith) (by linarith) (by linarith)
  have e1 : -(κ * -a) = κ * a := by ring
  have e2 : -(κ * -b) = κ * b := by ring
  have e3 : -(κ * ((1 - (1 - θ)) * -b + (1 - θ) * -a)) = κ * ((1 - θ) * a + θ * b) := by ring
  rw [e1, e2, e3] at h; refine le_trans (le_of_eq ?_) h; ring

lemma cosh_chord (κ a b : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.cosh (κ * ((1 - θ) * a + θ * b)) ≤ (1 - θ) * Real.cosh (κ * a) + θ * Real.cosh (κ * b) := by
  have h2 := exp_chord κ a b h0 h1
  have h3 := exp_chord (-κ) a b h0 h1
  simp only [neg_mul] at h3
  simp only [Real.cosh_eq]; linarith

lemma cosh_chord_low {κ a b θ : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2.9) (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Real.cosh (κ * a) + θ * Real.cosh (κ * b) - κ ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1)
      ≤ Real.cosh (κ * ((1 - θ) * a + θ * b)) := by
  have h2 := exp_chord_low' hκ hab h0 h1
  have h3 := exp_chord_low hκ hab h0 h1
  have h4 : Real.exp (κ * b) ≤ Real.exp (2.9 * b) := Real.exp_le_exp.2 (by nlinarith)
  have h5 : Real.exp (-(κ * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h6 : 0 ≤ κ ^ 2 * (b - a) ^ 2 / 8 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  have h8 := mul_le_mul_of_nonneg_left h5 h6
  simp only [Real.cosh_eq]; linarith

/-- `E(e^{-t}) e^{t/2} cosh(2.4 t)` -/
noncomputable def ff (t : ℝ) : ℝ := EE t * Real.cosh (2.4 * t)

lemma ff_eq {t : ℝ} (ht : 0 ≤ t) : ff t = Es (Real.exp (-t)) * ((Real.exp (2.9 * t) + Real.exp (-(1.9 * t))) / 2) := by
  unfold ff EE; rw [abs_of_nonneg ht, Real.cosh_eq, mul_assoc]; congr 1
  have e1 : Real.exp (2.9 * t) = Real.exp (t / 2) * Real.exp (2.4 * t) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(1.9 * t)) = Real.exp (t / 2) * Real.exp (-(2.4 * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

lemma ff_hasSum {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => an n ^ 2 / 2 * (Real.exp ((2.9 - 2 * n) * t) + Real.exp ((-1.9 - 2 * n) * t))) (ff t) := by
  have h := (E_summable (Real.exp_pos (-t)).le (Real.exp_le_one_iff.2 (by linarith))).hasSum.mul_right
    ((Real.exp (2.9 * t) + Real.exp (-(1.9 * t))) / 2)
  rw [ff_eq ht]
  convert h using 1
  funext n
  have e1 : Real.exp ((2.9 - 2 * n) * t) = Real.exp (-t) ^ (2 * n) * Real.exp (2.9 * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp ((-1.9 - 2 * n) * t) = Real.exp (-t) ^ (2 * n) * Real.exp (-(1.9 * t)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]; ring

lemma ff_chord {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ff ((1 - θ) * a + θ * b) ≤ (1 - θ) * ff a + θ * ff b := by
  have hb := ha.trans hab
  refine hasSum_le (fun n => ?_) (ff_hasSum (add_nonneg (mul_nonneg (sub_nonneg.2 h1) ha) (mul_nonneg h0 hb)))
    (((ff_hasSum ha).mul_left (1 - θ)).add ((ff_hasSum hb).mul_left θ))
  have h2 := exp_chord (2.9 - 2 * n) a b h0 h1
  have h3 := exp_chord (-1.9 - 2 * n) a b h0 h1
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (show 0 ≤ an n ^ 2 / 2 by positivity)
  refine h4.trans (le_of_eq ?_); ring

/-- the sign of a Boolean -/
def sg (s : Bool) : ℤ := if s then 1 else -1
lemma sg_abs (s : Bool) : |((sg s : ℤ) : ℝ)| = 1 := by cases s <;> simp [sg]

/-- the part of eq:C5 that is treated by chords in `t` -/
noncomputable def Tf (s1 s2 : Bool) (t : ℝ) : ℝ :=
  cc * Real.cosh (2.9 * t) - ff t - sg s1 * (lam * Real.cosh (1.9 * t)) - sg s2 * (1 / 4 * Real.cosh (0.9 * t))
/-- the Gaussian part, as a function of `z = t²` -/
noncomputable def Gf (s1 s2 : Bool) (l : List (ℕ × ℤ × ℤ)) (z : ℝ) : ℝ :=
  (l.map fun c => (sg s1 * la1 c + sg s2 * la2 c) * Real.exp (-(gmj c * z))).sum
noncomputable def Mg (l : List (ℕ × ℤ × ℤ)) (z : ℝ) : ℝ :=
  (l.map fun c => (|la1 c| + |la2 c|) * gmj c ^ 2 * Real.exp (-(gmj c * z))).sum

lemma sg_cosh (s : Bool) {κ m a b θ : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hκ2 : κ ≤ 2.9) (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * -(sg s * (m * Real.cosh (κ * a))) + θ * -(sg s * (m * Real.cosh (κ * b)))
      - m * (κ ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1)) ≤ -(sg s * (m * Real.cosh (κ * ((1 - θ) * a + θ * b)))) := by
  have h2 := mul_le_mul_of_nonneg_left (cosh_chord κ a b h0 h1) hm
  have h3 := mul_le_mul_of_nonneg_left (cosh_chord_low hκ hκ2 ha hab h0 h1) hm
  have h4 : 0 ≤ m * (κ ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1)) := by positivity
  cases s
  · have e : ((sg false : ℤ) : ℝ) = -1 := by simp [sg]
    rw [e]; linarith
  · have e : ((sg true : ℤ) : ℝ) = 1 := by simp [sg]
    rw [e]; linarith

theorem Tf_chord (s1 s2 : Bool) {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Tf s1 s2 a + θ * Tf s1 s2 b - 3 / 4 * (b - a) ^ 2 * (Real.exp (2.9 * b) + 1)
      ≤ Tf s1 s2 ((1 - θ) * a + θ * b) := by
  have h2 := ff_chord ha hab h0 h1
  have h3 := mul_le_mul_of_nonneg_left (cosh_chord_low (κ := 2.9) (by norm_num) le_rfl ha hab h0 h1) cc_pos.le
  have h4 := sg_cosh s1 (κ := 1.9) (m := lam) (by unfold lam; norm_num) (by norm_num) (by norm_num) ha hab h0 h1
  have h5 := sg_cosh s2 (κ := 0.9) (m := 1 / 4) (by norm_num) (by norm_num) (by norm_num) ha hab h0 h1
  have h6 : 0 ≤ (b - a) ^ 2 * (Real.exp (2.9 * b) + 1) := by positivity
  have h7 := mul_le_mul_of_nonneg_right cc_lt.le h6
  have h8 : cc * (2.9 ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1))
      + lam * (1.9 ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1))
      + 1 / 4 * (0.9 ^ 2 * (b - a) ^ 2 / 16 * (Real.exp (2.9 * b) + 1))
      ≤ 3 / 4 * (b - a) ^ 2 * (Real.exp (2.9 * b) + 1) := by
    unfold lam
    generalize (b - a) ^ 2 = H at *
    generalize Real.exp (2.9 * b) + 1 = Y at *
    linarith
  unfold Tf
  linarith

theorem Gf_chord (s1 s2 : Bool) (l : List (ℕ × ℤ × ℤ)) {a b θ : ℝ} (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Gf s1 s2 l a + θ * Gf s1 s2 l b - (b - a) ^ 2 / 8 * Mg l a ≤ Gf s1 s2 l ((1 - θ) * a + θ * b) := by
  induction l with
  | nil => simp [Gf, Mg]
  | cons c l ih =>
    have hg : 0 ≤ gmj c := by unfold gmj; positivity
    simp only [Gf, Mg, List.map_cons, List.sum_cons] at ih ⊢
    set μ : ℝ := sg s1 * la1 c + sg s2 * la2 c with hμ
    have hμ1 : |μ| ≤ |la1 c| + |la2 c| := by
      refine (abs_add _ _).trans ?_
      rw [abs_mul, abs_mul, sg_abs, sg_abs, one_mul, one_mul]
    have h2 : (1 - θ) * (μ * Real.exp (-(gmj c * a))) + θ * (μ * Real.exp (-(gmj c * b)))
        - (b - a) ^ 2 / 8 * ((|la1 c| + |la2 c|) * gmj c ^ 2 * Real.exp (-(gmj c * a)))
        ≤ μ * Real.exp (-(gmj c * ((1 - θ) * a + θ * b))) := by
      have hp : 0 ≤ (b - a) ^ 2 / 8 * (gmj c ^ 2 * Real.exp (-(gmj c * a))) := by positivity
      rcases le_total 0 μ with h | h
      · have h3 := mul_le_mul_of_nonneg_left (exp_chord_low hg hab h0 h1) h
        rw [abs_of_nonneg h] at hμ1
        have h4 := mul_le_mul_of_nonneg_right hμ1 hp
        linarith
      · have h3 := exp_chord (-gmj c) a b h0 h1
        simp only [neg_mul] at h3
        have h3 := mul_le_mul_of_nonpos_left h3 h
        have h4 := mul_nonneg ((abs_nonneg μ).trans hμ1) hp
        clear_value μ
        generalize Real.exp (-(gmj c * a)) = e1 at *
        generalize Real.exp (-(gmj c * b)) = e2 at *
        generalize Real.exp (-(gmj c * ((1 - θ) * a + θ * b))) = e3 at *
        generalize |la1 c| + |la2 c| = A at *
        calc _ = μ * ((1 - θ) * e1 + θ * e2) - A * ((b - a) ^ 2 / 8 * (gmj c ^ 2 * e1)) := by ring
          _ ≤ μ * ((1 - θ) * e1 + θ * e2) := sub_le_self _ h4
          _ ≤ _ := h3
    linarith

lemma cell_aux {P R Ga Gb Gt Qa Qb Qt Ta Tb Tt θ η d D ε κ : ℝ} (k0 : 0 ≤ θ) (k1 : θ ≤ 1) (m0 : 0 ≤ θ - η)
    (m1 : θ - η ≤ κ) (hD : D = d * κ) (hd0 : 0 ≤ d) (hd : Gb - Qb - (Ga - Qa) ≤ d)
    (hT : (1 - θ) * Ta + θ * Tb - P ≤ Tt) (hG : (1 - η) * Ga + η * Gb - R ≤ Gt) (q : Qt = (1 - η) * Qa + η * Qb)
    (hA : P + R + D ≤ Ta + Ga - Qa + ε) (hB : P + R + D ≤ Tb + Gb - Qb + ε) : 0 ≤ Tt + Gt - Qt + ε := by
  have n1 : (θ - η) * (Gb - Qb - (Ga - Qa)) ≤ D := by
    calc _ ≤ (θ - η) * d := mul_le_mul_of_nonneg_left hd m0
      _ ≤ κ * d := mul_le_mul_of_nonneg_right m1 hd0
      _ = _ := by rw [hD]; ring
  have hA' := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 k1)
  have hB' := mul_le_mul_of_nonneg_left hB k0
  rw [q]; linarith

/-- the parameters of `t` and of `t²` on a cell -/
lemma cell_par {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : a ≤ t) (h2 : t ≤ b) :
    ∃ θ η : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧ t = (1 - θ) * a + θ * b ∧ t ^ 2 = (1 - η) * a ^ 2 + η * b ^ 2 ∧
      0 ≤ θ - η ∧ θ - η ≤ (b - a) / (4 * (a + b)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hs : 0 < a + b := by linarith
  have e : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
  have hz : 0 < b ^ 2 - a ^ 2 := by rw [e]; exact mul_pos hba hs
  have hta : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ha h1 2
  have htb : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha.trans h1) h2 2
  have hdiff : (t - a) / (b - a) - (t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) = (t - a) * (b - t) / ((b - a) * (a + b)) := by
    rw [e]; field_simp; ring
  refine ⟨(t - a) / (b - a), (t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2), div_nonneg (by linarith) hba.le, ?_,
    div_nonneg (by linarith) hz.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hba]; linarith
  · rw [div_le_one hz]; linarith
  · have : (t - a) / (b - a) * (b - a) = t - a := div_mul_cancel₀ _ hba.ne'
    linarith
  · have : (t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) * (b ^ 2 - a ^ 2) = t ^ 2 - a ^ 2 := div_mul_cancel₀ _ hz.ne'
    linarith
  · rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * ((t - a) * (b - t)) = (b - a) ^ 2 - (t - a - (b - t)) ^ 2 := by ring
    have h5 : 4 * ((t - a) * (b - t)) ≤ (b - a) ^ 2 := by rw [h4]; linarith [sq_nonneg (t - a - (b - t))]
    calc _ = 4 * ((t - a) * (b - t)) * (a + b) := by ring
      _ ≤ (b - a) ^ 2 * (a + b) := mul_le_mul_of_nonneg_right h5 hs.le
      _ = _ := by ring

/-- one cell: `Q = q0 + q1 t²` is linear in `t²` -/
theorem cell_nonneg (s1 s2 : Bool) (l : List (ℕ × ℤ × ℤ)) {a b t q0 q1 d ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : a ≤ t) (h2 : t ≤ b)
    (hd0 : 0 ≤ d)
    (hd : Gf s1 s2 l (b ^ 2) - (q0 + q1 * b ^ 2) - (Gf s1 s2 l (a ^ 2) - (q0 + q1 * a ^ 2)) ≤ d)
    (hA : 3 / 4 * (b - a) ^ 2 * (Real.exp (2.9 * b) + 1) + (b ^ 2 - a ^ 2) ^ 2 / 8 * Mg l (a ^ 2) + d * ((b - a) / (4 * (a + b)))
      ≤ Tf s1 s2 a + Gf s1 s2 l (a ^ 2) - (q0 + q1 * a ^ 2) + ε)
    (hB : 3 / 4 * (b - a) ^ 2 * (Real.exp (2.9 * b) + 1) + (b ^ 2 - a ^ 2) ^ 2 / 8 * Mg l (a ^ 2) + d * ((b - a) / (4 * (a + b)))
      ≤ Tf s1 s2 b + Gf s1 s2 l (b ^ 2) - (q0 + q1 * b ^ 2) + ε) :
    0 ≤ Tf s1 s2 t + Gf s1 s2 l (t ^ 2) - (q0 + q1 * t ^ 2) + ε := by
  obtain ⟨θ, η, k0, k1, j0, j1, kt, jt, m0, m1⟩ := cell_par ha hab h1 h2
  have hz : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
  have hT := Tf_chord s1 s2 ha hab.le k0 k1
  have hG := Gf_chord s1 s2 l hz j0 j1
  rw [← kt] at hT; rw [← jt] at hG
  exact cell_aux k0 k1 m0 m1 rfl hd0 hd hT hG (by rw [jt]; ring) hA hB

end Hub.C5

#print axioms Hub.C5.cell_nonneg
