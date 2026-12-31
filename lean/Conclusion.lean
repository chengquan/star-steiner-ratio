/-
Conclusion.lean: the numbers of Table tab:num give J < 0 unless G = U = q(O) = 0, and this is
impossible for distinct points; then the main theorem from two named hypotheses,
`EqN` (Fourier series of |1-e^{iφ}|) and `RingReduction` (Sections 3, 5, 6 and 8.1).
-/
import Outside
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Hub

/-- eq:N: `|1 - e^{iφ}| = c - ∑_{k≥1} d_k cos kφ`, with `z = e^{iφ}`, `cos kφ = Re z^k`. -/
def EqN : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => dk (k + 1) * (z ^ (k + 1)).re) (cc - ‖1 - z‖)

lemma dk_pos {k : ℕ} (hk : 1 ≤ k) : 0 < dk k := by
  unfold dk
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.pi_pos
  exact div_pos (by positivity) (by nlinarith)

namespace Cfg
variable {ι κ : Type} [Fintype ι] [Fintype κ] (C : Cfg ι κ)

/-- `H = ∑_{k≥2} d_k cos kφ` -/
lemma H_hasSum (hN : EqN) (i j : ι) : HasSum
    (fun k : ℕ => dk (k + 2) * ((C.e i ^ (k + 2)).re * (C.e j ^ (k + 2)).re
      + (C.e i ^ (k + 2)).im * (C.e j ^ (k + 2)).im)) (C.H i j) := by
  have h1 := norm_sq_eq (C.e j); rw [C.he] at h1
  have hc : C.e j * (starRingEnd ℂ) (C.e j) = 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]; linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]; ring
  set z := C.e i * (starRingEnd ℂ) (C.e j) with hz
  have hcn : ‖(starRingEnd ℂ) (C.e j)‖ = 1 := by rw [RCLike.norm_conj]; exact C.he j
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_mul, C.he, hcn, one_mul]
  have hpow : ∀ m : ℕ, (z ^ m).re
      = (C.e i ^ m).re * (C.e j ^ m).re + (C.e i ^ m).im * (C.e j ^ m).im := fun m => by
    rw [hz, mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hn : ‖1 - z‖ = C.N i j := by
    rw [hz, ← hc, ← sub_mul, norm_mul, hcn, mul_one, norm_sub_rev]; rfl
  have h := hN z hz1
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [sum_range_one, zero_add] at h2
  rw [hn, hpow 1, pow_one, pow_one] at h2
  convert h2 using 1
  funext k; rw [← hpow, show k + 1 + 1 = k + 2 by ring]

/-- The quadratic form of `H` as a sum of squares -/
lemma Qf_H_hasSum (hN : EqN) (v : ι → ℝ) : HasSum
    (fun k : ℕ => dk (k + 2) * ‖∑ i, v i • C.e i ^ (k + 2)‖ ^ 2) (Qf C.H v v) := by
  unfold Qf
  have h := hasSum_sum (s := univ) fun i (_ : i ∈ univ) =>
    hasSum_sum (s := univ) fun j (_ : j ∈ univ) => (C.H_hasSum hN i j).mul_left (v i * v j)
  convert h using 1
  funext k
  have hr : (∑ i, v i • C.e i ^ (k + 2)).re = ∑ i, v i * (C.e i ^ (k + 2)).re := by
    simp [Complex.re_sum]
  have hi : (∑ i, v i • C.e i ^ (k + 2)).im = ∑ i, v i * (C.e i ^ (k + 2)).im := by
    simp [Complex.im_sum]
  rw [norm_sq_eq, hr, hi, sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- `H` is positive semidefinite -/
theorem H_psd (hN : EqN) : PSD C.H := fun v =>
  (C.Qf_H_hasSum hN v).nonneg fun k => mul_nonneg (dk_pos (by omega)).le (sq_nonneg _)

/-- `G = 0` is impossible if the angles are distinct (the paper uses Wiener's theorem; here the
Vandermonde determinant is enough). -/
theorem G_pos (hN : EqN) (he : Function.Injective C.e) : 0 < C.G := by
  have hG : C.G = Qf C.H (fun i => C.q i * C.σ i) (fun i => C.q i * C.σ i) := by
    unfold Qf G EE; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hs := C.Qf_H_hasSum hN fun i => C.q i * C.σ i
  rw [← hG] at hs
  have hnn : ∀ k : ℕ, 0 ≤ dk (k + 2) * ‖∑ i, (C.q i * C.σ i) • C.e i ^ (k + 2)‖ ^ 2 :=
    fun k => mul_nonneg (dk_pos (by omega)).le (sq_nonneg _)
  refine lt_of_le_of_ne (hs.nonneg hnn) fun h0 => ?_
  rw [← h0] at hs
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 hs
  have hk : ∀ k : ℕ, ∑ i, (C.q i * C.σ i) • C.e i ^ (k + 2) = 0 := fun k => by
    have h1 : dk (k + 2) * ‖∑ i, (C.q i * C.σ i) • C.e i ^ (k + 2)‖ ^ 2 = 0 := congrFun hz k
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (dk_pos (by omega)).ne'
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  classical
  obtain ⟨i0⟩ := C.nonemp
  set m := Fintype.equivFin ι
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (f := fun a => C.e (m.symm a))
    (v := fun a => ((C.q (m.symm a) * C.σ (m.symm a) : ℝ) : ℂ) * C.e (m.symm a) ^ 2)
    (he.comp m.symm.injective) (fun k => by
      rw [← hk k, ← m.symm.sum_comp]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.real_smul]; ring)
  have h1 := congrFun hv (m i0)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (mul_pos (C.hq i0) (C.σ_pos i0)).ne' (by exact_mod_cast h1)
  · have := C.he i0
    rw [pow_eq_zero_iff two_ne_zero |>.1 h1, norm_zero] at this
    exact zero_ne_one this

/-- The numbers of Table tab:num (and `|q₂| ≤ 0.0024`, `μ̄ ≤ 4.1e-8` of Section 6).
`Es = E(s_*)`, `r5 = (r_N + cω)/(1-ω)`. -/
structure Numbers (Λ Es r5 : ℝ) : Prop where
  eps : ∀ Y, C.eps Y ≤ 0.3830
  ups : C.Ups ≤ 1.0086
  psi : C.Psi ≤ 0.5998
  lam : ∀ v : ι → ℝ, C.EE (fun i j => v i * v j * C.H i j) ≤ Λ * ∑ i, C.q i * v i ^ 2
  lam_le : Λ ≤ 0.1111
  q2 : ‖C.q2‖ ≤ 0.0024
  mub : C.mub ≤ 4.1e-8
  mean : ∀ k, ∑ Y, C.q Y * ‖C.Xo k - C.e Y‖ ≤ Es + r5
  gain : 0.01260 ≤ cc - Es
  loss5 : C.l5 r5 ≤ 0.00310
  loss7 : C.l7 ≤ 0.00175

lemma kap_le : kap ≤ 1.3502 := by
  have e1 : Real.sin 0.835 = 2 * Real.sin 0.4175 * Real.cos 0.4175 := by
    rw [← Real.sin_two_mul]; norm_num
  have e2 : Real.sin 0.4175 = 2 * Real.sin 0.20875 * Real.cos 0.20875 := by
    rw [← Real.sin_two_mul]; norm_num
  have e3 : Real.cos 0.4175 = 1 - 2 * Real.sin 0.20875 ^ 2 := by
    have := Real.cos_two_mul (0.20875 : ℝ)
    have h := Real.sin_sq_add_cos_sq (0.20875 : ℝ)
    rw [show (2 : ℝ) * 0.20875 = 0.4175 by norm_num] at this; linarith
  have h1 := abs_le.1 (Real.sin_bound (x := 0.20875) (by rw [abs_of_pos] <;> norm_num))
  have h2 := abs_le.1 (Real.cos_bound (x := 0.20875) (by rw [abs_of_pos] <;> norm_num))
  rw [abs_of_pos (a := (0.20875 : ℝ)) (by norm_num)] at h1 h2
  norm_num at h1 h2
  have s1 : (0.20713 : ℝ) ≤ Real.sin 0.20875 := by norm_num; linarith [h1.1]
  have s2 : Real.sin 0.20875 ≤ (0.20734 : ℝ) := by norm_num; linarith [h1.2]
  have s3 : (0.97811 : ℝ) ≤ Real.cos 0.20875 := by norm_num; linarith [h2.1]
  have s4 : (0.40519 : ℝ) ≤ Real.sin 0.4175 := by rw [e2]; nlinarith
  have s5 : (0.91402 : ℝ) ≤ Real.cos 0.4175 := by rw [e3]; nlinarith
  have s6 : (0.7407 : ℝ) ≤ Real.sin 0.835 := by rw [e1]; nlinarith
  unfold kap; rw [div_le_iff₀ (by linarith)]; linarith

lemma cc_gt' : 1.27323 < cc := by
  unfold cc; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d6]

variable {C} {Λ Es r5 : ℝ} (T : C.Numbers Λ Es r5)
include T

lemma z0_le' : C.z0 ≤ 1.00012 := by
  have h0 := C.us0; have h1 := C.hus
  have h2 : C.us ^ 2 / (1 - C.us) ^ 2 ≤ 0.00012 := by
    rw [div_le_iff₀ (by have := C.us1; exact pow_pos (by linarith) 2)]
    nlinarith
  unfold z0; linarith

lemma cG_neg : C.cG ≤ -0.0271 := by
  have h1 := z0_le' T; have h2 := T.psi; have h3 := C.z0_pos
  unfold cG aa; nlinarith

lemma sqrt_q2_le : √(1 + ‖C.q2‖) ≤ 1.0012 := by
  apply Real.sqrt_le_iff.2; constructor
  · norm_num
  · have := T.q2; have h : (1.0012 : ℝ) ^ 2 = 1.00240144 := by norm_num
    rw [h]; linarith

lemma sqrt_2mub_le : √(2 * C.mub) ≤ 0.00028637 := by
  apply Real.sqrt_le_iff.2; constructor
  · norm_num
  · have := T.mub; norm_num at this ⊢; linarith

lemma sqrt_mub_le : √C.mub ≤ 0.00020249 := by
  apply Real.sqrt_le_iff.2; constructor
  · norm_num
  · have := T.mub; norm_num at this ⊢; linarith

lemma z0_r_Ups : C.z0 * √(1 + ‖C.q2‖) * C.Ups ≤ 1.01 := by
  have h1 := z0_le' T; have h2 := sqrt_q2_le T; have h3 := T.ups
  have h4 := C.z0_pos.le
  calc _ ≤ 1.00012 * 1.0012 * 1.0086 :=
        mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)) h3 (Real.sqrt_nonneg _)
          (by norm_num)
    _ ≤ _ := by norm_num

lemma cU_neg : C.cU Λ ≤ -0.027 := by
  have hc := cc_pos; have hg := cc_gt'; have hl := cc_lt
  have h1 := z0_r_Ups T
  have h2 : C.z0 * kap ≤ 1.35037 := by
    calc _ ≤ 1.00012 * 1.3502 := mul_le_mul (z0_le' T) kap_le kap_pos.le (by norm_num)
      _ ≤ _ := by norm_num
  have h3 := T.lam_le; have h4 := T.q2; have h5 := sqrt_2mub_le T
  have e1 : C.z0 * dk 1 / cc * √(1 + ‖C.q2‖) * C.Ups
      = 2 / 3 * (C.z0 * √(1 + ‖C.q2‖) * C.Ups) := by rw [dk_one]; field_simp; ring
  have h6 : cc * ‖C.q2‖ ≤ 1.27325 * 0.0024 := mul_le_mul hl.le h4 (norm_nonneg _) (by norm_num)
  have h7 : cc * √(2 * C.mub) ≤ 1.27325 * 0.00028637 :=
    mul_le_mul hl.le h5 (Real.sqrt_nonneg _) (by norm_num)
  have e2 : C.cU Λ = -(cc / 2) - cc * 5.4 / 2 + 4.4 * (2 / 3) / 4 * (cc + cc * ‖C.q2‖)
      + 2 / 3 * (C.z0 * √(1 + ‖C.q2‖) * C.Ups) + 5.4 ^ 2 / (8 * 0.373) * Λ + C.z0 * kap
      + 7.4 * (2 / 3) * (cc * √(2 * C.mub)) := by
    unfold cU; rw [e1, dk_one]; unfold bet aa; ring
  rw [e2]; linarith

lemma loss6 : C.l6 ≤ 0.00141 := by
  have h1 := sqrt_mub_le T
  have h2 : cc * (1 + C.us) ≤ 1.27325 * 1.01077 :=
    mul_le_mul cc_lt.le (by linarith [C.hus]) (by linarith [C.us0]) (by norm_num)
  have h3 : cc * (1 + C.us) * √C.mub ≤ 1.27325 * 1.01077 * 0.00020249 :=
    mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by norm_num)
  have e : C.l6 = 5.4 * (cc * (1 + C.us) * √C.mub) := by unfold l6 bet; ring
  rw [e]; linarith

lemma loss8 : C.l8 ≤ 0.00129 := by
  have hc := cc_pos; have hz := C.z0_pos
  have hU0 : 0 ≤ C.Ups := Real.sqrt_nonneg _
  have h1 := sqrt_2mub_le T
  have h2 : cc * √(1 + ‖C.q2‖) ≤ 1.27325 * 1.0012 :=
    mul_le_mul cc_lt.le (sqrt_q2_le T) (Real.sqrt_nonneg _) (by norm_num)
  have h3 : C.z0 * C.Ups ≤ 1.00012 * 1.0086 := mul_le_mul (z0_le' T) T.ups hU0 (by norm_num)
  have e : C.l8 = √(2 * C.mub) * (7.4 / 3 * (cc * √(1 + ‖C.q2‖)) + 4 / 3 * (C.z0 * C.Ups)) := by
    unfold l8 bet; rw [dk_one]; field_simp; ring
  rw [e]
  have h4 : √(2 * C.mub) * (7.4 / 3 * (cc * √(1 + ‖C.q2‖)) + 4 / 3 * (C.z0 * C.Ups))
      ≤ 0.00028637 * (7.4 / 3 * (1.27325 * 1.0012) + 4 / 3 * (1.00012 * 1.0086)) :=
    mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
  refine h4.trans ?_
  norm_num

/-- `J ≤ -0.0271 G - 0.027 U - 0.005 q(O)` -/
theorem J_le_numbers (hN : EqN) : C.J ≤ -0.0271 * C.G - 0.027 * C.U - 0.005 * C.Qo := by
  have hH := C.H_psd hN
  have h := C.J_le (fun Y => (T.eps Y).trans (by unfold ebar; norm_num)) hH T.lam T.q2
    (T.ups.trans (by norm_num)) T.mean
  have hQ : 0 ≤ C.Qo := sum_nonneg fun k _ => (C.hqo k).le
  have h1 := mul_le_mul_of_nonneg_right (cG_neg T) (C.G_nonneg hH)
  have h2 := mul_le_mul_of_nonneg_right (cU_neg T) C.U_nonneg
  have h3 := mul_le_mul_of_nonneg_right
    (show -(cc - Es) + C.l5 r5 + C.l6 + C.l7 + C.l8 ≤ -0.005 by
      have := T.gain; have := T.loss5; have := loss6 T; have := T.loss7; have := loss8 T
      linarith) hQ
  linarith

/-- Section 8.3: a ring configuration of distinct points with these numbers has a site of the ring
with `δ < 0`. -/
theorem exists_del_neg (hN : EqN) (hX : Function.Injective C.X) : ∃ Y, C.del Y < 0 := by
  by_contra hcon
  push_neg at hcon
  have heps : ∀ Y, C.eps Y ≤ ebar := fun Y => (T.eps Y).trans (by unfold ebar; norm_num)
  have hJ : 0 ≤ C.J := sum_nonneg fun Y _ =>
    mul_nonneg (C.hq Y).le (mul_nonneg (C.W_pos heps Y).le (hcon Y))
  have h := J_le_numbers T hN
  have hQ : 0 ≤ C.Qo := sum_nonneg fun k _ => (C.hqo k).le
  have hG := C.G_nonneg (C.H_psd hN)
  have hU := C.U_nonneg
  have hU0 : C.U = 0 := by linarith
  have hG0 : C.G = 0 := by linarith
  have hmu : C.mu = 0 := by linarith [C.U_eq]
  have hσ : ∀ i, C.σ i = 1 := fun i => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (C.hq i).le (sq_nonneg (C.u i))).1 hmu i (mem_univ i)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (C.hq i).ne'
    · have := pow_eq_zero_iff two_ne_zero |>.1 h2
      unfold u at this; linarith
  have he : Function.Injective C.e := fun a b hab => hX (by unfold X; rw [hσ, hσ, hab])
  exact (C.G_pos hN he).ne' hG0

end Cfg

/-- What Sections 3, 5, 6 and 8.1 prove (with the computations of Table tab:comp): if `δ ≥ 0` at all
mirror points, then after scaling lengths by `l` and masses by `r` the points split into a ring
configuration and outer sites with the numbers of Table tab:num. -/
def RingReduction : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Fin n → ℂ) (q : Fin n → ℝ), Function.Injective X → (∀ i, X i ≠ 0) →
    (∀ i, 0 < q i) → ∑ i, q i • X i = 0 → (∀ i, 0 ≤ delta X q (X i)) →
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (C : Cfg ι κ) (f : ι ⊕ κ ≃ Fin n) (l r : ℝ),
      0 < l ∧ 0 < r ∧
      (∀ i, C.X i = l • X (f (Sum.inl i))) ∧ (∀ i, C.q i = r * q (f (Sum.inl i))) ∧
      (∀ k, C.Xo k = l • X (f (Sum.inr k))) ∧ (∀ k, C.qo k = r * q (f (Sum.inr k))) ∧
      ∃ Λ Es r5, C.Numbers Λ Es r5

/-- The main theorem from the two open hypotheses. -/
theorem mainTheorem_of_ringReduction (hN : EqN) (hR : RingReduction) : MainTheorem := by
  apply mainTheorem_of_mirror
  intro n hn X q hX hX0 hq hhub
  by_contra hcon
  push_neg at hcon
  obtain ⟨ι, κ, _, _, C, f, l, r, hl, hr, h1, h2, h3, h4, Λ, Es, r5, T⟩ :=
    hR n hn X q hX hX0 hq hhub hcon
  have hinj : Function.Injective C.X := fun a b hab => by
    rw [h1, h1] at hab
    have := f.injective (hX (smul_right_injective ℂ hl.ne' hab))
    exact Sum.inl.inj this
  obtain ⟨Y, hY⟩ := Cfg.exists_del_neg T hN hinj
  have hd : C.del Y = l * r * delta X q (X (f (Sum.inl Y))) := by
    rw [← delta_scale X q l r hl]
    unfold delta Phi Cfg.del
    rw [← f.sum_comp, ← f.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, ← h1, C.norm_X]
    simp only [← h1, ← h2, ← h3, ← h4]
    rw [C.hq1]; rfl
  rw [hd] at hY
  exact absurd hY (not_lt.2 (mul_nonneg (mul_pos hl hr).le (hcon _)))

end Hub

#print axioms Hub.Cfg.H_psd
#print axioms Hub.Cfg.G_pos
#print axioms Hub.Cfg.J_le_numbers
#print axioms Hub.Cfg.exists_del_neg
#print axioms Hub.mainTheorem_of_ringReduction
