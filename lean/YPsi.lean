/-
YPsi.lean: Section 8.1, "The numbers Υ and Ψ":  Υ ≤ 1.0086 and Ψ ≤ 0.5998 from r₀, r_N and
ε_m ≤ 0.09315 (the program proves ε_m ≤ 0.0931424).
-/
import YSer

open Finset
set_option linter.unusedVariables false

namespace Hub

namespace Raw
variable {ι : Type} [Fintype ι] (W : Raw ι)

section
variable (hT : TkPos) (hR0 : NumR0) (hRN : NumRN) (heps : ∀ Y, W.cfg.eps Y ≤ ebar)
  {E : ℝ} (hE : ∑ Y, W.cfg.q Y * W.cfg.eps Y ≤ E) (hE1 : E ≤ 0.09315)
include hT hR0

lemma D1_le : W.cfg.EE (fun i j => yz (W.cfg.N i j) ^ 2) ≤ 0.672730 := by
  obtain ⟨f0, f, hs, hf⟩ := ser1 hT hR0
  have h0 := double' hT W.hx0 W.hx1 W.he W.R hs
  refine (W.dblQ (F := fun N => yz N ^ 2) (G := fun N => yz N ^ 2) (fm := 4)
    h0 (fun N _ => sq_nonneg _)
    (fun N hN => ?_) (fun N _ => le_rfl)).trans
    (DblF_le hf (by norm_num) (by norm_num) (by norm_num))
  show yz N ^ 2 ≤ 4
  have h1 := yz_le hN.1; have h2 := yz_nonneg N; nlinarith

lemma S1_le (Y : W.Si) : ∑ X, W.cfg.q X * (4 * yz (W.cfg.N X Y)) ≤ 2.017730 := by
  obtain ⟨f0, f, hs, hf⟩ := ser2 hT hR0
  exact (W.supQ (F := fun N => 4 * yz N) (G := fun N => 4 * yz N) (fm := 8) hT hs
    (fun N _ => mul_nonneg (by norm_num) (yz_nonneg _))
    (fun N hN => by show 4 * yz N ≤ 8; have := yz_le hN.1; linarith) (fun N _ => le_rfl) Y).trans
    (SupF_le hf (by norm_num) (by norm_num) (by norm_num))

lemma D3_le : W.cfg.EE (fun i j => (2 - dk 1 * W.cfg.N i j) * yz (W.cfg.N i j)) ≤ 0.800147 := by
  obtain ⟨f0, f, hs, hf⟩ := ser3 hT hR0
  have h0 := double' hT W.hx0 W.hx1 W.he W.R hs
  have hd := d1_pos; have hd1 := d1_lt
  refine (W.dblQ (F := fun N => (2 - dk 1 * N) * yz N) (G := fun N => (2 - dk 1 * N) * yz N) (fm := 4)
    h0 (fun N hN => ?_)
    (fun N hN => ?_) (fun N _ => le_rfl)).trans
    (DblF_le hf (by norm_num) (by norm_num) (by norm_num))
  · exact mul_nonneg (by nlinarith [hN.2]) (yz_nonneg _)
  · have h1 := yz_le hN.1
    have h2 : 2 - dk 1 * N ≤ 2 := by linarith [mul_nonneg hd.le hN.1]
    have h3 := mul_le_mul h2 h1 (yz_nonneg N) (by norm_num)
    show (2 - dk 1 * N) * yz N ≤ 4; linarith

omit hR0 in
include hRN in
lemma S4_le (Y : W.Si) : ∑ X, W.cfg.q X * (2 - dk 1 * W.cfg.N X Y) ≤ 0.924300 := by
  have hd := d1_pos; have hd1 := d1_bd; have hc := Cfg.cc_gt'
  have h1 : err1 (fun k => dk 1 * dk k) ≤ dk 1 * 7.84e-4 :=
    (err1_smul hT hd.le dk).trans (mul_le_mul_of_nonneg_left hRN hd.le)
  refine (W.supQ (F := fun N => 2 - dk 1 * N) (G := fun N => 2 - dk 1 * N) (fm := 2) hT ser4
    (fun N hN => by show 0 ≤ 2 - dk 1 * N; nlinarith [hN.2, d1_lt])
    (fun N hN => by show 2 - dk 1 * N ≤ 2; linarith [mul_nonneg hd.le hN.1])
    (fun N _ => le_rfl) Y).trans
    (SupF_le (a := 0.919915) ?_ (by norm_num) (by norm_num) (by norm_num))
  have h2 : (0.8488261 : ℝ) * 1.27323 ≤ dk 1 * cc := mul_le_mul hd1.1 hc.le (by norm_num) hd.le
  norm_num at h1 h2 hd1 ⊢; linarith

omit hT hR0 in
lemma y_le_yz (i j : W.Si) : W.cfg.y i j ≤ yz (W.cfg.N i j) + 2 * W.cfg.eP i j := by
  have h1 := W.cfg.eP_nonneg i j
  have h2 := le_max_right 0 (2 - kap * W.cfg.N i j)
  have h3 := yz_nonneg (W.cfg.N i j)
  unfold Cfg.y; refine max_le (by linarith) ?_
  unfold yz; linarith

omit hT hR0 in
/-- `∬ ε_XY f(N) ≤ ∫ε · sup` -/
lemma eP_mean {f : ℝ → ℝ} {s : ℝ} (hs : ∀ Y, ∑ X, W.cfg.q X * f (W.cfg.N X Y) ≤ s) :
    W.cfg.EE (fun i j => W.cfg.eP i j * f (W.cfg.N i j)) ≤ (∑ Y, W.cfg.q Y * W.cfg.eps Y) * s := by
  have h1 : W.cfg.EE (fun i j => W.cfg.eP i j * f (W.cfg.N i j))
      = W.cfg.EE (fun i j => W.cfg.eps j * f (W.cfg.N i j)) := by
    have e1 : (fun i j => W.cfg.eP i j * f (W.cfg.N i j))
        = fun i j => 1 / 2 * (W.cfg.eps i * f (W.cfg.N i j)) + 1 / 2 * (W.cfg.eps j * f (W.cfg.N i j)) := by
      funext i j; unfold Cfg.eP; ring
    rw [e1, Cfg.EE_add, Cfg.EE_mul, Cfg.EE_mul, W.cfg.EE_comm fun i j => W.cfg.eps i * f (W.cfg.N i j)]
    have e2 : (fun i j => W.cfg.eps j * f (W.cfg.N j i)) = fun i j => W.cfg.eps j * f (W.cfg.N i j) := by
      funext i j; rw [W.cfg.N_symm]
    rw [e2]; ring
  rw [h1, Cfg.EE_comm, Cfg.EE_iter, sum_mul]
  refine sum_le_sum fun Y _ => ?_
  have h2 : ∑ X, W.cfg.q X * (W.cfg.eps Y * f (W.cfg.N X Y))
      = W.cfg.eps Y * ∑ X, W.cfg.q X * f (W.cfg.N X Y) := by
    rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs Y) (mul_nonneg (W.cfg.hq Y).le (W.cfg.eps_nonneg Y))

include heps hE hE1 in
/-- `Υ ≤ 1.0086` -/
theorem Ups_le : W.cfg.Ups ≤ 1.0086 := by
  unfold Cfg.Ups; apply Real.sqrt_le_iff.2; refine ⟨by norm_num, ?_⟩
  have hs := W.S1_le hT hR0
  have t : ∀ i j, W.cfg.y i j ^ 2 ≤ yz (W.cfg.N i j) ^ 2
      + (W.cfg.eP i j * (4 * yz (W.cfg.N i j)) + 1.68 * (W.cfg.eP i j * 1)) := fun i j => by
    have h1 := W.y_le_yz i j; have h2 := W.cfg.y_nonneg i j; have h3 := W.cfg.eP_nonneg i j
    have h4 : W.cfg.eP i j ≤ 0.42 := by
      have a := heps i; have b := heps j; unfold ebar at a b; unfold Cfg.eP; linarith
    have h5 := pow_le_pow_left₀ h2 h1 2
    have h6 := mul_le_mul_of_nonneg_left h4 h3
    norm_num at h6 ⊢; nlinarith
  refine (W.cfg.EE_mono t).trans ?_
  rw [Cfg.EE_add, Cfg.EE_add, Cfg.EE_mul]
  have a1 := W.D1_le hT hR0
  have a2 := W.eP_mean (f := fun N => 4 * yz N) hs
  have a3 := W.eP_mean (f := fun _ => 1) (s := 1) fun Y => by simp only [mul_one]; exact W.cfg.hq1.le
  have hE2 := hE.trans hE1
  have a4 := mul_le_mul_of_nonneg_right hE2 (show (0 : ℝ) ≤ 2.017730 by norm_num)
  norm_num at a1 a2 a3 a4 hE2 ⊢; linarith

include hRN hE hE1 in
/-- `Ψ ≤ 0.5998` -/
theorem Psi_le : W.cfg.Psi ≤ 0.5998 := by
  have hs := W.S4_le hT hRN
  have hd := d1_pos; have hd1 := d1_lt
  have t : ∀ i j, W.cfg.y i j * (2 - dk 1 * W.cfg.N i j)
      ≤ (2 - dk 1 * W.cfg.N i j) * yz (W.cfg.N i j)
        + 2 * (W.cfg.eP i j * (2 - dk 1 * W.cfg.N i j)) := fun i j => by
    have h1 : 0 ≤ 2 - dk 1 * W.cfg.N i j := by nlinarith [W.cfg.N_le i j]
    have := mul_le_mul_of_nonneg_right (W.y_le_yz i j) h1
    linarith
  have h1 := W.cfg.EE_mono t
  rw [Cfg.EE_add, Cfg.EE_mul] at h1
  have a1 := W.D3_le hT hR0
  have a2 := W.eP_mean (f := fun N => 2 - dk 1 * N) hs
  have hE2 := hE.trans hE1
  have a4 := mul_le_mul_of_nonneg_right hE2 (show (0 : ℝ) ≤ 0.924300 by norm_num)
  have hc := Cfg.cc_gt'
  have hc2 : (1.27323 : ℝ) ^ 2 ≤ cc ^ 2 := pow_le_pow_left₀ (by norm_num) hc.le 2
  unfold Cfg.Psi
  rw [one_div, inv_mul_le_iff₀ (pow_pos cc_pos 2)]
  norm_num at h1 a1 a2 a4 hc2 ⊢; linarith
end

end Raw
end Hub

#print axioms Hub.Raw.Ups_le
#print axioms Hub.Raw.Psi_le
