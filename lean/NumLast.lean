/-
NumLast.lean: proofs of `NumEps` (ε_Y ≤ 0.3830), `NumEm` (ε_m ≤ 0.09315) and `NumL7` (loss (vii) ≤ 0.00175)
from the values of err₁, err₂ in Sums.lean.
-/
import Sums
import Final

open Finset Real
set_option linter.unusedVariables false

namespace Hub

lemma ust_le2 : ust ≤ 0.010766 := by
  have h1 := dst_le; have h0 := dst_nonneg
  apply max_le
  · have h2 : Real.exp (tau0 / 2) ≤ 1.01055533 := by
      refine (exp_bds (by unfold tau0; norm_num) (by unfold tau0; norm_num)).2.trans ?_
      unfold tau0; norm_num
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    norm_num at h1 h2 ⊢; linarith
  · have h2 : 1 - tau0 / 2 ≤ Real.exp (-(tau0 / 2)) := by
      have := Real.add_one_le_exp (-(tau0 / 2)); linarith
    rw [sub_le_comm, le_div_iff₀ (by linarith)]
    refine le_trans ?_ h2; unfold tau0; norm_num at h1 ⊢; linarith

lemma mubar_le2 : mubar ≤ 4.078e-8 := by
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
    _ ≤ 4.078e-8 * (4 * (0.99850178 * 0.99979170 ^ 2)) := by unfold Asp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)
lemma sq_mubar : √mubar ≤ 2.01941e-4 := by
  apply Real.sqrt_le_iff.2; exact ⟨by norm_num, mubar_le2.trans (by norm_num)⟩

lemma hsx_le : hsx ≤ 1.01088318 := by
  have h := ust_le2
  unfold hsx; rw [div_le_iff₀ (by linarith)]; norm_num at h ⊢; linarith
lemma Thx_le : Thx ≤ 3.17541544 := by
  have h := ust_le2; have h0 := Raw.ust_nonneg
  have e : Thx = π * (1 + ust) := by unfold Thx cc; have := Real.pi_ne_zero; field_simp; ring
  rw [e]
  refine (mul_le_mul Real.pi_lt_d6.le (by linarith : 1 + ust ≤ 1 + 0.010766) (by linarith) (by norm_num)).trans ?_
  norm_num

lemma m0_vals : m0 0 = 0.052105144 ∧ m0 1 = 0.009642258 ∧ m0 2 = 0.016066165 ∧ m0 3 = 0.090060862 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold m0 lsum <;>
    simp only [cert, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> norm_num

lemma SupF_r {f0 r fm a v : ℝ} (h0 : 0 ≤ a) (h : f0 + r ≤ a) (hv : 1.06279278 * a ≤ v * (1 - 0.00149822)) (hv0 : 0 ≤ v) :
    SupF f0 r fm ≤ v := by
  have h1 := om_le
  unfold SupF; rw [div_le_iff₀ (by linarith [om_lt])]
  refine (min_le_right _ _).trans ?_
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (Mx * tau0)).le
  have h4 := mul_le_mul_of_nonneg_right exMt_le h0
  have h3 := mul_le_mul_of_nonneg_left h1 hv0
  linarith
lemma DblF_r {f0 r fm a v : ℝ} (h0 : 0 ≤ a) (h : f0 + r ≤ a) (hv : 1.06279278 ^ 2 * a ≤ v * (1 - 0.00149822) ^ 2) (hv0 : 0 ≤ v) :
    DblF f0 r fm ≤ v := by
  have h1 := om_le
  have hs2 : (1 - 0.00149822 : ℝ) ^ 2 ≤ (1 - om) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  unfold DblF; rw [div_le_iff₀ (pow_pos (by linarith [om_lt]) 2)]
  refine (min_le_right _ _).trans ?_
  have e : Real.exp (2 * (Mx * tau0)) = Real.exp (Mx * tau0) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (2 * (Mx * tau0))).le
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos (Mx * tau0)).le exMt_le 2) h0
  rw [← e] at h4
  have h3 := mul_le_mul_of_nonneg_left hs2 hv0
  linarith

lemma S0_le : Smaj 0 ≤ 0.0595586 :=
  SupF_r (a := 0.055955144) (by norm_num) (by rw [m0_vals.1]; have := e1_0; norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
lemma S1_le' : Smaj 1 ≤ 0.0166591 :=
  SupF_r (a := 0.015651258) (by norm_num) (by rw [m0_vals.2.1]; have := e1_1; norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
lemma S2_le : Smaj 2 ≤ 0.0229133 :=
  SupF_r (a := 0.021527165) (by norm_num) (by rw [m0_vals.2.2.1]; have := e1_2; norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
lemma D1_le' : Dmaj 1 ≤ 0.0109732 :=
  DblF_r (a := 0.009685678) (by norm_num) (by rw [m0_vals.2.1]; have := e2_1; norm_num at this ⊢; linarith) (by norm_num) (by norm_num)
lemma D3_le' : Dmaj 3 ≤ 0.0989174 :=
  DblF_le (a := 0.090104862) (by rw [m0_vals.2.2.2]; have := e2_3; norm_num at this ⊢; linarith) Cfg.y0_pos.le
    (by unfold y0 ebar; norm_num) (by norm_num)

lemma Thx_nn : 0 ≤ Thx := by
  have h0 := Raw.ust_nonneg; have h1 := cc_pos; unfold Thx; positivity

theorem numEps : NumEps := by
  unfold NumEps epsmax
  have h1 : Thx * (Smaj 0 + Smaj 2 + y0 * mubar / 0.0025 ^ 2) ≤ 3.17541544 * 0.1010024 := by
    refine (mul_le_mul_of_nonneg_left ?_ Thx_nn).trans (mul_le_mul_of_nonneg_right Thx_le (by norm_num))
    have a := S0_le; have b := S2_le; have c := mubar_le2
    unfold y0 ebar; norm_num at a b c ⊢; linarith
  have h2 : bet * ust ≤ 5.4 * 0.010766 := by unfold bet; exact mul_le_mul_of_nonneg_left ust_le2 (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add h2 h1) Raw.hsx_pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_right hsx_le (by norm_num)).trans ?_
  norm_num

theorem numEm : NumEm := by
  unfold NumEm epsm
  have hm := sq_mubar
  have h0 : 0 ≤ √mubar := Real.sqrt_nonneg _
  have h3 : √mubar / 0.001 * Smaj 1 ≤ 0.201941 * 0.0166591 := by
    refine (mul_le_mul_of_nonneg_left S1_le' (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    rw [div_le_iff₀ (by norm_num)]; refine hm.trans (by norm_num)
  have h1 : 2 * Thx * (Dmaj 1 + √mubar / 0.001 * Smaj 1) ≤ 2 * 3.17541544 * (0.0109732 + 0.201941 * 0.0166591) :=
    (mul_le_mul_of_nonneg_left (add_le_add D1_le' h3) (mul_nonneg zero_le_two Thx_nn)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Thx_le]) (by norm_num))
  have h2 : bet * √mubar ≤ 5.4 * 2.01941e-4 := by unfold bet; exact mul_le_mul_of_nonneg_left hm (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add h2 h1) Raw.hsx_pos.le).trans ?_
  refine (mul_le_mul_of_nonneg_right hsx_le (by norm_num)).trans ?_
  norm_num

theorem numL7 : NumL7 := by
  unfold NumL7
  have hu := ust_le2; have hu0 := Raw.ust_nonneg
  have hh := hsx_le; have hh0 := Raw.hsx_pos
  have s1 : √(2 * mubar) ≤ 2.8559e-4 := by
    apply Real.sqrt_le_iff.2; refine ⟨by norm_num, ?_⟩
    have := mubar_le2; norm_num at this ⊢; linarith
  have z1 : z0x ≤ 1.00011845 := by
    have e : z0x = 1 + (ust * hsx) ^ 2 := by unfold z0x hsx; rw [mul_one_div, div_pow]
    have h1 : ust * hsx ≤ 0.010766 * 1.01088318 := mul_le_mul hu hh hh0.le (by norm_num)
    have h2 := pow_le_pow_left₀ (mul_nonneg hu0 hh0.le) h1 2
    rw [e]; norm_num at h2 ⊢; linarith
  have z0 : 0 ≤ z0x := by unfold z0x; positivity
  have c1 : 1 / cc ≤ 0.78539825 := by
    unfold cc; rw [one_div_div, div_le_iff₀ (by norm_num)]; have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have t1 : 2 * z0x * (1 + ust) / cc * 1.0086 ≤ 2 * 1.00011845 * (1 + 0.010766) * 0.78539825 * 1.0086 := by
    have hc := cc_pos
    rw [div_eq_mul_one_div]; gcongr
  have C1 : C1x ≤ 5.362 := by
    have h1 : 2 * (1 + ust) * hsx ≤ 2 * (1 + 0.010766) * 1.01088318 := by gcongr
    have h2 : (sst + (1 + ust) ^ 2) * hsx ^ 2 ≤ (0.9796271 + (1 + 0.010766) ^ 2) * 1.01088318 ^ 2 := by
      have := sst_le; have := sst_nonneg; gcongr
    have h3 := cc_lt
    unfold C1x; norm_num at h1 h2 h3 ⊢; linarith
  have C0 : 0 ≤ C1x := by have := cc_pos; have := sst_nonneg; unfold C1x; positivity
  have q1 : √(y0 * Dmaj 3) ≤ 0.530025 := by
    apply Real.sqrt_le_iff.2; refine ⟨by norm_num, ?_⟩
    have := D3_le'; unfold y0 ebar; norm_num at this ⊢; linarith
  have t2 : Thx * C1x / 2 * √(y0 * Dmaj 3) ≤ 3.17541544 * 5.362 / 2 * 0.530025 := by
    have := Thx_le; have := Thx_nn; gcongr
  have p : 0 ≤ 2 * z0x * (1 + ust) / cc * 1.0086 + Thx * C1x / 2 * √(y0 * Dmaj 3) := by
    have := Thx_nn; have := cc_pos; positivity
  refine (mul_le_mul s1 (add_le_add t1 t2) p (by norm_num)).trans ?_
  norm_num

end Hub

#print axioms Hub.numEps
#print axioms Hub.numEm
#print axioms Hub.numL7
