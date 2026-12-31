/-
Averages.lean: Section 5.2 and 5.3.  Definition of the numbers V_k, ℓ_k (four windows), the statement
`Section5` (eq:spread and eq:moments, exactly what the paper proves), and proofs of the averages
eq:single and eq:double with err₁, err₂.
-/
import Series
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset MeasureTheory
set_option linter.unusedVariables false

namespace Hub

/-! ### Constants of Table tab:par -/
noncomputable def eps0 : ℝ := 1.5e-8
noncomputable def Asp : ℝ := 1.5e-7
noncomputable def Mx : ℝ := 2.9
noncomputable def px : ℝ := 2.4
noncomputable def tau0 : ℝ := 0.021
/-- the cut `n₀` -/
def nz : ℕ := 200000
lemma nz_pos : 0 < nz := by unfold nz; norm_num
attribute [irreducible] nz

/-- `T_k(w)` of Section 3 with `p = 2.4` -/
noncomputable def Tk (k : ℕ) (w : ℝ) : ℝ :=
  ∑' n : ℕ, -2 * an n * an (n + k) *
    (((k : ℝ) - 1 / 2 + 2 * n - px) / (((k : ℝ) - 1 / 2 + 2 * n - px) ^ 2 + w ^ 2)
      + ((k : ℝ) - 1 / 2 + 2 * n + px) / (((k : ℝ) - 1 / 2 + 2 * n + px) ^ 2 + w ^ 2))

/-- the exponents `r` and widths `s₀` of the four windows -/
noncomputable def winr : Fin 4 → ℝ := ![0.4, 0.4, 0.4, 0.6]
noncomputable def wins : Fin 4 → ℝ := ![0.03, 0.06, 0.12, 0.03]
/-- `s_k = s₀ (k/61)^{-r}` -/
noncomputable def sk (w : Fin 4) (k : ℕ) : ℝ := wins w * ((k : ℝ) / 61) ^ (-winr w)

/-- `V_k` of eq:moments -/
noncomputable def Vk (w : Fin 4) (k : ℕ) : ℝ :=
  if k ≤ 2 then 50
  else if k ≤ 60 then ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) / Tk k x
  else √Real.pi * sk w k / (2 * Real.cos 0.0841)
    * (((k : ℝ) + 3 / 2 + px) ^ 4 + ((k : ℝ) + 3 / 2 + px) ^ 2 / sk w k ^ 2
        + 3 / (4 * sk w k ^ 4)) ^ (3 / 4 : ℝ)

/-- `ℓ_k` of eq:moments -/
noncomputable def lk (w : Fin 4) (k : ℕ) : ℝ :=
  if k ≤ 60 then 100 * Asp else min 1 (Asp * max 100 (1 / (2 * sk w k ^ 2)))

/-- Part of eq:C4 with Lemma lem:size: `T_k > 0` for `3 ≤ k ≤ 60`. -/
def TkPos : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 60 → ∀ w : ℝ, 0 < w → 0 < Tk k w

lemma eps0_pos : 0 < eps0 := by unfold eps0; norm_num
lemma Asp_pos : 0 < Asp := by unfold Asp; norm_num
lemma wins_pos (w : Fin 4) : 0 < wins w := by unfold wins; fin_cases w <;> norm_num
lemma sk_nonneg (w : Fin 4) (k : ℕ) : 0 ≤ sk w k :=
  mul_nonneg (wins_pos w).le (Real.rpow_nonneg (by positivity) _)

lemma Vk_nonneg (hT : TkPos) (w : Fin 4) (k : ℕ) : 0 ≤ Vk w k := by
  unfold Vk
  split_ifs with h1 h2
  · norm_num
  · refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    exact div_nonneg (Real.exp_pos _).le (hT k (by omega) h2 x hx).le
  · have h3 : 0 < Real.cos 0.0841 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h4 := sk_nonneg w k
    have h5 : 0 ≤ (k : ℝ) + 3 / 2 + px := by unfold px; positivity
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) h4) (by linarith))
      (Real.rpow_nonneg (by positivity) _)

lemma lk_nonneg (w : Fin 4) (k : ℕ) : 0 ≤ lk w k := by
  have := Asp_pos
  unfold lk; split_ifs
  · positivity
  · exact le_min (by norm_num) (mul_nonneg this.le (le_max_of_le_left (by norm_num)))

/-- eq:spread and eq:moments for the measure with masses `x_i` at `e^{t_i} e_i`. `D k` is `𝒟_{k+1}`. -/
structure ThinRing {ι : Type} [Fintype ι] (x t : ι → ℝ) (e : ι → ℂ) (D : ℕ → ℝ) : Prop where
  spread : ∑ i, x i * min (t i ^ 2) 0.01 ≤ Asp
  D_nonneg : ∀ k, 0 ≤ D k
  D_sum : ∀ K, ∑ k ∈ range K, D k ≤ eps0
  mom : ∀ (w : Fin 4) (k : ℕ), ‖∑ i, x i • e i ^ (k + 1)‖ ≤ √(Vk w (k + 1) * D k) + lk w (k + 1)

/-- **What Section 5 proves.**  If `δ ≥ 0` at all mirror points, lengths can be scaled by some `l`
(so that `t' = 0`) with: `ξ = ρ^M q`, normalised, satisfies eq:spread and eq:moments. -/
def Section5 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Fin n → ℂ) (q : Fin n → ℝ), Function.Injective X → (∀ i, X i ≠ 0) →
    (∀ i, 0 < q i) → ∑ i, q i • X i = 0 → (∀ i, 0 ≤ delta X q (X i)) →
    ∃ (l : ℝ) (D : ℕ → ℝ), 0 < l ∧
      ThinRing (fun i => (l * ‖X i‖) ^ Mx * q i / ∑ j, (l * ‖X j‖) ^ Mx * q j)
        (fun i => Real.log (l * ‖X i‖)) (fun i => (1 / ‖X i‖ : ℝ) • X i) D

/-! ### err₁ and err₂.  Coefficients `f k`, `k ≥ 1`; the value `f 0` is not used. -/
noncomputable def errW (w : Fin 4) (f : ℕ → ℝ) : ℝ :=
  √(eps0 * ∑ k ∈ range nz, f (k + 1) ^ 2 * Vk w (k + 1)) + ∑ k ∈ range nz, |f (k + 1)| * lk w (k + 1)
noncomputable def tailS (f : ℕ → ℝ) : ℝ := ∑' k, |f (k + nz + 1)|
/-- err₁ of eq:single -/
noncomputable def err1 (f : ℕ → ℝ) : ℝ := univ.inf' ⟨(0 : Fin 4), mem_univ _⟩ (fun w => errW w f) + tailS f
noncomputable def errV (w : Fin 4) (f : ℕ → ℝ) : ℝ :=
  2 * eps0 * (range nz).sup' ⟨0, mem_range.2 nz_pos⟩ (fun k => f (k + 1) * Vk w (k + 1))
    + 2 * ∑ k ∈ range nz, f (k + 1) * lk w (k + 1) ^ 2
/-- err₂ of eq:double -/
noncomputable def err2 (f : ℕ → ℝ) : ℝ := univ.inf' ⟨(0 : Fin 4), mem_univ _⟩ (fun w => errV w f) + tailS f

/-- `F(e^{iφ}) = f₀ + ∑_{k≥1} f_k cos kφ`, absolutely convergent -/
structure Ser (F : ℂ → ℝ) (f0 : ℝ) (f : ℕ → ℝ) : Prop where
  summ : Summable fun k => |f (k + 1)|
  has : ∀ u : ℂ, ‖u‖ = 1 → HasSum (fun k => f (k + 1) * (u ^ (k + 1)).re) (F u - f0)

section
variable {ι : Type} [Fintype ι] {x t : ι → ℝ} {e : ι → ℂ} {D : ℕ → ℝ}
  {F : ℂ → ℝ} {f0 : ℝ} {f : ℕ → ℝ}

lemma mom_le_one (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1) (k : ℕ) :
    ‖∑ i, x i • e i ^ k‖ ≤ 1 := by
  rw [← hx1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_pow, he, one_pow, mul_one, Real.norm_of_nonneg (hx i)]

/-- the main step of eq:single for one window -/
lemma weighted_le (hT : TkPos) (R : ThinRing x t e D) (w : Fin 4) (g : ℕ → ℝ) :
    ∑ k ∈ range nz, |g (k + 1)| * ‖∑ i, x i • e i ^ (k + 1)‖ ≤ errW w g := by
  have h1 : ∑ k ∈ range nz, |g (k + 1)| * ‖∑ i, x i • e i ^ (k + 1)‖
      ≤ ∑ k ∈ range nz, |g (k + 1)| * √(Vk w (k + 1) * D k)
        + ∑ k ∈ range nz, |g (k + 1)| * lk w (k + 1) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (R.mom w k) (abs_nonneg _)
  refine h1.trans (add_le_add_right ?_ _)
  apply Real.le_sqrt_of_sq_le
  have h2 : (∑ k ∈ range nz, |g (k + 1)| * √(Vk w (k + 1) * D k)) ^ 2
      ≤ (∑ k ∈ range nz, g (k + 1) ^ 2 * Vk w (k + 1)) * ∑ k ∈ range nz, D k := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro k _; exact mul_nonneg (sq_nonneg _) (Vk_nonneg hT w _)
    · intro k _; exact R.D_nonneg k
    · intro k _
      rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (Vk_nonneg hT w _) (R.D_nonneg k))]; ring
  have h3 : 0 ≤ ∑ k ∈ range nz, g (k + 1) ^ 2 * Vk w (k + 1) :=
    sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Vk_nonneg hT w _)
  calc _ ≤ _ := h2
    _ ≤ (∑ k ∈ range nz, g (k + 1) ^ 2 * Vk w (k + 1)) * eps0 :=
        mul_le_mul_of_nonneg_left (R.D_sum nz) h3
    _ = _ := mul_comm _ _

lemma tail_summable (h : Summable fun k => |f (k + 1)|) : Summable fun k => |f (k + nz + 1)| :=
  (summable_nat_add_iff nz).2 h

/-- eq:single -/
theorem single (hT : TkPos) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (R : ThinRing x t e D) (S : Ser F f0 f) {v : ℂ} (hv : ‖v‖ = 1) :
    |∑ i, x i * F (e i * v) - f0| ≤ err1 f := by
  have hu : ∀ i, ‖e i * v‖ = 1 := fun i => by rw [norm_mul, he, hv, one_mul]
  have h1 := hasSum_sum (s := univ) fun i (_ : i ∈ univ) => (S.has _ (hu i)).mul_left (x i)
  have e1 : ∑ i, x i * (F (e i * v) - f0) = ∑ i, x i * F (e i * v) - f0 := by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, hx1, one_mul]
  rw [e1] at h1
  set m : ℕ → ℝ := fun k => ‖∑ i, x i • e i ^ (k + 1)‖ with hm
  have hb : ∀ k, |∑ i, x i * (f (k + 1) * ((e i * v) ^ (k + 1)).re)| ≤ |f (k + 1)| * m k := fun k => by
    have e2 : ∑ i, x i * (f (k + 1) * ((e i * v) ^ (k + 1)).re)
        = f (k + 1) * (v ^ (k + 1) * ∑ i, x i • e i ^ (k + 1)).re := by
      rw [mul_sum, Complex.re_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_pow, mul_smul_comm, Complex.smul_re, smul_eq_mul, mul_comm (v ^ (k + 1))]; ring
    rw [e2, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_abs _).trans ?_) (abs_nonneg _)
    rw [← Complex.norm_eq_abs, norm_mul, norm_pow, hv, one_pow, one_mul]
  have hm1 : ∀ k, |f (k + 1)| * m k ≤ |f (k + 1)| := fun k =>
    mul_le_of_le_one_right (abs_nonneg _) (mom_le_one hx hx1 he _)
  have hs2 : Summable fun k => |f (k + 1)| * m k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (norm_nonneg _)) hm1 S.summ
  have h2 : |∑ i, x i * F (e i * v) - f0| ≤ ∑' k, |f (k + 1)| * m k := by
    rw [← h1.tsum_eq, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hs2.hasSum fun k => by rw [Real.norm_eq_abs]; exact hb k
  have h3 := sum_add_tsum_nat_add nz hs2
  have h4 : (∑' k, |f (k + nz + 1)| * m (k + nz)) ≤ tailS f :=
    tsum_le_tsum (fun k => hm1 (k + nz)) ((summable_nat_add_iff nz).2 hs2) (tail_summable S.summ)
  have h5 : ∑ k ∈ range nz, |f (k + 1)| * m k
      ≤ univ.inf' ⟨(0 : Fin 4), mem_univ _⟩ (fun w => errW w f) :=
    le_inf' _ _ fun w _ => weighted_le hT R w f
  unfold err1; linarith

lemma double_step {f V D m l B : ℝ} (hf : 0 ≤ f) (hV : 0 ≤ V) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (h : m ≤ √(V * D) + l) (hB : f * V ≤ B) : f * m ^ 2 ≤ 2 * B * D + 2 * (f * l ^ 2) := by
  have h8 := Real.sq_sqrt (mul_nonneg hV hD)
  have h9 : m ^ 2 ≤ 2 * (V * D) + 2 * l ^ 2 := by
    have := pow_le_pow_left₀ hm h 2
    nlinarith [sq_nonneg (√(V * D) - l)]
  have h10 := mul_le_mul_of_nonneg_left h9 hf
  have h11 := mul_le_mul_of_nonneg_right hB hD
  linarith

/-- eq:double -/
theorem double (hT : TkPos) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (R : ThinRing x t e D) (S : Ser F f0 f) (hf : ∀ k, 0 ≤ f (k + 1)) :
    ∑ i, ∑ j, x i * x j * F (e i * (starRingEnd ℂ) (e j)) ≤ f0 + err2 f := by
  have hu : ∀ i j, ‖e i * (starRingEnd ℂ) (e j)‖ = 1 := fun i j => by
    rw [norm_mul, he, RCLike.norm_conj, he, one_mul]
  have h1 := hasSum_sum (s := univ) fun i (_ : i ∈ univ) => hasSum_sum (s := univ)
    fun j (_ : j ∈ univ) => (S.has _ (hu i j)).mul_left (x i * x j)
  have e1 : ∑ i, ∑ j, x i * x j * (F (e i * (starRingEnd ℂ) (e j)) - f0)
      = ∑ i, ∑ j, x i * x j * F (e i * (starRingEnd ℂ) (e j)) - f0 := by
    simp only [mul_sub, sum_sub_distrib]
    simp only [← sum_mul, ← mul_sum, hx1, mul_one, one_mul]
  rw [e1] at h1
  set m : ℕ → ℝ := fun k => ‖∑ i, x i • e i ^ (k + 1)‖ with hm
  have e2 : ∀ k, ∑ i, ∑ j, x i * x j * (f (k + 1) * ((e i * (starRingEnd ℂ) (e j)) ^ (k + 1)).re)
      = f (k + 1) * m k ^ 2 := fun k => by
    have hr : (∑ i, x i • e i ^ (k + 1)).re = ∑ i, x i * (e i ^ (k + 1)).re := by simp [Complex.re_sum]
    have hi : (∑ i, x i • e i ^ (k + 1)).im = ∑ i, x i * (e i ^ (k + 1)).im := by simp [Complex.im_sum]
    simp only [hm]
    rw [norm_sq_eq, hr, hi, sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [e2] at h1
  have hm0 : ∀ k, 0 ≤ m k := fun k => norm_nonneg _
  have hm1 : ∀ k, m k ≤ 1 := fun k => mom_le_one hx hx1 he _
  have h3 := sum_add_tsum_nat_add nz h1.summable
  rw [h1.tsum_eq] at h3
  have h4 : (∑' k, f (k + nz + 1) * m (k + nz) ^ 2) ≤ tailS f := by
    refine tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff nz).2 h1.summable) (tail_summable S.summ)
    refine (mul_le_of_le_one_right (hf (k + nz)) (pow_le_one₀ (hm0 _) (hm1 _))).trans (le_abs_self _)
  have h5 : ∑ k ∈ range nz, f (k + 1) * m k ^ 2
      ≤ univ.inf' ⟨(0 : Fin 4), mem_univ _⟩ (fun w => errV w f) := by
    refine le_inf' _ _ fun w _ => ?_
    unfold errV
    set B := (range nz).sup' ⟨0, mem_range.2 nz_pos⟩ (fun k => f (k + 1) * Vk w (k + 1)) with hB
    have hB1 : ∀ k ∈ range nz, f (k + 1) * Vk w (k + 1) ≤ B := fun k hk =>
      le_sup' (fun k => f (k + 1) * Vk w (k + 1)) hk
    have hB0 : 0 ≤ B := (mul_nonneg (hf 0) (Vk_nonneg hT w _)).trans (hB1 0 (mem_range.2 nz_pos))
    have h6 : ∀ k ∈ range nz, f (k + 1) * m k ^ 2
        ≤ 2 * B * D k + 2 * (f (k + 1) * lk w (k + 1) ^ 2) := fun k hk => by
      exact double_step (hf k) (Vk_nonneg hT w (k + 1)) (R.D_nonneg k) (hm0 k) (R.mom w k) (hB1 k hk)
    refine (sum_le_sum h6).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (R.D_sum nz) hB0
    linarith
  unfold err2; linarith

/-- The double mean is also at most `f₀ + err₁` (used if some `f_k < 0`). -/
theorem double' (hT : TkPos) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (R : ThinRing x t e D) (S : Ser F f0 f) :
    ∑ i, ∑ j, x i * x j * F (e i * (starRingEnd ℂ) (e j)) ≤ f0 + err1 f := by
  rw [sum_comm]
  have h : ∀ j, ∑ i, x i * x j * F (e i * (starRingEnd ℂ) (e j)) ≤ x j * (f0 + err1 f) := fun j => by
    have h1 := (abs_le.1 (single hT hx hx1 he R S (v := (starRingEnd ℂ) (e j))
      (by rw [RCLike.norm_conj, he]))).2
    calc _ = x j * ∑ i, x i * F (e i * (starRingEnd ℂ) (e j)) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hx j)
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [← sum_mul, hx1, one_mul]
end

/-! ### comparison of error bounds -/
lemma err1_mono (hT : TkPos) {f g : ℕ → ℝ} (h : ∀ k, |f (k + 1)| ≤ |g (k + 1)|)
    (hg : Summable fun k => |g (k + 1)|) : err1 f ≤ err1 g := by
  have hf : Summable fun k => |f (k + 1)| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h hg
  refine add_le_add ?_ (tsum_le_tsum (fun k => h (k + nz)) (tail_summable hf) (tail_summable hg))
  refine le_inf' _ _ fun w hw => (inf'_le _ hw).trans ?_
  refine add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) eps0_pos.le))
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (lk_nonneg _ _))
  exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (h k)) (Vk_nonneg hT w _)

lemma err1_smul (hT : TkPos) {C : ℝ} (hC : 0 ≤ C) (f : ℕ → ℝ) :
    err1 (fun k => C * f k) ≤ C * err1 f := by
  unfold err1; rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · obtain ⟨w, hw, h⟩ := exists_mem_eq_inf' ⟨(0 : Fin 4), mem_univ _⟩ (fun w => errW w f)
    rw [h]; refine (inf'_le _ hw).trans (le_of_eq ?_)
    unfold errW; rw [mul_add]
    congr 1
    · have e : eps0 * ∑ k ∈ range nz, (C * f (k + 1)) ^ 2 * Vk w (k + 1)
          = C ^ 2 * (eps0 * ∑ k ∈ range nz, f (k + 1) ^ 2 * Vk w (k + 1)) := by
        simp only [mul_sum]; exact sum_congr rfl fun k _ => by ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
    · rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg hC]; ring
  · unfold tailS; rw [← tsum_mul_left]; congr 1; funext k; rw [abs_mul, abs_of_nonneg hC]

lemma err1_nonneg (hT : TkPos) (f : ℕ → ℝ) : 0 ≤ err1 f := by
  refine add_nonneg (le_inf' _ _ fun w _ => add_nonneg (Real.sqrt_nonneg _)
    (sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (lk_nonneg _ _))) (tsum_nonneg fun _ => abs_nonneg _)

/-! ### Two series used in Sections 6 and 7 -/
/-- `|1 - s e^{iφ}|` -/
lemma ser_dist {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Ser (fun u => ‖1 - (s : ℂ) * u‖) (Es s) (fun k => -bk k s) where
  summ := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
    rw [abs_neg, abs_of_nonneg (bk_nonneg (by omega) h0 h1)]; exact bk_le (by omega) h0 h1)
    dk_hasSum.summable
  has := fun u hu => by
    have := (series h0 h1 hu).neg
    convert this using 1
    · funext k; ring
    · ring

/-- The number `r_N` bounds err₁ for all functions of `ser_dist`. -/
lemma err1_dist (hT : TkPos) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    err1 (fun k => -bk k s) ≤ err1 dk := by
  have hd : ∀ k : ℕ, |dk (k + 1)| = dk (k + 1) := fun k => abs_of_pos (dk_pos (by omega))
  refine err1_mono hT (fun k => ?_) (by simpa only [hd] using dk_hasSum.summable)
  rw [abs_neg, abs_of_nonneg (bk_nonneg (by omega) h0 h1), hd]; exact bk_le (by omega) h0 h1

/-- the distance from its mean is at most `c` -/
lemma dist_dev {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    |‖1 - (s : ℂ) * u‖ - Es s| ≤ cc := by
  have h := (ser_dist h0 h1).has u hu
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded dk_hasSum fun k => ?_
  have h2 : |(u ^ (k + 1)).re| ≤ 1 := by
    refine (Complex.abs_re_le_abs _).trans ?_
    rw [← Complex.norm_eq_abs, norm_pow, hu, one_pow]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (bk_nonneg (by omega) h0 h1)]
  exact (mul_le_of_le_one_right (bk_nonneg (by omega) h0 h1) h2).trans (bk_le (by omega) h0 h1)

end Hub

#print axioms Hub.single
#print axioms Hub.double
#print axioms Hub.double'
#print axioms Hub.err1_dist
#print axioms Hub.dist_dev
