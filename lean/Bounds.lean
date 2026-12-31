/-
Bounds.lean: Section 8.1, first part.  eq:Sup and eq:Dbl for functions of N on the configuration,
the majorants (Poisson kernels with the certificate `poisson_certificate.txt`), eq:epsmax,
eq:epsmean and the double mean in item (vii).
-/
import Config

open Finset
set_option linter.unusedVariables false

namespace Hub

/-! ### Poisson kernels -/
/-- `(1-r²)/((1-r)²+r N²)` with `r = 1 - z` -/
noncomputable def poi (z N : ℝ) : ℝ := (1 - (1 - z) ^ 2) / (z ^ 2 + (1 - z) * N ^ 2)

lemma poi_hasSum {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun k : ℕ => 2 * (1 - z) ^ (k + 1) * (u ^ (k + 1)).re) (poi z ‖1 - u‖ - 1) := by
  set r := 1 - z with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hn : ‖(r : ℂ) * u‖ < 1 := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have h := ((hasSum_geometric_of_norm_lt_one hn).mul_left ((r : ℂ) * u)).mul_left 2
  have h2 := Complex.hasSum_re h
  have e1 := norm_sq_eq u
  rw [hu] at e1
  have e2 : ‖1 - u‖ ^ 2 = 2 - 2 * u.re := by
    rw [norm_sq_eq]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  have hD : z ^ 2 + r * ‖1 - u‖ ^ 2 = 1 - 2 * r * u.re + r ^ 2 := by rw [e2, hr]; ring
  have hD0 : 0 < 1 - 2 * r * u.re + r ^ 2 := by rw [← hD]; positivity
  convert h2 using 1
  · funext k
    rw [show (2 : ℂ) * ((r : ℂ) * u * ((r : ℂ) * u) ^ k) = ((2 * r ^ (k + 1) : ℝ) : ℂ) * u ^ (k + 1) by
      push_cast; ring, Complex.re_ofReal_mul]
  · have hN : Complex.normSq (1 - (r : ℂ) * u) = 1 - 2 * r * u.re + r ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-(r ^ 2)) * e1
    unfold poi
    rw [← hr, hD, show (2 : ℂ) * ((r : ℂ) * u * (1 - (r : ℂ) * u)⁻¹)
      = ((2 * r : ℝ) : ℂ) * (u * (1 - (r : ℂ) * u)⁻¹) by push_cast; ring, Complex.re_ofReal_mul,
      Complex.mul_re, Complex.inv_re, Complex.inv_im, hN]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have h3 := hD0.ne'
    field_simp
    linear_combination (-2 * r ^ 2) * e1

/-- sums over the list of pairs `(z, w)` -/
noncomputable def lsum (l : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ := (l.map fun p => p.2 * f p.1).sum
lemma lsum_cons (p : ℝ × ℝ) (l : List (ℝ × ℝ)) (f : ℝ → ℝ) :
    lsum (p :: l) f = p.2 * f p.1 + lsum l f := by simp [lsum]
lemma lsum_nil (f : ℝ → ℝ) : lsum [] f = 0 := by simp [lsum]
def Good (l : List (ℝ × ℝ)) : Prop := ∀ p ∈ l, 0 < p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2

lemma lsum_ser : ∀ (l : List (ℝ × ℝ)), Good l →
    Ser (fun u => lsum l fun z => poi z ‖1 - u‖) (lsum l fun _ => 1)
      (fun k => lsum l fun z => 2 * (1 - z) ^ k) ∧ ∀ k, 0 ≤ lsum l fun z => 2 * (1 - z) ^ k
  | [], _ => by
    refine ⟨⟨?_, fun u hu => ?_⟩, fun k => ?_⟩ <;> simp only [lsum_nil]
    · simpa using summable_zero
    · simpa using hasSum_zero
    · exact le_rfl
  | p :: l, hg => by
    obtain ⟨h0, h1, h2⟩ := hg p (List.mem_cons_self _ _)
    obtain ⟨ih, ih0⟩ := lsum_ser l fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hp : ∀ k, 0 ≤ p.2 * (2 * (1 - p.1) ^ k) := fun k =>
      mul_nonneg h2 (mul_nonneg zero_le_two (pow_nonneg (by linarith) _))
    refine ⟨⟨?_, fun u hu => ?_⟩, fun k => ?_⟩
    · have hgs : Summable fun k : ℕ => p.2 * (2 * (1 - p.1) ^ (k + 1)) :=
        (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by linarith)
          (by linarith : 1 - p.1 < 1))).mul_left 2).mul_left _
      refine (hgs.add ih.summ).congr fun k => ?_
      rw [lsum_cons, abs_of_nonneg (add_nonneg (hp _) (ih0 _)), abs_of_nonneg (ih0 _)]
    · have := ((poi_hasSum h0 h1 hu).mul_left p.2).add (ih.has u hu)
      convert this using 1
      · funext k; rw [lsum_cons]; ring
      · simp only [lsum_cons]; ring
    · rw [lsum_cons]; exact add_nonneg (hp k) (ih0 k)

/-- The certificate: `D ≥ 2 h_* v`, `A₀`, and the pairs `(1-r_j, w_j)`; in this order for
`v = u_*, τ₂, τ₁, 2u_*`. -/
noncomputable def cert : Fin 4 → ℝ × ℝ × List (ℝ × ℝ) := ![
  (0.0224, -0.011631166,
    [(0.009070481, 0.000723108), (0.01290644, 0.008300008), (0.018364648, 0.004168536), (0.026131163, 0.00403611), (0.037182184, 0.004292554), (0.052906745, 0.002901972), (0.075281313, 0.005107294), (0.107118216, 0.002180588), (0.15241913, 0.005760959), (0.216878063, 0.002270516), (0.308597052, 0.005956108), (0.439104531, 0.003461951), (0.62480438, 0.007144069), (0.88903777, 0.007432537)]),
  (0.00203, -0.001463975,
    [(0.004798423, 0.006738897), (0.092936329, 0.001491385), (0.249582719, 0.000520981), (0.40900537, 0.000733531), (0.670260318, 0.000639223), (0.95, 0.000982216)]),
  (0.0051, -0.002954111,
    [(0.00381542, 0.001470113), (0.005922746, 0.005487161), (0.034391093, 0.0021525), (0.053385916, 0.001447595), (0.12864359, 0.001899735), (0.199695776, 0.000790206), (0.30999137, 0.001310541), (0.481205219, 0.001490804), (0.746983578, 0.001694088), (0.95, 0.001277533)]),
  (0.0448, -0.028265672,
    [(0.00896, 0.000084935), (0.022840916, 0.010388127), (0.03120197, 0.014982502), (0.042623637, 0.001002325), (0.058226275, 0.014200508), (0.108656574, 0.013270102), (0.148430964, 0.001140708), (0.202765007, 0.012493538), (0.276988352, 0.002802776), (0.378381598, 0.01205319), (0.516890448, 0.006008032), (0.706101292, 0.014546713), (0.95, 0.015353078)])]
noncomputable def cD (m : Fin 4) : ℝ := (cert m).1
/-- the majorant as a function of `N`, its mean and its coefficients -/
noncomputable def mG (m : Fin 4) (N : ℝ) : ℝ := (cert m).2.1 + lsum (cert m).2.2 fun z => poi z N
noncomputable def m0 (m : Fin 4) : ℝ := (cert m).2.1 + lsum (cert m).2.2 fun _ => 1
noncomputable def mc (m : Fin 4) (k : ℕ) : ℝ := lsum (cert m).2.2 fun z => 2 * (1 - z) ^ k

lemma cert_good (m : Fin 4) : Good (cert m).2.2 := by
  unfold Good
  fin_cases m <;> simp only [cert, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
    norm_num

lemma mG_ser (m : Fin 4) : Ser (fun u => mG m ‖1 - u‖) (m0 m) (mc m) := by
  have h := (lsum_ser _ (cert_good m)).1
  refine ⟨h.summ, fun u hu => ?_⟩
  have := h.has u hu
  unfold mG m0; rw [add_sub_add_left_eq_sub]; exact this
lemma mc_nonneg (m : Fin 4) (k : ℕ) : 0 ≤ mc m k := (lsum_ser _ (cert_good m)).2 k

/-- `ȳ φ(v)` as a function of `N`, with `D = 2 h_* v` -/
noncomputable def Fm (D N : ℝ) : ℝ := (y0 - kap * N) * psi N D

/-- Numerical statement ("four majorants", Table tab:comp): the majorants lie above. -/
def NumMaj : Prop := ∀ m : Fin 4, ∀ N ∈ Set.Icc (0 : ℝ) 2, Fm (cD m) N ≤ mG m N

/-! ### closed expressions of Section 8.1 -/
noncomputable def hsx : ℝ := 1 / (1 - ust)
noncomputable def Thx : ℝ := 4 * (1 + ust) / cc
noncomputable def z0x : ℝ := 1 + ust ^ 2 / (1 - ust) ^ 2
noncomputable def C1x : ℝ := 2 * (1 + ust) * hsx + (sst + (1 + ust) ^ 2) * hsx ^ 2 + cc
/-- `Sup` and `Dbl` of the majorant number `m`, with `f_max = y₀` -/
noncomputable def Smaj (m : Fin 4) : ℝ := SupF (m0 m) (err1 (mc m)) y0
noncomputable def Dmaj (m : Fin 4) : ℝ := DblF (m0 m) (err2 (mc m)) y0
/-- right side of eq:epsmax -/
noncomputable def epsmax : ℝ :=
  hsx * (bet * ust + Thx * (Smaj 0 + Smaj 2 + y0 * mubar / 0.0025 ^ 2))
/-- `ε_m`, eq:epsmean -/
noncomputable def epsm : ℝ :=
  hsx * (bet * √mubar + 2 * Thx * (Dmaj 1 + √mubar / 0.001 * Smaj 1))

/-! ### φ -/
lemma psi_scale {N τ v : ℝ} (hτ : 0 < τ) (hv : 0 ≤ v) : psi N v ≤ psi N τ * (1 + v / τ) := by
  have h0 := psi_nonneg (N := N) hτ.le
  rcases le_total v τ with h | h
  · exact (psi_mono hv h).trans (le_mul_of_one_le_right h0 (by linarith [div_nonneg hv hτ.le]))
  · have h1 : psi N v ≤ v / √(τ ^ 2 + 4 * N ^ 2) := by
      unfold psi
      refine div_le_div_of_nonneg_left hv (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
      have := pow_le_pow_left₀ hτ.le h 2; linarith
    have h2 : v / √(τ ^ 2 + 4 * N ^ 2) = psi N τ * (v / τ) := by
      unfold psi; have := hτ.ne'; field_simp; ring
    rw [h2] at h1; linarith

namespace Raw
variable {ι : Type} [Fintype ι] (W : Raw ι)

lemma N_eq (i j : W.Si) : W.cfg.N i j = ‖1 - W.e i * (starRingEnd ℂ) (W.e j)‖ := by
  have h := norm_ring (a := W.e i) (W.he j) (r := 1) one_pos
  simp only [one_smul, inv_one, Complex.ofReal_one, one_mul] at h
  exact h

lemma unit_mul (i j : ι) : ‖W.e i * (starRingEnd ℂ) (W.e j)‖ = 1 := by
  rw [norm_mul, W.he, RCLike.norm_conj, W.he, one_mul]
lemma N_mem {u : ℂ} (hu : ‖u‖ = 1) : ‖1 - u‖ ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨norm_nonneg _, by have := norm_sub_le (1 : ℂ) u; rw [hu, norm_one] at this; linarith⟩

variable {F G : ℝ → ℝ} {g0 : ℝ} {g : ℕ → ℝ} {fm : ℝ}

/-- eq:Sup on the configuration, for `F ≤ G` with the series of `G` -/
theorem supQ (hT : TkPos) (S : Ser (fun u => G ‖1 - u‖) g0 g) (h0 : ∀ N ∈ Set.Icc (0 : ℝ) 2, 0 ≤ F N)
    (hfm : ∀ N ∈ Set.Icc (0 : ℝ) 2, F N ≤ fm) (hFG : ∀ N ∈ Set.Icc (0 : ℝ) 2, F N ≤ G N) (Y : W.Si) :
    ∑ X, W.cfg.q X * F (W.cfg.N X Y) ≤ SupF g0 (err1 g) fm := by
  have e1 : ∑ X, W.cfg.q X * F (W.cfg.N X Y)
      = ∑ i : W.Si, W.qr i * F ‖1 - W.e i * (starRingEnd ℂ) (W.e Y)‖ :=
    sum_congr rfl fun X _ => by rw [W.N_eq]; rfl
  rw [e1, W.sumS' fun i => F ‖1 - W.e i * (starRingEnd ℂ) (W.e Y)‖]
  refine Sup_le W.hx0 W.hx1 W.R.spread (fun i => h0 _ (N_mem (W.unit_mul i Y)))
    (fun i => hfm _ (N_mem (W.unit_mul i Y))) ?_
  have h1 := (abs_le.1 (single hT W.hx0 W.hx1 W.he W.R S (v := (starRingEnd ℂ) (W.e Y))
    (by rw [RCLike.norm_conj, W.he]))).2
  have h2 : ∑ i, W.x i * F ‖1 - W.e i * (starRingEnd ℂ) (W.e Y)‖
      ≤ ∑ i, W.x i * G ‖1 - W.e i * (starRingEnd ℂ) (W.e Y)‖ :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hFG _ (N_mem (W.unit_mul i Y))) (W.hx0 i)
  linarith

/-- eq:Dbl on the configuration, with a bound `r` for the error of the mean over `ξ × ξ` -/
theorem dblQ {r : ℝ} (hr : ∑ i, ∑ j, W.x i * W.x j * G ‖1 - W.e i * (starRingEnd ℂ) (W.e j)‖ ≤ g0 + r)
    (h0 : ∀ N ∈ Set.Icc (0 : ℝ) 2, 0 ≤ F N)
    (hfm : ∀ N ∈ Set.Icc (0 : ℝ) 2, F N ≤ fm) (hFG : ∀ N ∈ Set.Icc (0 : ℝ) 2, F N ≤ G N) :
    W.cfg.EE (fun i j => F (W.cfg.N i j)) ≤ DblF g0 r fm := by
  set f : ι → ι → ℝ := fun i j => F ‖1 - W.e i * (starRingEnd ℂ) (W.e j)‖ with hf
  have e1 : W.cfg.EE (fun i j => F (W.cfg.N i j))
      = (∑ i, ∑ j, (W.x i * gS (W.t i)) * (W.x j * gS (W.t j)) * f i j) / QS W.x W.t ^ 2 := by
    rw [Cfg.EE_iter]
    have a1 : ∀ i : W.Si, W.cfg.q i * ∑ j, W.cfg.q j * F (W.cfg.N i j)
        = W.qr i * ((∑ j, W.x j * gS (W.t j) * f i j) / W.Q) := fun i => by
      rw [← W.sumS' (f i)]
      show W.qr i * _ = _
      congr 1; exact sum_congr rfl fun j _ => by rw [W.N_eq]; rfl
    rw [sum_congr rfl fun i _ => a1 i, W.sumS' fun i => (∑ j, W.x j * gS (W.t j) * f i j) / W.Q]
    show _ = _ / W.Q ^ 2
    rw [sq, ← div_div]; congr 1; rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_div_assoc', mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [e1]
  refine Dbl_le W.hx0 W.hx1 W.R.spread (fun i j => h0 _ (N_mem (W.unit_mul i j)))
    (fun i j => hfm _ (N_mem (W.unit_mul i j))) (le_trans ?_ hr)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hFG _ (N_mem (W.unit_mul i j))) (mul_nonneg (W.hx0 i) (W.hx0 j))

/-! ### the majorants on the configuration -/
lemma ust_nonneg : 0 ≤ ust := by
  refine le_max_of_le_left (sub_nonneg.2 ?_)
  rw [le_div_iff₀ d_lt, one_mul]
  have := dst_nonneg
  have := Real.one_le_exp (show 0 ≤ tau0 / 2 by linarith [tau0_pos])
  linarith
lemma cD_pos (m : Fin 4) : 0 < cD m := by unfold cD cert; fin_cases m <;> norm_num
lemma ybar_nonneg {N : ℝ} (hN : N ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ y0 - kap * N := by
  nlinarith [two_kap_lt, kap_pos, hN.2]
lemma Fm_nonneg (m : Fin 4) : ∀ N ∈ Set.Icc (0 : ℝ) 2, 0 ≤ Fm (cD m) N := fun N hN =>
  mul_nonneg (ybar_nonneg hN) (psi_nonneg (cD_pos m).le)
lemma Fm_le (m : Fin 4) : ∀ N ∈ Set.Icc (0 : ℝ) 2, Fm (cD m) N ≤ y0 := fun N hN => by
  have h1 := mul_le_of_le_one_right (ybar_nonneg hN) (psi_le_one (N := N) (cD_pos m).le)
  have := mul_nonneg kap_pos.le hN.1
  unfold Fm; linarith

lemma Smaj_le (hT : TkPos) (hM : NumMaj) (m : Fin 4) (Y : W.Si) :
    ∑ X, W.cfg.q X * Fm (cD m) (W.cfg.N X Y) ≤ Smaj m :=
  W.supQ (F := Fm (cD m)) (G := mG m) hT (mG_ser m) (Fm_nonneg m) (Fm_le m) (hM m) Y
attribute [local irreducible] mG m0 mc err1 err2 y0 in
lemma Dmaj_le (hT : TkPos) (hM : NumMaj) (m : Fin 4) :
    W.cfg.EE (fun i j => Fm (cD m) (W.cfg.N i j)) ≤ Dmaj m := by
  have h1 : ∀ k, 0 ≤ mc m (k + 1) := fun k => mc_nonneg m (k + 1)
  have hr : ∑ i, ∑ j, W.x i * W.x j * mG m ‖1 - W.e i * (starRingEnd ℂ) (W.e j)‖
      ≤ m0 m + err2 (mc m) := by
    have h0 := double (F := fun u => mG m ‖1 - u‖) (f0 := m0 m) (f := mc m)
      hT W.hx0 W.hx1 W.he W.R (mG_ser m) h1
    exact h0
  have h := W.dblQ (F := Fm (cD m)) (G := mG m) (g0 := m0 m) (r := err2 (mc m)) (fm := y0) hr
    (Fm_nonneg m) (Fm_le m) (hM m)
  unfold Dmaj; exact h

lemma N_mem' (i j : W.Si) : W.cfg.N i j ∈ Set.Icc (0 : ℝ) 2 := ⟨W.cfg.N_nonneg i j, W.cfg.N_le i j⟩
lemma hs_eq : W.cfg.hs = hsx := rfl
lemma Th_eq : W.cfg.Th = Thx := rfl
lemma hsx_le : hsx ≤ 1.0109 := by
  have := ust_le; unfold hsx; rw [div_le_iff₀ (by norm_num at this ⊢; linarith)]
  norm_num at this ⊢; linarith
lemma hsx_pos : 0 < hsx := by
  have := ust_le; unfold hsx; exact one_div_pos.2 (by norm_num at this ⊢; linarith)

/-- `ȳ φ(v) ≤` the function of the certificate if `2 h_* v ≤ D` -/
lemma yph_le (m : Fin 4) {v : ℝ} (hv : 0 ≤ v) (hD : 2 * hsx * v ≤ cD m) (i j : W.Si) :
    W.cfg.yb i j * W.cfg.ph v i j ≤ Fm (cD m) (W.cfg.N i j) := by
  refine mul_le_mul_of_nonneg_left (psi_mono ?_ hD) (W.cfg.yb_nonneg i j)
  exact mul_nonneg (mul_nonneg zero_le_two hsx_pos.le) hv

lemma cD0 : 2 * hsx * ust ≤ cD 0 := by
  have h1 := hsx_le; have h2 := ust_le; have h3 := hsx_pos
  have : hsx * ust ≤ 1.0109 * 0.01077 := mul_le_mul h1 h2 ust_nonneg (by norm_num)
  show _ ≤ (0.0224 : ℝ); norm_num at this ⊢; linarith
lemma cD1 : 2 * hsx * 0.001 ≤ cD 1 := by
  have h1 := hsx_le; show _ ≤ (0.00203 : ℝ); norm_num at h1 ⊢; linarith
lemma cD2 : 2 * hsx * 0.0025 ≤ cD 2 := by
  have h1 := hsx_le; show _ ≤ (0.0051 : ℝ); norm_num at h1 ⊢; linarith
lemma cD3 : 2 * hsx * (2 * ust) ≤ cD 3 := by
  have h1 := hsx_le; have h2 := ust_le; have h3 := hsx_pos
  have : hsx * ust ≤ 1.0109 * 0.01077 := mul_le_mul h1 h2 ust_nonneg (by norm_num)
  show _ ≤ (0.0448 : ℝ); norm_num at this ⊢; linarith

lemma yb_symm (i j : W.Si) : W.cfg.yb i j = W.cfg.yb j i := by unfold Cfg.yb; rw [W.cfg.N_symm]
lemma ph_symm (v : ℝ) (i j : W.Si) : W.cfg.ph v i j = W.cfg.ph v j i := by
  unfold Cfg.ph; rw [W.cfg.N_symm]
lemma mub_eq : W.cfg.mub = mubar := rfl

/-- eq:epsmax -/
theorem eps_le (hT : TkPos) (hM : NumMaj) (Y : W.Si) : W.cfg.eps Y ≤ epsmax := by
  have hTh := W.cfg.Th_pos
  have hu : |W.cfg.u Y| ≤ ust := W.cfg.hu Y
  have s1 : ∑ X, W.cfg.q X * (W.cfg.yb Y X * W.cfg.ph |W.cfg.u Y| Y X) ≤ Smaj 0 := by
    refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (W.cfg.hq X).le)
      (W.Smaj_le hT hM 0 Y)
    rw [W.yb_symm, W.ph_symm]
    refine W.yph_le 0 (abs_nonneg _) (le_trans ?_ cD0) X Y
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg zero_le_two hsx_pos.le)
  have s2 : ∑ X, W.cfg.q X * (W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X)
      ≤ Smaj 2 + y0 * mubar / 0.0025 ^ 2 := by
    have t1 : ∀ X, W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X
        ≤ Fm (cD 2) (W.cfg.N X Y) + y0 / 0.0025 ^ 2 * W.cfg.u X ^ 2 := fun X => by
      have hF := Fm_nonneg 2 _ (W.N_mem' X Y)
      have hy := Cfg.y0_pos
      rcases le_total |W.cfg.u X| 0.0025 with h | h
      · rw [W.yb_symm, W.ph_symm]
        have := W.yph_le 2 (abs_nonneg _) (le_trans (mul_le_mul_of_nonneg_left h
          (mul_nonneg zero_le_two hsx_pos.le)) cD2) X Y
        have h2 : 0 ≤ y0 / 0.0025 ^ 2 * W.cfg.u X ^ 2 := by positivity
        linarith
      · have h1 : W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X ≤ y0 * 1 :=
          mul_le_mul (W.cfg.yb_le Y X) (W.cfg.ph_le_one (abs_nonneg _) Y X)
            (W.cfg.ph_nonneg (abs_nonneg _) Y X) hy.le
        have h2 : (0.0025 : ℝ) ^ 2 ≤ W.cfg.u X ^ 2 := by
          rw [← sq_abs (W.cfg.u X)]; exact pow_le_pow_left₀ (by norm_num) h 2
        have h3 : y0 ≤ y0 / 0.0025 ^ 2 * W.cfg.u X ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
          exact mul_le_mul_of_nonneg_left h2 hy.le
        linarith
    refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (t1 X) (W.cfg.hq X).le).trans ?_
    simp only [mul_add, sum_add_distrib]
    refine add_le_add (W.Smaj_le hT hM 2 Y) ?_
    have hmu : ∑ X, W.cfg.q X * W.cfg.u X ^ 2 ≤ mubar := W.cfg.hmub
    calc _ = y0 / 0.0025 ^ 2 * ∑ X, W.cfg.q X * W.cfg.u X ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun X _ => by ring
      _ ≤ y0 / 0.0025 ^ 2 * mubar :=
          mul_le_mul_of_nonneg_left hmu (by have := Cfg.y0_pos; positivity)
      _ = _ := by ring
  have s3 : ∑ X, W.cfg.q X * (W.cfg.yb Y X * (W.cfg.ph |W.cfg.u Y| Y X + W.cfg.ph |W.cfg.u X| Y X))
      ≤ Smaj 0 + Smaj 2 + y0 * mubar / 0.0025 ^ 2 := by
    simp only [mul_add, sum_add_distrib]; linarith
  unfold Cfg.eps epsmax
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left s3 hTh.le)) hsx_pos.le
  exact mul_le_mul_of_nonneg_left hu Cfg.bet_pos.le

/-- eq:epsmean -/
theorem epsm_le (hT : TkPos) (hM : NumMaj) : ∑ Y, W.cfg.q Y * W.cfg.eps Y ≤ epsm := by
  have hTh := W.cfg.Th_pos
  have hu := W.cfg.E_abs_u
  rw [W.mub_eq] at hu
  have hS0 : 0 ≤ Smaj 1 := by
    obtain ⟨Y⟩ := W.cfg.nonemp
    exact (sum_nonneg fun X _ => mul_nonneg (W.cfg.hq X).le (Fm_nonneg 1 _ (W.N_mem' X Y))).trans
      (W.Smaj_le hT hM 1 Y)
  have s1 : W.cfg.EE (fun Y X => W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X)
      ≤ Dmaj 1 + √mubar / 0.001 * Smaj 1 := by
    have t1 : ∀ Y X, W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X
        ≤ Fm (cD 1) (W.cfg.N Y X) + Fm (cD 1) (W.cfg.N Y X) * (|W.cfg.u X| / 0.001) := fun Y X => by
      have hs := hsx_pos
      have h1 := psi_scale (N := W.cfg.N Y X) (τ := 2 * hsx * 0.001) (v := 2 * hsx * |W.cfg.u X|)
        (by positivity) (by positivity)
      have e : 2 * hsx * |W.cfg.u X| / (2 * hsx * 0.001) = |W.cfg.u X| / 0.001 := by
        have := hs.ne'; rw [mul_div_mul_left _ _ (by positivity)]
      rw [e] at h1
      have h2 := W.yph_le 1 (v := 0.001) (by norm_num) cD1 Y X
      have h3 : W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X
          ≤ W.cfg.yb Y X * W.cfg.ph 0.001 Y X * (1 + |W.cfg.u X| / 0.001) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (W.cfg.yb_nonneg Y X)
      have h4 : 0 ≤ 1 + |W.cfg.u X| / 0.001 := by positivity
      have := mul_le_mul_of_nonneg_right h2 h4
      linarith
    refine (W.cfg.EE_mono t1).trans ?_
    rw [Cfg.EE_add]
    refine add_le_add (W.Dmaj_le hT hM 1) ?_
    rw [Cfg.EE_comm, Cfg.EE_iter]
    have t2 : ∀ X, W.cfg.q X * ∑ Y, W.cfg.q Y * (Fm (cD 1) (W.cfg.N Y X) * (|W.cfg.u X| / 0.001))
        ≤ W.cfg.q X * |W.cfg.u X| * (Smaj 1 / 0.001) := fun X => by
      have h1 := W.Smaj_le hT hM 1 X
      have h2 : ∑ Y, W.cfg.q Y * (Fm (cD 1) (W.cfg.N Y X) * (|W.cfg.u X| / 0.001))
          = (∑ Y, W.cfg.q Y * Fm (cD 1) (W.cfg.N Y X)) * (|W.cfg.u X| / 0.001) := by
        rw [sum_mul]; exact sum_congr rfl fun Y _ => by ring
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1
        (show 0 ≤ |W.cfg.u X| / 0.001 by positivity)) (W.cfg.hq X).le
      refine h3.trans (le_of_eq ?_); ring
    refine (sum_le_sum fun X _ => t2 X).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right hu (div_nonneg hS0 (by norm_num))).trans (le_of_eq ?_)
    ring
  have s2 : W.cfg.EE (fun Y X => W.cfg.yb Y X * W.cfg.ph |W.cfg.u Y| Y X)
      ≤ Dmaj 1 + √mubar / 0.001 * Smaj 1 := by
    rw [Cfg.EE_comm]
    refine le_trans (le_of_eq ?_) s1
    congr 1; funext i j; rw [W.yb_symm, W.ph_symm]
  have e1 : ∑ Y, W.cfg.q Y * W.cfg.eps Y = hsx * (bet * ∑ Y, W.cfg.q Y * |W.cfg.u Y|
      + Thx * (W.cfg.EE (fun Y X => W.cfg.yb Y X * W.cfg.ph |W.cfg.u Y| Y X)
        + W.cfg.EE (fun Y X => W.cfg.yb Y X * W.cfg.ph |W.cfg.u X| Y X))) := by
    rw [← Cfg.EE_add, Cfg.EE_iter, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    unfold Cfg.eps; rw [W.hs_eq, W.Th_eq]
    simp only [mul_add]; ring
  rw [e1]; unfold epsm
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu Cfg.bet_pos.le) ?_)
    hsx_pos.le
  have hTh' : 0 ≤ Thx := hTh.le
  nlinarith

/-- the double mean of item (vii) -/
theorem K7_le (hT : TkPos) (hM : NumMaj) : W.cfg.K7 ≤ Dmaj 3 := by
  refine le_trans (W.cfg.EE_mono fun i j => ?_) (W.Dmaj_le hT hM 3)
  exact W.yph_le 3 (mul_nonneg zero_le_two ust_nonneg) cD3 i j

end Raw
end Hub

#print axioms Hub.mG_ser
#print axioms Hub.Raw.supQ
#print axioms Hub.Raw.dblQ
#print axioms Hub.Raw.eps_le
#print axioms Hub.Raw.epsm_le
#print axioms Hub.Raw.K7_le
