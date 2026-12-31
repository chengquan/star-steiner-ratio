/-
Sec5.lean: Section 5 of the paper: eq:mean, eq:free, eq:energy, eq:spread, eq:moments.
Main theorem `section5_of_num : NumC3 → NumC5 → Section5`.
-/
import Sec5Def

open Finset MeasureTheory Filter
open scoped Real

namespace Hub

/-! ### one pair: eq:pair -/

/-- `|1 - e^{-|d|} u| e^{|d|/2}` -/
noncomputable def Wd (d : ℝ) (u : ℂ) : ℝ := ‖1 - ((Real.exp (-|d|) : ℝ) : ℂ) * u‖ * Real.exp (|d| / 2)

lemma pair_aux {a b : ℝ} (h : a ≤ b) {x y : ℂ} (hy : ‖y‖ = 1) :
    ‖(Real.exp a : ℂ) * x - (Real.exp b : ℂ) * y‖
      = Real.exp ((a + b) / 2) * (‖1 - ((Real.exp (-|a - b|) : ℝ) : ℂ) * (x * (starRingEnd ℂ) y)‖ * Real.exp (|a - b| / 2)) := by
  have hyy := conj_mul_one hy
  have e1 : |a - b| = b - a := by rw [abs_of_nonpos (by linarith)]; ring
  have e2 : Real.exp a = Real.exp b * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : (Real.exp a : ℂ) * x - (Real.exp b : ℂ) * y
      = -((Real.exp b : ℝ) : ℂ) * y * (1 - ((Real.exp (-(b - a)) : ℝ) : ℂ) * (x * (starRingEnd ℂ) y)) := by
    rw [e2]; push_cast
    linear_combination (Complex.exp b * Complex.exp (-(b - a)) * x) * (-hyy)
  rw [e3, norm_mul, norm_mul, hy, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, e1]
  have e4 : Real.exp b = Real.exp ((a + b) / 2) * Real.exp ((b - a) / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [mul_one, e4]; ring

lemma pair_eq (a b : ℝ) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(Real.exp b : ℂ) * y - (Real.exp a : ℂ) * x‖
      = Real.exp ((a + b) / 2) * Wd (a - b) (x * (starRingEnd ℂ) y) := by
  unfold Wd
  rcases le_total a b with h | h
  · rw [norm_sub_rev, pair_aux h hy]
  · rw [pair_aux h hx, abs_sub_comm b a, add_comm b a]
    congr 2
    rw [← RCLike.norm_conj]; congr 1
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

lemma pair_series (d : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun k : ℕ => Bk (k + 1) d * (u ^ (k + 1)).re) (EE d - Wd d u) := by
  have hs1 : Real.exp (-|d|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg d])
  have h := (series (Real.exp_pos _).le hs1 hu).mul_right (Real.exp (|d| / 2))
  unfold EE Wd Bk
  convert h using 1
  · funext k; ring
  · ring

/-! ### forms -/
section
variable {ι : Type} [Fintype ι] {x t : ι → ℝ} {e : ι → ℂ}

lemma QF_add (K K' : ℝ → ℝ) (v t : ι → ℝ) (u : ι → ℂ) :
    QF (fun t => K t + K' t) v t u = QF K v t u + QF K' v t u := by
  unfold QF; simp only [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma QF_smul (c : ℝ) (K : ℝ → ℝ) (v t : ι → ℝ) (u : ι → ℂ) : QF (fun t => c * K t) v t u = c * QF K v t u := by
  unfold QF; simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- a double sum of a function of `t_i - t_j` -/
noncomputable def DS (x t : ι → ℝ) (f : ℝ → ℝ) : ℝ := ∑ i, ∑ j, x i * x j * f (t i - t j)

lemma DS_mono (hx : ∀ i, 0 ≤ x i) {f g : ℝ → ℝ} (h : ∀ d, f d ≤ g d) : DS x t f ≤ DS x t g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hx i) (hx j))

omit [Fintype ι] in
lemma unit_mul5 (he : ∀ i, ‖e i‖ = 1) (i j : ι) : ‖e i * (starRingEnd ℂ) (e j)‖ = 1 := by
  rw [norm_mul, he, RCLike.norm_conj, he, one_mul]

lemma QF_abs (hx : ∀ i, 0 ≤ x i) (he : ∀ i, ‖e i‖ = 1) (K : ℝ → ℝ) (k : ℕ) :
    -QF K x t (fun i => e i ^ k) ≤ DS x t (fun d => |K d|) := by
  unfold QF DS; rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx i) (hx j))
  have h1 : |(e i ^ k * (starRingEnd ℂ) (e j ^ k)).re| ≤ 1 := by
    refine (Complex.abs_re_le_abs _).trans ?_
    rw [← Complex.norm_eq_abs, map_pow, ← mul_pow, norm_pow, unit_mul5 he, one_pow]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- `D k = 𝒟_{k+1}` -/
noncomputable def Dk (x t : ι → ℝ) (e : ι → ℂ) (k : ℕ) : ℝ := QF (Pk (k + 1)) x t (fun i => e i ^ (k + 1))

/-- the sum over all waves -/
lemma waves (he : ∀ i, ‖e i‖ = 1) : HasSum (fun k : ℕ => QF (Kk (k + 1)) x t (fun i => e i ^ (k + 1)))
    (∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j))
      * (EE (t i - t j) - Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))))) := by
  unfold QF
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  have h := (pair_series (t i - t j) (unit_mul5 he i j)).mul_left (x i * x j * Real.cosh (px * (t i - t j)))
  convert h using 1
  · funext k; unfold Kk; rw [map_pow, ← mul_pow]; ring
  · ring

lemma D0_eq (hf : QF (fun d => Real.cosh (1.9 * d)) x t e = 0) :
    QF (Pk 1) x t (fun i => e i ^ 1) = QF (Kk 1) x t (fun i => e i ^ 1) + -QF Z1 x t (fun i => e i ^ 1) := by
  have hu : (fun i => e i ^ 1) = e := funext fun i => pow_one _
  have e1 : Pk 1 = fun d => Kk 1 d + ((-(1 - lam)) * Real.cosh (1.9 * d) + (-1) * Z1 d) := by
    funext d; rw [Pk_one]; unfold Z1; ring
  rw [hu, e1, QF_add, QF_add, QF_smul, QF_smul, hf]; ring

lemma D1_eq : QF (Pk 2) x t (fun i => e i ^ 2) = QF (Kk 2) x t (fun i => e i ^ 2) + -QF Z2 x t (fun i => e i ^ 2) := by
  have e2 : Pk 2 = fun d => Kk 2 d + (-1) * Z2 d := by
    funext d; rw [Pk_two]; unfold Z2; ring
  rw [e2, QF_add, QF_smul]; ring

lemma Dk_eq (hf : QF (fun d => Real.cosh (1.9 * d)) x t e = 0) (k : ℕ) :
    Dk x t e k = QF (Kk (k + 1)) x t (fun i => e i ^ (k + 1))
      + (if k = 0 then -QF Z1 x t (fun i => e i ^ 1) else 0)
      + (if k = 1 then -QF Z2 x t (fun i => e i ^ 2) else 0) := by
  unfold Dk
  match k with
  | 0 => rw [if_pos rfl, if_neg zero_ne_one, add_zero]; exact D0_eq hf
  | 1 => rw [if_neg one_ne_zero, if_pos rfl, add_zero]; exact D1_eq
  | k + 2 => rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero, Pk_high (by omega)]

lemma Z1_abs (d : ℝ) : |Z1 (|d|)| = |Z1 d| := by
  unfold Z1 F1 Fg; rw [sq_abs, show 1.9 * |d| = |1.9 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.9)], Real.cosh_abs]
lemma Z2_abs (d : ℝ) : |Z2 (|d|)| = |Z2 d| := by
  unfold Z2 F2 Fg; rw [sq_abs, show 0.9 * |d| = |0.9 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.9)], Real.cosh_abs]
lemma SS_abs (d : ℝ) : SS |d| = SS d := by
  unfold SS EE; rw [abs_abs, show 2.9 * |d| = |2.9 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2.9)], Real.cosh_abs,
    show 2.4 * |d| = |2.4 * d| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2.4)], Real.cosh_abs]

lemma DS_one (hx1 : ∑ i, x i = 1) (c : ℝ) : DS x t (fun _ => c) = c := by
  unfold DS; simp only [← sum_mul, ← mul_sum, hx1, mul_one, one_mul]

/-- eq:energy, from eq:mean (`hm`) and eq:free (`hf`) -/
theorem energy (h3 : NumC3) (h5 : NumC5) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (hm : 0 ≤ ∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - cc * Real.cosh (Mx * (t i - t j))))
    (hf : QF (fun d => Real.cosh (1.9 * d)) x t e = 0) :
    (∀ k, 0 ≤ Dk x t e k) ∧ (∀ K, 0.1 * DS x t (fun d => min (d ^ 2) 0.01) + ∑ k ∈ range K, Dk x t e k ≤ eps0) := by
  have h0 : ∀ k, 0 ≤ Dk x t e k := fun k => by
    obtain ⟨T, hT, hp, _⟩ := Pk_tr h3 (Nat.succ_pos k)
    exact QF_nonneg hT (hp.mono fun _ h => h.le) _ _ _
  refine ⟨h0, fun K => ?_⟩
  have hs := ((waves (x := x) (t := t) he).add (hasSum_ite_eq 0 (-QF Z1 x t (fun i => e i ^ 1)))).add
    (hasSum_ite_eq 1 (-QF Z2 x t (fun i => e i ^ 2)))
  simp only [← Dk_eq hf] at hs
  have h1 := sum_le_hasSum (range K) (fun k _ => h0 k) hs
  have h2 := QF_abs (t := t) hx he Z1 1
  have h4 := QF_abs (t := t) hx he Z2 2
  have h6 : DS x t (fun d => 0.1 * min (d ^ 2) 0.01 - eps0) ≤ DS x t (fun d => SS d - |Z1 d| - |Z2 d|) :=
    DS_mono hx fun d => by
      have := h5 |d| (abs_nonneg d)
      rwa [sq_abs, SS_abs, Z1_abs, Z2_abs] at this
  have h7 : DS x t (fun d => 0.1 * min (d ^ 2) 0.01 - eps0) = 0.1 * DS x t (fun d => min (d ^ 2) 0.01) - eps0 := by
    have h8 := DS_one (t := t) hx1 eps0
    rw [← h8]; unfold DS; rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h9 := DS_one (t := t) hx1 eps0
    unfold DS at h9; rw [h9]; ring
  have h10 : (∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j))
      * (EE (t i - t j) - Wd (t i - t j) (e i * (starRingEnd ℂ) (e j)))))
      + DS x t (fun d => |Z1 d|) + DS x t (fun d => |Z2 d|)
      = -DS x t (fun d => SS d - |Z1 d| - |Z2 d|)
        - ∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - cc * Real.cosh (Mx * (t i - t j))) := by
    unfold DS; rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold SS px Mx; ring
  linarith

/-! ### eq:mean and eq:free for the scaled measure -/

lemma sum_symm (f : ι → ι → ℝ) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) / 2 := by
  have h : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := sum_comm
  have h2 : ∑ i, ∑ j, (f i j + f j i) / 2 = (∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div]
  rw [h2, ← h]; ring

lemma Wd_symm (d : ℝ) (x y : ℂ) : Wd (-d) (y * (starRingEnd ℂ) x) = Wd d (x * (starRingEnd ℂ) y) := by
  unfold Wd; rw [abs_neg]; congr 1
  rw [← RCLike.norm_conj]; congr 1
  simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

/-- eq:mean (`g = 3.8`, `c' = c`) for the masses `y_i = e^{2.9 t_i} q_i` -/
lemma mean_nonneg {X : ι → ℂ} {q : ι → ℝ} (hq : ∀ i, 0 < q i) (he : ∀ i, ‖e i‖ = 1)
    (hX : ∀ i, X i = (Real.exp (t i) : ℂ) * e i) (hd : ∀ i, 0 ≤ delta X q (X i)) :
    0 ≤ ∑ i, ∑ j, (Real.exp (Mx * t i) * q i) * (Real.exp (Mx * t j) * q j)
      * (Real.cosh (px * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - cc * Real.cosh (Mx * (t i - t j))) := by
  have h1 : 0 ≤ ∑ i, q i * Real.exp (4.8 * t i) * delta X q (X i) :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hq i).le (Real.exp_pos _).le) (hd i)
  have h2 : ∑ i, q i * Real.exp (4.8 * t i) * delta X q (X i) = ∑ i, ∑ j,
      (Real.exp (Mx * t i) * q i) * (Real.exp (Mx * t j) * q j) * (Real.exp (px * (t i - t j))
        * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j)) - cc * Real.exp (Mx * (t i - t j))) := by
    refine sum_congr rfl fun i _ => ?_
    unfold delta Phi
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hn : ‖X i‖ = Real.exp (t i) := by
      rw [hX, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have e1 : Real.exp (4.8 * t i) * Real.exp ((t i + t j) / 2)
        = Real.exp (Mx * t i) * Real.exp (Mx * t j) * Real.exp (px * (t i - t j)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold Mx px; ring
    have e2 : Real.exp (4.8 * t i) * Real.exp (t i)
        = Real.exp (Mx * t i) * Real.exp (Mx * t j) * Real.exp (Mx * (t i - t j)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold Mx; ring
    rw [hn, hX i, hX j, pair_eq (t i) (t j) (he i) (he j)]
    linear_combination (q i * q j * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))) * e1 - (q i * q j * cc) * e2
  rw [h2, sum_symm] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  have h3 := Wd_symm (t i - t j) (e i) (e j)
  rw [neg_sub] at h3
  rw [h3, Real.cosh_eq, Real.cosh_eq, show px * (t j - t i) = -(px * (t i - t j)) by ring,
    show Mx * (t j - t i) = -(Mx * (t i - t j)) by ring]
  ring

lemma re_mul4 (a b : ℝ) (z w : ℂ) : ((a : ℂ) * z * ((b : ℂ) * w)).re = a * b * (z * w).re := by
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- eq:free -/
lemma free_zero {X : ι → ℂ} {q : ι → ℝ} (hX : ∀ i, X i = (Real.exp (t i) : ℂ) * e i)
    (hub : ∑ i, q i • X i = 0) :
    QF (fun d => Real.cosh (1.9 * d)) (fun i => Real.exp (Mx * t i) * q i) t e = 0 := by
  have h1 : ∑ i, ((Real.exp (Mx * t i) * q i * Real.exp (-(1.9 * t i)) : ℝ) : ℂ) * e i = 0 := by
    rw [← hub]; refine sum_congr rfl fun i _ => ?_
    rw [hX, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; unfold Mx; ring
  have h2 : ∑ i, ∑ j, (Real.exp (Mx * t i) * q i) * (Real.exp (Mx * t j) * q j)
      * (Real.exp (-(1.9 * (t i - t j))) * (e i * (starRingEnd ℂ) (e j)).re) = 0 := by
    have h3 := congrArg Complex.re (congrArg (fun z : ℂ => z *
      (starRingEnd ℂ) (∑ j, ((Real.exp (Mx * t j) * q j * Real.exp (1.9 * t j) : ℝ) : ℂ) * e j)) h1)
    simp only [zero_mul, Complex.zero_re] at h3
    rw [← h3, map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, re_mul4]
    have : Real.exp (-(1.9 * (t i - t j))) = Real.exp (-(1.9 * t i)) * Real.exp (1.9 * t j) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [← h2, sum_symm (fun i j => (Real.exp (Mx * t i) * q i) * (Real.exp (Mx * t j) * q j)
      * (Real.exp (-(1.9 * (t i - t j))) * (e i * (starRingEnd ℂ) (e j)).re))]
  unfold QF
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h4 : (e j * (starRingEnd ℂ) (e i)).re = (e i * (starRingEnd ℂ) (e j)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  beta_reduce
  rw [h4, Real.cosh_eq, show -(1.9 * (t j - t i)) = 1.9 * (t i - t j) by ring]; ring

/-! ### Section 5 -/

lemma DS_scale (c : ℝ) (y t : ι → ℝ) (f : ℝ → ℝ) : DS (fun i => c * y i) t f = c ^ 2 * DS y t f := by
  unfold DS; simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- some site `t'` is at least as good as the mean -/
lemma exists_center (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) {f : ℝ → ℝ} {B : ℝ} (h : DS x t f ≤ B) :
    ∃ j, ∑ i, x i * f (t i - t j) ≤ B := by
  by_contra hn; push_neg at hn
  have hne : ∃ j ∈ (univ : Finset ι), 0 < x j := by
    by_contra h0; push_neg at h0
    have : ∑ i, x i ≤ 0 := sum_nonpos h0
    linarith
  have h1 : DS x t f = ∑ j, x j * ∑ i, x i * f (t i - t j) := by
    unfold DS; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ j, x j * B < ∑ j, x j * ∑ i, x i * f (t i - t j) := by
    obtain ⟨j, hj, hp⟩ := hne
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i).le (hx i)) ⟨j, hj, mul_lt_mul_of_pos_left (hn j) hp⟩
  rw [← sum_mul, hx1, one_mul] at h2; linarith

/-- the statement for a normalised measure and any centre: eq:spread + eq:moments -/
theorem thin (h3 : NumC3) (h5 : NumC5) (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (he : ∀ i, ‖e i‖ = 1)
    (hm : 0 ≤ ∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - cc * Real.cosh (Mx * (t i - t j))))
    (hf : QF (fun d => Real.cosh (1.9 * d)) x t e = 0) :
    ∃ s : ℝ, ThinRing x (fun i => t i - s) e (Dk x t e) := by
  obtain ⟨h0, h1⟩ := energy h3 h5 hx hx1 he hm hf
  have hmin : 0 ≤ DS x t (fun d => min (d ^ 2) 0.01) := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx i) (hx j)) (le_min (sq_nonneg _) (by norm_num))
  obtain ⟨j, hj⟩ := exists_center (t := t) hx hx1 (f := fun d => min (d ^ 2) 0.01) (B := Asp) (by
    have := h1 0
    rw [sum_range_zero, add_zero] at this
    unfold eps0 at this; unfold Asp; linarith)
  have hs : ∀ k, QF (Pk k) x (fun i => t i - t j) (fun i => e i ^ k) = QF (Pk k) x t (fun i => e i ^ k) := fun k => by
    unfold QF; simp only [sub_sub_sub_cancel_right]
  refine ⟨t j, hj, h0, fun K => ?_, fun w k => ?_⟩
  · have := h1 K; linarith
  · unfold Dk; rw [← hs]
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain ⟨T, hT, _, hl⟩ := Pk_tr h3 (Nat.succ_pos k)
      exact moments_low w (by omega) hT (hl (by omega)) hx hx1 he hj
    · have := moments_high w (k := k + 1) (by omega) hx hx1 he hj
      have e1 : Pk (k + 1) = fun t => Bk (k + 1) t * Real.cosh (px * t) := by
        rw [Pk_high (by omega)]; rfl
      rw [e1]; exact this

end

/-- **Section 5**: only eq:C3 and eq:C5 are assumed. -/
theorem section5_of_num (h3 : NumC3) (h5 : NumC5) : Section5 := by
  intro n hn X q _ hX0 hq hub hd
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hr : ∀ i, 0 < ‖X i‖ := fun i => norm_pos_iff.2 (hX0 i)
  set t : Fin n → ℝ := fun i => Real.log ‖X i‖ with ht
  set e : Fin n → ℂ := fun i => (1 / ‖X i‖ : ℝ) • X i with hed
  have he : ∀ i, ‖e i‖ = 1 := fun i => by
    simp only [hed]; rw [norm_smul, Real.norm_of_nonneg (by have := hr i; positivity), one_div,
      inv_mul_cancel₀ (hr i).ne']
  have hexp : ∀ i, Real.exp (t i) = ‖X i‖ := fun i => Real.exp_log (hr i)
  have hX : ∀ i, X i = (Real.exp (t i) : ℂ) * e i := fun i => by
    rw [hexp]; simp only [hed]
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (hr i).ne', Complex.ofReal_one,
      one_mul]
  set y : Fin n → ℝ := fun i => Real.exp (Mx * t i) * q i with hy
  have hy0 : ∀ i, 0 < y i := fun i => mul_pos (Real.exp_pos _) (hq i)
  set Z := ∑ i, y i with hZ
  have hZ0 : 0 < Z := sum_pos (fun i _ => hy0 i) univ_nonempty
  set x : Fin n → ℝ := fun i => Z⁻¹ * y i with hxd
  have hx : ∀ i, 0 ≤ x i := fun i => (mul_pos (inv_pos.2 hZ0) (hy0 i)).le
  have hx1 : ∑ i, x i = 1 := by simp only [hxd]; rw [← mul_sum]; exact inv_mul_cancel₀ hZ0.ne'
  have hm := mean_nonneg hq he hX hd
  have hf := free_zero hX hub
  have hm' : 0 ≤ ∑ i, ∑ j, x i * x j * (Real.cosh (px * (t i - t j)) * Wd (t i - t j) (e i * (starRingEnd ℂ) (e j))
      - cc * Real.cosh (Mx * (t i - t j))) := by
    refine (mul_nonneg (sq_nonneg Z⁻¹) hm).trans (le_of_eq ?_)
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    simp only [hxd, hy]; ring
  have hf' : QF (fun d => Real.cosh (1.9 * d)) x t e = 0 := by
    have : QF (fun d => Real.cosh (1.9 * d)) x t e = (Z⁻¹) ^ 2 * QF (fun d => Real.cosh (1.9 * d)) y t e := by
      unfold QF; rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      simp only [hxd]; ring
    rw [this, hf, mul_zero]
  obtain ⟨s, R⟩ := thin h3 h5 hx hx1 he hm' hf'
  refine ⟨Real.exp (-s), Dk x t e, Real.exp_pos _, ?_⟩
  have e1 : ∀ i, (Real.exp (-s) * ‖X i‖) ^ Mx * q i = Real.exp (-(Mx * s)) * y i := fun i => by
    rw [← hexp, ← Real.exp_add, ← Real.exp_mul]; simp only [hy]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : (fun i => (Real.exp (-s) * ‖X i‖) ^ Mx * q i / ∑ j, (Real.exp (-s) * ‖X j‖) ^ Mx * q j) = x := by
    funext i; simp only [e1]; rw [← mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simp only [hxd]; rw [div_eq_inv_mul]
  have e3 : (fun i => Real.log (Real.exp (-s) * ‖X i‖)) = fun i => t i - s := by
    funext i; rw [Real.log_mul (Real.exp_pos _).ne' (hr i).ne', Real.log_exp]; ring
  rw [e2, e3]; exact R

end Hub

#print axioms Hub.energy
#print axioms Hub.section5_of_num
