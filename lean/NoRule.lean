/-
NoRule.lean: Theorem thm:norule of the paper. No rule that draws a site with probability proportional to
`f(distance from the best hub)`, with one function `f` fixed for all sets, has a mean cost of at most `4/π R` for all sets.
The proof takes two regular `n`-gons with unit weights, and bounds the logarithmic term by a telescoping sum
(the paper uses the expansion of an elliptic integral).
-/
import Sharp

open Finset

namespace Hub

lemma rot {n : ℕ} (hn : 0 < n) (r s : ℝ) (i j : Fin n) :
    haveI : NeZero n := ⟨hn.ne'⟩
    ‖(s : ℂ) * corner n j - r * corner n i‖ = ‖(s : ℂ) * corner n (j - i : Fin n) - r‖ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have h : corner n j = corner n i * corner n (j - i : Fin n) := by
    rw [← corner_add, ← corner_mod hn (i + (j - i : Fin n)), ← Fin.val_add, add_sub_cancel]
  show ‖(s : ℂ) * corner n j - r * corner n i‖ = _
  rw [h, show (s : ℂ) * (corner n i * corner n (j - i : Fin n)) - r * corner n i
    = corner n i * (s * corner n (j - i : Fin n) - r) by ring, norm_mul, norm_corner, one_mul]

/-- `|r - s ω^k|² = (r-s)² + 4rs sin²(πk/n)` -/
lemma cross_sq (n k : ℕ) (r s : ℝ) :
    ‖(s : ℂ) * corner n k - r‖ ^ 2 = (r - s) ^ 2 + 4 * r * s * Real.sin (Real.pi / n * k) ^ 2 := by
  set x := Real.pi / n * k with hx
  have e : corner n k = ((Real.cos (2 * x) : ℝ) : ℂ) + (Real.sin (2 * x) : ℝ) * Complex.I := by
    unfold corner
    rw [show 2 * Real.pi / n * k = 2 * x by rw [hx]; ring, Complex.exp_mul_I]
    push_cast; rfl
  rw [norm_sq_eq, e]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq x
  clear_value x
  linear_combination (4 * s ^ 2 * Real.cos x ^ 2 - 4 * r * s) * h

/-- cost of the other polygon -/
noncomputable def cross (n : ℕ) (r s : ℝ) : ℝ := ∑ k ∈ range n, ‖(s : ℂ) * corner n k - r‖

lemma cross_symm (n : ℕ) (r s : ℝ) : cross n r s = cross n s r := by
  refine sum_congr rfl fun k _ => ?_
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
  rw [cross_sq, cross_sq]; ring

lemma sum_cross {n : ℕ} (hn : 0 < n) (r s : ℝ) (i : Fin n) :
    ∑ j : Fin n, ‖(s : ℂ) * corner n j - r * corner n i‖ = cross n r s := by
  haveI : NeZero n := ⟨hn.ne'⟩
  unfold cross
  rw [← Fin.sum_univ_eq_sum_range (fun k => ‖(s : ℂ) * corner n k - r‖) n]
  exact (sum_congr rfl fun j _ => rot hn r s i j).trans
    (Equiv.sum_comp (Equiv.subRight i) (fun k : Fin n => ‖(s : ℂ) * corner n (k : ℕ) - r‖))

/-- the telescoping lower bound of the logarithmic sum -/
lemma log_sum {n : ℕ} (hn : 0 < n) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    n / a * Real.log (1 / x) + n / a * Real.log a ≤ ∑ k ∈ range n, 1 / (a * k / n + x) := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ m : ℕ, n / a * (Real.log (a * m / n + x) - Real.log x) ≤ ∑ k ∈ range m, 1 / (a * k / n + x) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h0 : 0 < a * m / n + x := by positivity
      have h1 : 0 < a * (m + 1 : ℕ) / n + x := by positivity
      have h2 : Real.log (a * (m + 1 : ℕ) / n + x) - Real.log (a * m / n + x) ≤ a / n * (1 / (a * m / n + x)) := by
        rw [← Real.log_div h1.ne' h0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos h1 h0)).trans (le_of_eq ?_)
        have e : a * (m + 1 : ℕ) / n + x = (a * m / n + x) + a / n := by push_cast; ring
        rw [e, add_div, div_self h0.ne']; ring
      have h3 : n / a * (Real.log (a * (m + 1 : ℕ) / n + x) - Real.log (a * m / n + x)) ≤ 1 / (a * m / n + x) := by
        calc _ ≤ n / a * (a / n * (1 / (a * m / n + x))) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by field_simp
      have : n / a * (Real.log (a * (m + 1 : ℕ) / n + x) - Real.log x)
          = n / a * (Real.log (a * m / n + x) - Real.log x)
            + n / a * (Real.log (a * (m + 1 : ℕ) / n + x) - Real.log (a * m / n + x)) := by ring
      rw [this]; exact add_le_add ih h3
  refine le_trans ?_ (key n)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.log_div one_ne_zero hx.ne', Real.log_one, mul_div_assoc, div_self hr.ne', mul_one]
  have : Real.log a ≤ Real.log (a + x) := Real.log_le_log ha (by linarith)
  linarith

lemma sum_sin_lower {n : ℕ} (hn : 2 ≤ n) :
    4 / Real.pi * n * Real.cos (Real.pi / n / 2) ≤ ∑ k ∈ range n, 2 * Real.sin (Real.pi / n * k) := by
  have hn0 : 0 < n := by omega
  have h := cost_corner hn ⟨0, hn0⟩
  refine h.trans (le_of_eq ?_)
  unfold cost
  rw [← Fin.sum_univ_eq_sum_range (fun k => 2 * Real.sin (Real.pi / n * k)) n]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul, ← chord j.isLt]
  show ‖corner n j - corner n 0‖ = _
  rw [show corner n 0 = 1 by simp [corner]]

lemma term_low {r w x S a z : ℝ} (hx : 0 < x) (w0 : 0 < w) (w1 : w ≤ 1) (w2 : w ^ 2 = 1 - x)
    (s0 : 0 ≤ S) (s1 : S ≤ a) (hz : 0 ≤ z) (sq : z ^ 2 = (r - r * (1 - x)) ^ 2 + 4 * r * (r * (1 - x)) * S ^ 2) :
    r * w * (2 * S) + r * x ^ 2 * (1 / (4 * a + x)) ≤ z := by
  have a0 : 0 ≤ a := s0.trans s1
  have ws : 0 ≤ w * S := mul_nonneg w0.le s0
  have D0 : 0 < 4 * a + x := by linarith
  set y := x ^ 2 * (1 / (4 * a + x)) with hy
  have y0 : 0 ≤ y := by positivity
  have ye : y * (4 * a + x) = x ^ 2 := by rw [hy]; field_simp
  have wa : w * S ≤ a := (mul_le_of_le_one_left s0 w1).trans s1
  have yx : y ≤ x := by
    refine le_of_mul_le_mul_right ?_ D0
    rw [ye]; nlinarith [mul_nonneg hx.le a0]
  have h1 : y * (4 * (w * S) + y) ≤ x ^ 2 := by
    rw [← ye]; exact mul_le_mul_of_nonneg_left (by linarith) y0
  have e : r * w * (2 * S) + r * x ^ 2 * (1 / (4 * a + x)) = r * (2 * (w * S) + y) := by rw [hy]; ring
  rw [e]
  apply le_of_sq_le_sq _ hz
  have e2 : z ^ 2 = r ^ 2 * (4 * (w * S) ^ 2 + x ^ 2) := by rw [sq, mul_pow, w2]; ring
  rw [e2, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  calc (2 * (w * S) + y) ^ 2 = 4 * (w * S) ^ 2 + y * (4 * (w * S) + y) := by ring
    _ ≤ _ := by linarith

lemma sqrt_low {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 - x / 2 - x ^ 2 / 2 ≤ √(1 - x) := by
  apply Real.le_sqrt_of_sq_le
  have e : 1 - x - (1 - x / 2 - x ^ 2 / 2) ^ 2 = (1 - x) * (x ^ 2 * (3 + x) / 4) := by ring
  have : 0 ≤ (1 - x) * (x ^ 2 * (3 + x) / 4) := mul_nonneg (by linarith) (by positivity)
  linarith

/-- lower bound for the other polygon -/
lemma cross_lower {n : ℕ} (hn : 2 ≤ n) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    n * (r * ((1 - x / 2 - x ^ 2 / 2) * (4 / Real.pi * Real.cos (Real.pi / n / 2))
      + x ^ 2 * Real.log (1 / x) / (4 * Real.pi))) ≤ cross n r (r * (1 - x)) := by
  have hn0 : 0 < n := by omega
  have hR : (0 : ℝ) < n := by exact_mod_cast hn0
  have pp := Real.pi_pos
  have wl := sqrt_low hx hx1
  have w2 : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have w0 : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  have w1 : √(1 - x) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  generalize √(1 - x) = w at wl w2 w0 w1
  have term : ∀ k ∈ range n, r * w * (2 * Real.sin (Real.pi / n * k)) + r * x ^ 2 * (1 / (4 * Real.pi * k / n + x))
      ≤ ‖((r * (1 - x) : ℝ) : ℂ) * corner n k - r‖ := by
    intro k hk
    have s0 : 0 ≤ Real.sin (Real.pi / n * k) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.1 hk).le) pp.le
    have s1 : Real.sin (Real.pi / n * k) ≤ Real.pi / n * k := Real.sin_le (by positivity)
    rw [show 4 * Real.pi * k / n = 4 * (Real.pi / n * k) by ring]
    exact term_low hx w0 w1 w2 s0 s1 (norm_nonneg _) (cross_sq n k r (r * (1 - x)))
  have h1 := sum_le_sum term
  rw [sum_add_distrib, ← mul_sum _ _ (r * w), ← mul_sum _ _ (r * x ^ 2)] at h1
  refine le_trans ?_ h1
  have c1 := sum_sin_lower hn
  have c0 : 0 ≤ Real.cos (Real.pi / n / 2) := by
    have h2 : Real.pi / n ≤ Real.pi := div_le_self pp.le (by exact_mod_cast hn0)
    have h3 : 0 ≤ Real.pi / n / 2 := by positivity
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have l1 := log_sum hn0 (a := 4 * Real.pi) (x := x) (by positivity) hx
  have l2 : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have l3 : n / (4 * Real.pi) * Real.log (1 / x) ≤ ∑ k ∈ range n, 1 / (4 * Real.pi * k / n + x) := by
    have : 0 ≤ n / (4 * Real.pi) * Real.log (4 * Real.pi) := by positivity
    linarith
  have g1 : r * (1 - x / 2 - x ^ 2 / 2) * (4 / Real.pi * n * Real.cos (Real.pi / n / 2))
      ≤ r * w * ∑ k ∈ range n, 2 * Real.sin (Real.pi / n * k) := by
    have a0 : 0 ≤ 4 / Real.pi * n * Real.cos (Real.pi / n / 2) := by positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wl hr.le) a0).trans
      (mul_le_mul_of_nonneg_left c1 (by positivity))
  have g2 := mul_le_mul_of_nonneg_left l3 (show 0 ≤ r * x ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) (add_le_add g1 g2)
  ring

lemma sum_corner {n : ℕ} (hn : 2 ≤ n) : ∑ j : Fin n, corner n j = 0 := by
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨hn0.ne'⟩
  have h1 : corner n 1 * ∑ j : Fin n, corner n j = ∑ j : Fin n, corner n j := by
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (Equiv.sum_comp (Equiv.addLeft (1 : Fin n)) (fun k : Fin n => corner n k))
    rw [Equiv.coe_addLeft, Fin.val_add, corner_mod hn0, corner_add, Fin.val_one', corner_mod hn0]
  have h2 : corner n 1 ≠ 1 := by
    intro h
    have := @corner_injective n hn ⟨1, by omega⟩ ⟨0, hn0⟩ (by
      show corner n 1 = corner n 0
      rw [h]; simp [corner])
    simp at this
  have h3 : (corner n 1 - 1) * ∑ j : Fin n, corner n j = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)

/-- the centre is a best hub of a polygon -/
lemma polygon_hub {n : ℕ} (hn : 2 ≤ n) (r : ℝ) (y : ℂ) :
    n * r ≤ ∑ j : Fin n, ‖(r : ℂ) * corner n j - y‖ := by
  have h : ∀ j : Fin n, r - (y * (starRingEnd ℂ) (corner n j)).re ≤ ‖(r : ℂ) * corner n j - y‖ := by
    intro j
    have e : ((r : ℂ) * corner n j - y) * (starRingEnd ℂ) (corner n j) = r - y * (starRingEnd ℂ) (corner n j) := by
      have : corner n j * (starRingEnd ℂ) (corner n j) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, norm_corner]; simp
      rw [sub_mul, mul_assoc, this, mul_one]
    calc r - (y * (starRingEnd ℂ) (corner n j)).re
        = (((r : ℂ) * corner n j - y) * (starRingEnd ℂ) (corner n j)).re := by rw [e]; simp
      _ ≤ ‖((r : ℂ) * corner n j - y) * (starRingEnd ℂ) (corner n j)‖ := by
          rw [Complex.norm_eq_abs]; exact Complex.re_le_abs _
      _ = _ := by rw [norm_mul, Complex.norm_eq_abs ((starRingEnd ℂ) _), Complex.abs_conj, ← Complex.norm_eq_abs (corner n j),
            norm_corner, mul_one]
  have h2 := sum_le_sum fun j (_ : j ∈ univ) => h j
  refine le_trans (le_of_eq ?_) h2
  rw [sum_sub_distrib, ← Complex.re_sum, ← mul_sum, ← map_sum, sum_corner hn]
  simp

/-- the rule with the function `f` has a mean cost of at most `c R` for all finite sets of weighted sites
whose best hub `o` is not a site -/
def RuleBound (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → ℂ) (m : ι → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    ∀ o : ℂ, (∀ y, cost p m o ≤ cost p m y) → (∀ i, p i ≠ o) →
      ∑ i, m i * f ‖p i - o‖ * cost p m (p i) ≤ c * cost p m o * ∑ i, m i * f ‖p i - o‖

/-- the inequality for two polygons -/
lemma two_polygons {f : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 < f r) (hR : RuleBound f (4 / Real.pi)) {n : ℕ} (hn : 2 ≤ n)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    f r * (r * (4 / Real.pi * n * Real.cos (Real.pi / n / 2)) + cross n r s)
      + f s * (s * (4 / Real.pi * n * Real.cos (Real.pi / n / 2)) + cross n r s)
      ≤ 4 / Real.pi * (n * (r + s)) * (f r + f s) := by
  have hn0 : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn0
  let p : Fin n ⊕ Fin n → ℂ := Sum.elim (fun j => (r : ℂ) * corner n j) (fun j => (s : ℂ) * corner n j)
  have nr : ∀ t : ℝ, 0 < t → ∀ k : ℕ, ‖(t : ℂ) * corner n k‖ = t := fun t ht k => by
    rw [norm_mul, norm_corner, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have inj : ∀ t : ℝ, 0 < t → Function.Injective (fun j : Fin n => (t : ℂ) * corner n j) := fun t ht i j h =>
    corner_injective hn (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') h)
  have hp : Function.Injective p := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (inj r hr h)
    · exact absurd (by simpa only [p, Sum.elim_inl, Sum.elim_inr, nr r hr, nr s hs] using congrArg norm h) hrs
    · exact absurd (by simpa only [p, Sum.elim_inl, Sum.elim_inr, nr r hr, nr s hs] using (congrArg norm h).symm) hrs
    · exact congrArg _ (inj s hs h)
  have ce : ∀ y, cost p (fun _ => 1) y = ∑ j : Fin n, ‖(r : ℂ) * corner n j - y‖ + ∑ j : Fin n, ‖(s : ℂ) * corner n j - y‖ := by
    intro y; unfold cost; rw [Fintype.sum_sum_type]; simp only [one_mul]; rfl
  have c0 : cost p (fun _ => 1) 0 = n * (r + s) := by
    rw [ce]; simp only [sub_zero, nr r hr, nr s hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have own : ∀ t : ℝ, 0 < t → ∀ i : Fin n, t * (4 / Real.pi * n * Real.cos (Real.pi / n / 2))
      ≤ ∑ j : Fin n, ‖(t : ℂ) * corner n j - t * corner n i‖ := by
    intro t ht i
    refine (mul_le_mul_of_nonneg_left (cost_corner hn i) ht.le).trans (le_of_eq ?_)
    unfold cost; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, one_mul]
  have h := hR (Fin n ⊕ Fin n) p (fun _ => 1) hp (fun _ => one_pos) 0
    (fun y => by
      rw [c0, ce]
      have h1 := polygon_hub hn r y
      have h2 := polygon_hub hn s y
      linarith)
    (by rintro (i | i)
        · exact norm_pos_iff.1 (by rw [show p (Sum.inl i) = (r : ℂ) * corner n i from rfl, nr r hr]; exact hr)
        · exact norm_pos_iff.1 (by rw [show p (Sum.inr i) = (s : ℂ) * corner n i from rfl, nr s hs]; exact hs))
  rw [c0, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have el : ∀ i : Fin n, p (Sum.inl i) = (r : ℂ) * corner n i := fun _ => rfl
  have er : ∀ i : Fin n, p (Sum.inr i) = (s : ℂ) * corner n i := fun _ => rfl
  simp only [el, er, sub_zero, nr r hr, nr s hs, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  set C := 4 / Real.pi * n * Real.cos (Real.pi / n / 2) with hC
  have h1 : n * (f r * (r * C + cross n r s)) ≤ ∑ i : Fin n, f r * cost p (fun _ => 1) ((r : ℂ) * corner n i) := by
    have : ∑ i : Fin n, f r * (r * C + cross n r s) = n * (f r * (r * C + cross n r s)) := by simp
    rw [← this]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf r hr).le
    rw [ce, sum_cross hn0 r s i]; exact add_le_add_right (own r hr i) _
  have h2 : n * (f s * (s * C + cross n r s)) ≤ ∑ i : Fin n, f s * cost p (fun _ => 1) ((s : ℂ) * corner n i) := by
    have : ∑ i : Fin n, f s * (s * C + cross n r s) = n * (f s * (s * C + cross n r s)) := by simp
    rw [← this]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf s hs).le
    rw [ce, sum_cross hn0 s r i, cross_symm n s r, add_comm]; exact add_le_add_left (own s hs i) _
  have h3 : n * (f r * (r * C + cross n r s) + f s * (s * C + cross n r s))
      ≤ n * (4 / Real.pi * (n * (r + s)) * (f r + f s)) := by
    calc _ = n * (f r * (r * C + cross n r s)) + n * (f s * (s * C + cross n r s)) := by ring
      _ ≤ _ := add_le_add h1 h2
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hN

/-- one step towards the hub: `f` grows by more than any fixed multiple of the step -/
lemma rule_step {f : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 < f r) (hR : RuleBound f (4 / Real.pi)) {r x : ℝ} (hr : 0 < r)
    (hx : 0 < x) (hx1 : x < 1) (hl : 16 ≤ Real.log (1 / x)) :
    (1 + x * Real.log (1 / x) / 16) * f r ≤ f (r * (1 - x)) := by
  have pp := Real.pi_pos
  have hs : 0 < r * (1 - x) := mul_pos hr (by linarith)
  have hrs : r ≠ r * (1 - x) := by nlinarith [mul_pos hr hx]
  set l := Real.log (1 / x) with hl'
  set A := f r with hA
  set B := f (r * (1 - x)) with hB
  have A0 : 0 < A := hf r hr
  have B0 : 0 < B := hf _ hs
  have lim : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / n / 2)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.pi / (n : ℝ) / 2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat Real.pi).div_const 2
    simpa using (Real.continuous_cos.tendsto 0).comp h1
  let g : ℝ → ℝ := fun u => A * (r * (4 / Real.pi * u) + r * ((1 - x / 2 - x ^ 2 / 2) * (4 / Real.pi * u) + x ^ 2 * l / (4 * Real.pi)))
      + B * (r * (1 - x) * (4 / Real.pi * u) + r * ((1 - x / 2 - x ^ 2 / 2) * (4 / Real.pi * u) + x ^ 2 * l / (4 * Real.pi)))
  have gc : Continuous g := by fun_prop
  have hlim : g 1 ≤ 4 / Real.pi * (r + r * (1 - x)) * (A + B) := by
    refine le_of_tendsto ((gc.tendsto 1).comp lim) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := two_polygons hf hR hn hr hs hrs
    have hc := cross_lower hn hr hx hx1
    have hA' := mul_le_mul_of_nonneg_left hc A0.le
    have hB' := mul_le_mul_of_nonneg_left hc B0.le
    refine le_of_mul_le_mul_left ?_ hN
    show n * g (Real.cos (Real.pi / n / 2)) ≤ _
    simp only [g]
    set K := Real.cos (Real.pi / n / 2)
    linarith
  have e1 : g 1 - 4 / Real.pi * (r + r * (1 - x)) * (A + B)
      = 2 * r * x / Real.pi * (A * (1 - x + x * l / 8) - B * (1 + x - x * l / 8)) := by
    simp only [g]; field_simp; ring
  have h1 : A * (1 - x + x * l / 8) - B * (1 + x - x * l / 8) ≤ 0 := by
    by_contra hh
    have : 0 < 2 * r * x / Real.pi * (A * (1 - x + x * l / 8) - B * (1 + x - x * l / 8)) :=
      mul_pos (by positivity) (not_le.1 hh)
    linarith
  have xl : 16 * x ≤ x * l := by nlinarith
  have a1 : A * (1 + x * l / 16) ≤ A * (1 - x + x * l / 8) := mul_le_mul_of_nonneg_left (by linarith) A0.le
  have a2 : B * (1 + x - x * l / 8) ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith) B0.le
  linarith

/-- **Theorem thm:norule**: for every function `f` that is fixed once for all sets, the draw with probabilities
proportional to `m_i f(|p_i - o|)` has a mean cost larger than `4/π R` for some finite set. -/
theorem noFixedRule (f : ℝ → ℝ) (hf : ∀ r, 0 < r → 0 < f r) : ¬ RuleBound f (4 / Real.pi) := by
  intro hR
  have f1 := hf 1 one_pos
  set Q := f (1 / 2) / f 1 with hQ
  have Q0 : 0 < Q := div_pos (hf _ (by norm_num)) f1
  set L := 16 + 32 * Q with hL
  obtain ⟨j, hj⟩ := exists_nat_ge (Real.exp L)
  have hj1 : (1 : ℝ) < j := lt_of_lt_of_le (by have := Real.add_one_le_exp L; linarith) hj
  have hj0 : j ≠ 0 := by rintro rfl; norm_num at hj1
  have hjr : (0 : ℝ) < j := by linarith
  set q := (1 / 2 : ℝ) ^ ((j : ℝ)⁻¹) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have qj : q ^ j = 1 / 2 := Real.rpow_inv_natCast_pow (by norm_num) hj0
  have q1 : q < 1 := by
    by_contra h
    have := one_le_pow₀ (n := j) (not_lt.1 h)
    rw [qj] at this; norm_num at this
  set x := 1 - q with hx
  have x0 : 0 < x := by linarith
  have x1 : x < 1 := by linarith
  have xj : x ≤ 1 / j := by
    have b := one_add_mul_le_pow (a := 1 / q - 1) (by have : 0 < 1 / q := by positivity
                                                      linarith) j
    rw [add_sub_cancel, one_div, inv_pow, qj] at b
    have b' : j * (q⁻¹ - 1) ≤ 1 := by norm_num at b; linarith
    have b2 : x ≤ q⁻¹ - 1 := by
      have e : q⁻¹ - 1 = x * q⁻¹ := by rw [hx, sub_mul, one_mul, mul_inv_cancel₀ q0.ne']
      rw [e]; exact le_mul_of_one_le_right x0.le ((one_le_inv₀ q0).2 q1.le)
    rw [le_div_iff₀ hjr]; nlinarith
  have lL : L ≤ Real.log (1 / x) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    refine hj.trans ?_
    rw [le_div_iff₀ x0]
    rw [le_div_iff₀ hjr] at xj; linarith
  have chain : ∀ i : ℕ, (1 + x * Real.log (1 / x) / 16) ^ i * f 1 ≤ f (q ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := rule_step hf hR (pow_pos q0 i) x0 x1 (by linarith)
      have e : q ^ i * (1 - x) = q ^ (i + 1) := by rw [hx, pow_succ]; ring
      rw [e] at h
      refine le_trans ?_ h
      have g0 : 0 ≤ 1 + x * Real.log (1 / x) / 16 := by
        have : 0 ≤ Real.log (1 / x) := by linarith
        positivity
      calc _ = (1 + x * Real.log (1 / x) / 16) * ((1 + x * Real.log (1 / x) / 16) ^ i * f 1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih g0
  have h := chain j
  rw [qj] at h
  have l0 : 0 ≤ Real.log (1 / x) := by linarith
  have b1 := one_add_mul_le_pow (a := x * Real.log (1 / x) / 16)
    (by have : 0 ≤ x * Real.log (1 / x) / 16 := by positivity
        linarith) j
  have b2 : 1 / 2 ≤ j * x := by
    have := one_add_mul_le_pow (a := -x) (by linarith) j
    rw [show 1 + -x = q by rw [hx]; ring, qj] at this; linarith
  have b3 : 1 + Q < 1 + j * (x * Real.log (1 / x) / 16) := by
    have : 1 / 2 * L ≤ (j * x) * Real.log (1 / x) := mul_le_mul b2 lL (by linarith) (by positivity)
    have e : j * (x * Real.log (1 / x) / 16) = (j * x) * Real.log (1 / x) / 16 := by ring
    rw [e]; linarith
  have b4 : (1 + Q) * f 1 < f (1 / 2) := lt_of_lt_of_le (mul_lt_mul_of_pos_right (b3.trans_le b1) f1) h
  have b5 : Q * f 1 = f (1 / 2) := by rw [hQ]; field_simp
  linarith

end Hub

#print axioms Hub.noFixedRule
