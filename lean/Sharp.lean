/-
Sharp.lean: the constant 4/π cannot be lowered (regular polygons, eq:ngon of the paper), and both halves together:
the star Steiner ratio of the plane is 4/π.
-/
import MainThm

open Finset

namespace Hub

/-- the corner `j` of the regular `n`-gon -/
noncomputable def corner (n : ℕ) (j : ℕ) : ℂ := Complex.exp ((2 * Real.pi / n * j : ℝ) * Complex.I)

lemma corner_add (n a b : ℕ) : corner n (a + b) = corner n a * corner n b := by
  unfold corner; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma corner_self {n : ℕ} (hn : 0 < n) : corner n n = 1 := by
  unfold corner
  have : (n : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ this]; push_cast; exact Complex.exp_two_pi_mul_I

lemma corner_mul_self {n : ℕ} (hn : 0 < n) (k : ℕ) : corner n (n * k) = 1 := by
  induction k with
  | zero => simp [corner]
  | succ k ih => rw [Nat.mul_succ, corner_add, ih, corner_self hn, one_mul]

lemma corner_mod {n : ℕ} (hn : 0 < n) (a : ℕ) : corner n (a % n) = corner n a := by
  conv_rhs => rw [← Nat.mod_add_div a n, corner_add, corner_mul_self hn, mul_one]

lemma norm_corner (n j : ℕ) : ‖corner n j‖ = 1 := by
  unfold corner; exact Complex.norm_exp_ofReal_mul_I _

/-- the chord from corner `0` to corner `k` -/
lemma chord {n k : ℕ} (hk : k < n) : ‖corner n k - 1‖ = 2 * Real.sin (Real.pi / n * k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  set x := Real.pi / n * k with hx
  have h0 : 0 ≤ Real.sin x := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) Real.pi_pos.le
  have e : corner n k = ((Real.cos (2 * x) : ℝ) : ℂ) + (Real.sin (2 * x) : ℝ) * Complex.I := by
    unfold corner
    rw [show 2 * Real.pi / n * k = 2 * x by rw [hx]; ring, Complex.exp_mul_I]
    push_cast; rfl
  have h2 : ‖corner n k - 1‖ ^ 2 = (2 * Real.sin x) ^ 2 := by
    rw [norm_sq_eq, e]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq x
    nlinarith [this]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- `2 sin(x/2) ∑_{k<m} sin(kx) = cos(x/2) - cos((m-1/2)x)` -/
lemma sum_sin (x : ℝ) (m : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ range m, Real.sin (x * k) = Real.cos (x / 2) - Real.cos (x * m - x / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    rw [show x * ((m + 1 : ℕ) : ℝ) - x / 2 = x * m + x / 2 by push_cast; ring, Real.cos_add, Real.cos_sub]
    ring

/-- the cost of a corner of the regular `n`-gon with unit weights, from below -/
lemma cost_corner {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    4 / Real.pi * n * Real.cos (Real.pi / n / 2) ≤ cost (fun j : Fin n => corner n j) (fun _ => 1) (corner n i) := by
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨hn0.ne'⟩
  have hr : (0 : ℝ) < n := by exact_mod_cast hn0
  have e : cost (fun j : Fin n => corner n j) (fun _ => 1) (corner n i) = ∑ k ∈ range n, 2 * Real.sin (Real.pi / n * k) := by
    unfold cost
    rw [← Fin.sum_univ_eq_sum_range (fun k => 2 * Real.sin (Real.pi / n * k)) n]
    refine Eq.trans (sum_congr rfl fun j _ => ?_)
      (Equiv.sum_comp (Equiv.subRight i) (fun k : Fin n => 2 * Real.sin (Real.pi / n * (k : ℕ))))
    rw [one_mul, Equiv.subRight_apply, ← chord (j - i).isLt]
    have h : corner n j = corner n i * corner n (j - i : Fin n) := by
      rw [← corner_add, ← corner_mod hn0 (i + (j - i : Fin n)), ← Fin.val_add, add_sub_cancel]
    beta_reduce
    rw [h, show corner n i * corner n (j - i : Fin n) - corner n i = corner n i * (corner n (j - i : Fin n) - 1) by ring,
      norm_mul, norm_corner, one_mul]
  rw [e, ← mul_sum]
  set x := Real.pi / n with hx
  have x0 : 0 < x := by positivity
  have hs := sum_sin x n
  rw [show x * n = Real.pi by rw [hx]; field_simp, Real.cos_pi_sub] at hs
  have s1 : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by positivity)
  have hS : 0 ≤ ∑ k ∈ range n, Real.sin (x * k) := by
    refine sum_nonneg fun k hk => Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hk).le
    calc x * k ≤ x * n := mul_le_mul_of_nonneg_left this x0.le
      _ = Real.pi := by rw [hx]; field_simp
  have h1 : 2 * Real.cos (x / 2) ≤ x * ∑ k ∈ range n, Real.sin (x * k) := by
    have := mul_le_mul_of_nonneg_right s1 hS
    linarith
  have h2 : 4 / Real.pi * n = 4 / x := by rw [hx]; field_simp
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ x0]
  linarith

lemma corner_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (fun j : Fin n => corner n j) := by
  intro i j hij
  by_contra hne
  have hn0 : 0 < n := by omega
  haveI : NeZero n := ⟨hn0.ne'⟩
  have hr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h : corner n i = corner n j * corner n (i - j : Fin n) := by
    rw [← corner_add, ← corner_mod hn0 (j + (i - j : Fin n)), ← Fin.val_add, add_sub_cancel]
  have h1 : corner n (i - j : Fin n) = 1 := by
    have h0 : corner n j ≠ 0 := by rw [← norm_pos_iff, norm_corner]; exact one_pos
    apply mul_left_cancel₀ h0; rw [← h, mul_one]; exact hij
  have h2 := chord (i - j : Fin n).isLt
  rw [h1, sub_self, norm_zero] at h2
  have k0 : 0 < ((i - j : Fin n) : ℕ) :=
    Nat.pos_of_ne_zero fun h => hne (sub_eq_zero.1 (Fin.ext (by simpa using h)))
  have k0' : (0 : ℝ) < ((i - j : Fin n) : ℕ) := by exact_mod_cast k0
  have k1 : (((i - j : Fin n) : ℕ) : ℝ) < n := by exact_mod_cast (i - j : Fin n).isLt
  have : 0 < Real.sin (Real.pi / n * ((i - j : Fin n) : ℕ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left k1 Real.pi_pos
  linarith

/-- **The constant `4/π` cannot be lowered**: for every `c < 4/π` there are sites (with weights `1`) and a point `o`
such that every site costs more than `c` times the cost of `o`. -/
theorem sharp (c : ℝ) (hc : c < 4 / Real.pi) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ p : Fin n → ℂ, Function.Injective p ∧
      ∃ o : ℂ, ∀ i, c * cost p (fun _ => 1) o < cost p (fun _ => 1) (p i) := by
  have hlim : Filter.Tendsto (fun n : ℕ => 4 / Real.pi * Real.cos (Real.pi / n / 2)) Filter.atTop (nhds (4 / Real.pi)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.pi / (n : ℝ) / 2) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat Real.pi).div_const 2
    have h2 := (Real.continuous_cos.tendsto 0).comp h1
    simpa using h2.const_mul (4 / Real.pi)
  obtain ⟨n, hn, hn2⟩ := ((hlim.eventually (lt_mem_nhds hc)).and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨n, hn2, fun j => corner n j, corner_injective hn2, 0, fun i => ?_⟩
  have hr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : cost (fun j : Fin n => corner n j) (fun _ => 1) 0 = n := by
    simp [cost, norm_corner, -Complex.norm_eq_abs]
  rw [e]
  refine lt_of_lt_of_le ?_ (cost_corner hn2 i)
  calc c * n < 4 / Real.pi * Real.cos (Real.pi / n / 2) * n := mul_lt_mul_of_pos_right hn hr
    _ = _ := by ring

/-- `c` is a valid bound: for all finite sets of at least two sites and all positive weights
some site costs at most `c` times the cost of any point `o`. -/
def ValidBound (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℂ) (m : Fin n → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    ∀ o : ℂ, ∃ i, cost p m (p i) ≤ c * cost p m o

/-- **The star Steiner ratio of the plane is `4/π`**: `4/π` is the least valid bound. -/
theorem starSteinerRatio : IsLeast {c : ℝ | ValidBound c} (4 / Real.pi) := by
  refine ⟨fun n hn p m hp hm o => ?_, fun c hc => ?_⟩
  · obtain ⟨i, hi⟩ := mainTheorem n hn p m hp hm o; exact ⟨i, hi.le⟩
  · by_contra h
    obtain ⟨n, hn, p, hp, o, ho⟩ := sharp c (not_le.1 h)
    obtain ⟨i, hi⟩ := hc n hn p (fun _ => 1) hp (fun _ => one_pos) o
    exact absurd (ho i) (not_lt.2 hi)

end Hub

#print axioms Hub.sharp
#print axioms Hub.starSteinerRatio
