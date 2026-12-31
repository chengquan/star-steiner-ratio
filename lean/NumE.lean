/-
NumE.lean: an upper bound of E(e^{-t}) by elementary functions, uniform in t > 0 (error about 1e-9), without elliptic integrals.
With Z = e^{-2t}: a_n² ≥ k r_n for n ≥ 64, r_n = (n-5/4)/((n-2)(n-1)n(n+1)), because a_n²/r_n increases, and ∑ r_n Z^n is elementary.
-/
import Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset

namespace Hub.C5

/-- `a_n²` as a rational number -/
def aq : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((n : ℚ) - 1 / 2) ^ 2 / ((n : ℚ) + 1) ^ 2 * aq n

lemma aq_eq (n : ℕ) : ((aq n : ℚ) : ℝ) = an n ^ 2 := by
  induction n with
  | zero => simp [aq, an_zero]
  | succ n ih => rw [aq, Rat.cast_mul, ih, an_succ, mul_pow, div_pow]; push_cast; ring

/-- `r_{j+3}` -/
def rq (j : ℕ) : ℚ := ((j : ℚ) + 7 / 4) / (((j : ℚ) + 1) * (j + 2) * (j + 3) * (j + 4))
def kq : ℚ := 15907725963/200000000000
def Ul : List ℕ :=
  [189344175734375001, 29688136034375001, 8084672984375001, 2920164029966518, 1259259678473773, 614004645367487,
   327757901278265, 187577644360285, 113452511042568, 71773803091226, 47130056349074, 31934143942703,
   22224777939056, 15828778796260, 11502415465073, 8507366335946, 6391102580571, 4868336898919, 3754658537048,
   2928166299967, 2306641299632, 1833610486918, 1469637645335, 1186764770452, 964895153928, 789397992723,
   649496033937, 537163924366, 446365008174, 372515758557, 312105429623, 262422913614, 221358531128,
   187258785861, 158818950617, 135002942805, 114983068593, 98094359939, 83799718522, 71663125696, 61328917448,
   52505651958, 44953478106, 38474189747, 32903352907, 28104042133, 23961832893, 20380779565, 17280170700,
   14591900219, 12258328968, 10230538363, 8466898916, 6931892622, 5595140873, 4430599340, 3415889035, 2531738791,
   1761519249, 1090852203, 507282229]

lemma Ul_len : Ul.length = 61 := by decide
lemma Ul_check : ((List.range 61).all fun j => decide (kq * rq j - aq (j + 3) ≤ (Ul.getD j 0 : ℚ) / 10 ^ 20)) = true := by
  decide +kernel
lemma base_check : kq * rq 61 ≤ aq 64 := by decide +kernel

lemma tail_check (j : ℕ) (hj : 61 ≤ j) : kq * rq j ≤ aq (j + 3) := by
  induction j, hj using Nat.le_induction with
  | base => exact base_check
  | succ j hj ih =>
    have hj1 : (61 : ℚ) ≤ j := by exact_mod_cast hj
    have h0 : 0 ≤ kq := by unfold kq; norm_num
    have e : aq (j + 1 + 3) = ((j : ℚ) + 5 / 2) ^ 2 / ((j : ℚ) + 4) ^ 2 * aq (j + 3) := by
      rw [show j + 1 + 3 = (j + 3) + 1 by ring, aq]; push_cast; congr 2 <;> ring
    rw [e]
    have h1 : rq (j + 1) ≤ ((j : ℚ) + 5 / 2) ^ 2 / ((j : ℚ) + 4) ^ 2 * rq j := by
      unfold rq; push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (j : ℚ) := by linarith
      rw [← sub_nonneg]; ring_nf; positivity
    calc kq * rq (j + 1) ≤ kq * (((j : ℚ) + 5 / 2) ^ 2 / ((j : ℚ) + 4) ^ 2 * rq j) := mul_le_mul_of_nonneg_left h1 h0
      _ = ((j : ℚ) + 5 / 2) ^ 2 / ((j : ℚ) + 4) ^ 2 * (kq * rq j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

/-- `∑ u_i Z^i` -/
noncomputable def pl : List ℕ → ℝ → ℝ
  | [], _ => 0
  | u :: U, Z => (u : ℝ) / 10 ^ 20 + Z * pl U Z

lemma pl_sum {Z : ℝ} (h0 : 0 ≤ Z) (h1 : Z ≤ 1) (U : List ℕ) : ∀ (a : ℕ → ℝ) (q V : ℝ), 0 ≤ q → q ≤ 1 →
    (∀ j < U.length, -a j ≤ (U.getD j 0 : ℝ) / 10 ^ 20) → (∀ j, U.length ≤ j → 0 ≤ a j) →
    HasSum (fun j => a j * (1 - q * Z ^ j)) V → -(pl U 1 - q * pl U Z) ≤ V := by
  induction U with
  | nil =>
    intro a q V hq hq1 _ h hs
    simp only [pl, mul_zero, sub_zero, neg_zero]
    refine hs.nonneg fun j => mul_nonneg (h j (Nat.zero_le _)) ?_
    have := mul_le_one₀ hq1 (pow_nonneg h0 j) (pow_le_one₀ h0 h1)
    linarith
  | cons u U ih =>
    intro a q V hq hq1 hu ht hs
    have hs' : HasSum (fun j => a (j + 1) * (1 - (q * Z) * Z ^ j)) (V - a 0 * (1 - q)) := by
      have := (hasSum_nat_add_iff' 1).2 hs
      simp only [sum_range_one, pow_zero, mul_one] at this
      convert this using 2 with j; ring
    have h2 := ih (fun j => a (j + 1)) (q * Z) _ (mul_nonneg hq h0) (mul_le_one₀ hq1 h0 h1)
      (fun j hj => by simpa using hu (j + 1) (by simpa using hj))
      (fun j hj => ht (j + 1) (by simpa using hj)) hs'
    have h3 := hu 0 (by simp)
    simp only [List.getD_cons_zero] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hq1)
    simp only [pl, one_mul]; nlinarith

lemma tele {g : ℕ → ℝ} (hg : Filter.Tendsto g Filter.atTop (nhds 0)) (h : ∀ j, g (j + 1) ≤ g j) :
    HasSum (fun j => g j - g (j + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.2 (h j))]
  have : ∀ n, ∑ j ∈ range n, (g j - g (j + 1)) = g 0 - g n := fun n => sum_range_sub' g n
  simp_rw [this]; simpa using hg.const_sub (g 0)

lemma rq_cast (j : ℕ) : ((rq j : ℚ) : ℝ) = ((j : ℝ) + 7 / 4) / (((j : ℝ) + 1) * (j + 2) * (j + 3) * (j + 4)) := by
  unfold rq; push_cast; ring

lemma rq_part (j : ℕ) : ((rq j : ℚ) : ℝ)
    = 1 / 8 * (1 / ((j : ℝ) + 1)) + 1 / 8 * (1 / ((j : ℝ) + 2)) - 5 / 8 * (1 / ((j : ℝ) + 3)) + 3 / 8 * (1 / ((j : ℝ) + 4)) := by
  rw [rq_cast]
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (j : ℝ) + 4 ≠ 0 := by positivity
  field_simp; ring

lemma rq_hasSum : HasSum (fun j => ((rq j : ℚ) : ℝ)) (1 / 8) := by
  have t : ∀ c : ℝ, Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + c)) Filter.atTop (nhds 0) := fun c => by
    simp_rw [one_div]
    exact Filter.Tendsto.inv_tendsto_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := tele (g := fun j : ℕ => 3 / 8 * (1 / ((j : ℝ) + 3)) * (1 / ((j : ℝ) + 2)) + 1 / 8 * (1 / ((j : ℝ) + 2)) * (1 / ((j : ℝ) + 1)))
    (by
      have h := (((t 3).const_mul (3 / 8)).mul (t 2)).add (((t 2).const_mul (1 / 8)).mul (t 1))
      rwa [show (3 / 8 * 0 * 0 + 1 / 8 * 0 * 0 : ℝ) = 0 by norm_num] at h)
    (fun j => by push_cast; gcongr <;> linarith)
  convert h using 1
  · funext j; rw [rq_cast]
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (j : ℝ) + 4 ≠ 0 := by positivity
    have h5 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h6 : (j : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h7 : (j : ℝ) + 1 + 3 ≠ 0 := by positivity
    push_cast; field_simp; ring
  · norm_num

/-- `(1-Z)²(Z+3)/(8Z)` -/
noncomputable def PZ (Z : ℝ) : ℝ := (1 - Z) ^ 2 * (Z + 3) / (8 * Z)

lemma rq_Z {Z : ℝ} (h0 : 0 < Z) (h1 : Z < 1) :
    HasSum (fun j => ((rq j : ℚ) : ℝ) * Z ^ (j + 3)) (PZ Z * -Real.log (1 - Z) - 3 / 8 + 7 / 16 * Z + 1 / 16 * Z ^ 2) := by
  have hl := Real.hasSum_pow_div_log_of_abs_lt_one (x := Z) (by rwa [abs_of_pos h0])
  have s1 := (hasSum_nat_add_iff' 1).2 hl
  have s2 := (hasSum_nat_add_iff' 2).2 hl
  have s3 := (hasSum_nat_add_iff' 3).2 hl
  have h := (((hl.mul_left (1 / 8 * Z ^ 2)).add (s1.mul_left (1 / 8 * Z))).sub (s2.mul_left (5 / 8))).add
    (s3.mul_left (3 / 8 / Z))
  have hz := h0.ne'
  convert h using 1
  · funext j; rw [rq_part]; push_cast
    have e4 : Z ^ (j + 3 + 1) = Z ^ (j + 3) * Z := pow_succ _ _
    have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (j : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (j : ℝ) + 4 ≠ 0 := by positivity
    rw [show (j : ℝ) + 1 + 1 = j + 2 by ring, show (j : ℝ) + 2 + 1 = j + 3 by ring, show (j : ℝ) + 3 + 1 = j + 4 by ring, e4]
    field_simp; ring
  · unfold PZ; simp only [sum_range_succ, sum_range_zero]; push_cast; field_simp; ring

/-- the upper bound of `E` -/
noncomputable def Eup (Z L : ℝ) : ℝ :=
  cc + kq * (PZ Z * L - 1 / 2 + 7 / 16 * Z + 1 / 16 * Z ^ 2) - 1 / 4 * (1 - Z) - 1 / 64 * (1 - Z ^ 2) + (pl Ul 1 - Z ^ 3 * pl Ul Z)

theorem Es_le {s L : ℝ} (h0 : 0 < s) (h1 : s < 1) (hL : -Real.log (1 - s ^ 2) ≤ L) : Es s ≤ Eup (s ^ 2) L := by
  set Z := s ^ 2 with hZ
  have hZ0 : 0 < Z := by positivity
  have hZ1 : Z < 1 := by rw [hZ]; exact pow_lt_one₀ h0.le h1 two_ne_zero
  have e1 := (E_summable zero_le_one le_rfl).hasSum
  have e2 := (E_summable h0.le h1.le).hasSum
  have h := e1.sub e2
  have h3 := (hasSum_nat_add_iff' 3).2 h
  have hr := (rq_hasSum.sub (rq_Z hZ0 hZ1)).mul_left ((kq : ℚ) : ℝ)
  have hs := h3.sub hr
  have key := pl_sum hZ0.le hZ1.le Ul (fun j => an (j + 3) ^ 2 - kq * rq j) (Z ^ 3) _ (by positivity)
    (pow_le_one₀ hZ0.le hZ1.le)
    (fun j hj => by
      have hc := List.all_eq_true.1 Ul_check j (List.mem_range.2 (by rwa [Ul_len] at hj))
      have hc' := of_decide_eq_true hc
      have h5 : ((kq * rq j - aq (j + 3) : ℚ) : ℝ) ≤ (((Ul.getD j 0 : ℚ) / 10 ^ 20 : ℚ) : ℝ) := by exact_mod_cast hc'
      push_cast at h5; rw [aq_eq] at h5; linarith)
    (fun j hj => by
      have hc := tail_check j (by rwa [Ul_len] at hj)
      have h5 : ((kq * rq j : ℚ) : ℝ) ≤ ((aq (j + 3) : ℚ) : ℝ) := by exact_mod_cast hc
      push_cast at h5; rw [aq_eq] at h5; show 0 ≤ an (j + 3) ^ 2 - kq * rq j; linarith)
    (by convert hs using 2 with j; simp only [one_pow, hZ]; ring)
  have hP : 0 ≤ PZ Z := by unfold PZ; positivity
  have hk : (0 : ℝ) ≤ kq := by unfold kq; push_cast; norm_num
  have hlog := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hP) hk
  have v1 : (∑' n, an n ^ 2 * (1 : ℝ) ^ (2 * n)) = cc := Es_one
  have v2 : (∑' n, an n ^ 2 * s ^ (2 * n)) = Es s := rfl
  have v3 : ∑ i ∈ range 3, (an i ^ 2 * (1 : ℝ) ^ (2 * i) - an i ^ 2 * s ^ (2 * i)) = 1 / 4 * (1 - Z) + 1 / 64 * (1 - Z ^ 2) := by
    simp only [sum_range_succ, sum_range_zero, an_succ, an_zero, hZ]; push_cast; ring
  rw [v1, v2, v3] at key
  unfold Eup; linarith

end Hub.C5

#print axioms Hub.C5.Es_le
