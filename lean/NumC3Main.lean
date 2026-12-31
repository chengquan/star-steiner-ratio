/-
NumC3Main.lean: T_k against the 200 terms, the range w ≥ 100, the kernel run, and eq:C3: `numC3 : NumC3`.
-/
import NumC3

open Finset

namespace Hub.C3
open Hub.C5 (eLo eHi eLo_le eHi_ge)

/-! ### the series of T_k -/

lemma ck_neg {k n : ℕ} (hn : 1 ≤ n) : ck k n < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := an_neg m
  have h2 := an_neg (m + k)
  unfold ck
  rw [show m + 1 + k = m + k + 1 by ring]
  nlinarith [mul_pos_of_neg_of_neg h1 h2]

lemma ck_rec (k n : ℕ) : 4 * ((n : ℝ) + 1) * (n + k + 1) * ck k (n + 1) = (2 * n - 1) * (2 * n + 2 * k - 1) * ck k n := by
  have h1 := an_rec n
  have h2 := an_rec (n + k)
  push_cast at h2
  unfold ck
  rw [show n + 1 + k = n + k + 1 by ring]
  calc _ = -8 * (((n : ℝ) + 1) * an (n + 1)) * (((n : ℝ) + k + 1) * an (n + k + 1)) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- `|c_{k,n}| (h(L⁻) + h(L⁺))` -/
noncomputable def tn (k : ℕ) (z : ℝ) (n : ℕ) : ℝ := -ck k n * (hh (lm k n) z + hh (lp k n) z)

lemma hh_nonneg {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) : 0 ≤ hh L z := by unfold hh; positivity
lemma hh_le {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) : hh L z ≤ 1 / L := by
  unfold hh; rw [div_le_div_iff₀ (by positivity) hL]; nlinarith

lemma tn_nonneg {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tn k z n :=
  mul_nonneg (by linarith [ck_neg (k := k) hn]) (add_nonneg (hh_nonneg (lm_pos hk hn) hz) (hh_nonneg lp_pos hz))

/-- one step of the telescoping bound of the tail -/
lemma tail_step {k n : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) (hn : 200 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    tn k z n ≤ 35 / 100 * -ck k n - 35 / 100 * -ck k (n + 1) := by
  have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hc := ck_neg (k := k) (show 1 ≤ n by omega)
  have h1 : hh (lm k n) z + hh (lp k n) z ≤ 1 / ((n : ℝ) - 1) := by
    have a1 := hh_le (lm_pos hk (show 1 ≤ n by omega)) hz
    have a2 := hh_le (lp_pos (k := k) (n := n)) hz
    have b1 : 2 * ((n : ℝ) - 1) ≤ lm k n := by unfold lm Lm; push_cast; linarith
    have b2 : 2 * ((n : ℝ) - 1) ≤ lp k n := by unfold lp Lp; push_cast; linarith
    have b0 : 0 < 2 * ((n : ℝ) - 1) := by linarith
    have c1 := one_div_le_one_div_of_le b0 b1
    have c2 := one_div_le_one_div_of_le b0 b2
    have e : 1 / ((n : ℝ) - 1) = 1 / (2 * ((n : ℝ) - 1)) + 1 / (2 * ((n : ℝ) - 1)) := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]; linarith
  have h2 := ck_rec k n
  have hq : 0 < 4 * ((n : ℝ) + 1) * (n + k + 1) := by positivity
  have h3 : ck k (n + 1) = (2 * n - 1) * (2 * n + 2 * k - 1) / (4 * ((n : ℝ) + 1) * (n + k + 1)) * ck k n := by
    rw [div_mul_eq_mul_div, eq_div_iff hq.ne', ← h2]; ring
  have h4 : 1 / ((n : ℝ) - 1) ≤ 35 / 100 * (1 - (2 * n - 1) * (2 * n + 2 * k - 1) / (4 * ((n : ℝ) + 1) * (n + k + 1))) := by
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    rw [one_sub_div hq.ne', ← mul_div_assoc, div_le_div_iff₀ hn1 hq]
    nlinarith [mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hk'), mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn'),
      mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hk2')]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h4) (show 0 ≤ -ck k n by linarith)
  unfold tn; rw [h3]; linarith

lemma tail_sum {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {n : ℕ} (hn : 200 ≤ n) {z : ℝ} (hz : 0 ≤ z) {V : ℝ}
    (h : HasSum (fun i => tn k z (n + i)) V) : V ≤ 35 / 100 * -ck k n := by
  have hp : ∀ M, ∑ i ∈ range M, tn k z (n + i) ≤ 35 / 100 * -ck k n - 35 / 100 * -ck k (n + M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ]
      have := tail_step hk hk2 (show 200 ≤ n + M by omega) hz
      rw [show n + (M + 1) = n + M + 1 by ring]; linarith
  refine le_of_tendsto' h.tendsto_sum_nat fun M => (hp M).trans ?_
  have := ck_neg (k := k) (show 1 ≤ n + M by omega)
  linarith

lemma SR_ge {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {z : ℝ} (hz : 0 ≤ z) : ∀ (l : List ℕ) (C n : ℕ) (V : ℝ), 1 ≤ n →
    10 ^ 20 * -ck k n ≤ C → chain k n (C :: l) = true → HasSum (fun i => tn k z (n + i)) V → V ≤ SR k z n (C :: l) := by
  intro l
  induction l with
  | nil =>
    intro C n V hn hC hc hs
    simp only [chain, decide_eq_true_eq] at hc
    refine (tail_sum hk hk2 hc hz hs).trans ?_
    simp only [SR]
    have : -ck k n ≤ (C : ℝ) / 10 ^ 20 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  | cons C' l ih =>
    intro C n V hn hC hc hs
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hcR : (2 * (n : ℝ) - 1) * (2 * n + 2 * k - 1) * C ≤ 4 * ((n : ℝ) + 1) * (n + k + 1) * C' := by
      have h1 : (((2 * n - 1) * (2 * n + 2 * k - 1) * C : ℕ) : ℝ) ≤ ((4 * (n + 1) * (n + k + 1) * C' : ℕ) : ℝ) := Nat.cast_le.2 hc1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h1
      push_cast at h1; linarith
    have hC' : 10 ^ 20 * -ck k (n + 1) ≤ C' := by
      have hq : 0 < 4 * ((n : ℝ) + 1) * (n + k + 1) := by positivity
      refine le_of_mul_le_mul_left ?_ hq
      have h2 := ck_rec k n
      have h3 := mul_le_mul_of_nonneg_left hC (show 0 ≤ (2 * (n : ℝ) - 1) * (2 * n + 2 * k - 1) from
        mul_nonneg (by linarith) (by linarith))
      calc _ = -(10 ^ 20 * (4 * ((n : ℝ) + 1) * (n + k + 1) * ck k (n + 1))) := by ring
        _ = (2 * (n : ℝ) - 1) * (2 * n + 2 * k - 1) * (10 ^ 20 * -ck k n) := by rw [h2]; ring
        _ ≤ _ := h3.trans hcR
    have hs' : HasSum (fun i => tn k z (n + 1 + i)) (V - tn k z n) := by
      have := (hasSum_nat_add_iff' 1).2 hs
      simp only [sum_range_one, add_zero] at this
      convert this using 2 with i; congr 1; ring
    have h4 := ih C' (n + 1) _ (by omega) hC' hc2 hs'
    simp only [SR]
    have h5 : tn k z n ≤ (C : ℝ) / 10 ^ 20 * (hh (lm k n) z + hh (lp k n) z) := by
      unfold tn
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hh_nonneg (lm_pos hk hn) hz) (hh_nonneg lp_pos hz))
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

lemma ck_zero {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) : ck k 0 = (c4 k : ℝ) / 4 := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · rw [ck_one]; norm_num [c4]
  · rw [ck_two]; norm_num [c4]

/-- `T_k(w)` is at least the 200 terms -/
theorem Tk_ge {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {C : ℕ} {CL : List ℕ} (hC : 10 ^ 20 * -ck k 1 ≤ C)
    (hc : chain k 1 (C :: CL) = true) {w : ℝ} (_hw : w ≠ 0) :
    (c4 k : ℝ) / 4 * hh (lm k 0) (w ^ 2) + (c4 k : ℝ) / 4 * hh (lp k 0) (w ^ 2) + -SR k (w ^ 2) 1 (C :: CL) ≤ Tk k w := by
  have hz : 0 ≤ w ^ 2 := sq_nonneg w
  have et : ∀ n : ℕ, -2 * an n * an (n + k) *
    (((k : ℝ) - 1 / 2 + 2 * n - px) / (((k : ℝ) - 1 / 2 + 2 * n - px) ^ 2 + w ^ 2)
      + ((k : ℝ) - 1 / 2 + 2 * n + px) / (((k : ℝ) - 1 / 2 + 2 * n + px) ^ 2 + w ^ 2))
      = -tn k (w ^ 2) n := fun n => by
    have e1 : (k : ℝ) - 1 / 2 + 2 * n - px = lm k n := by unfold lm Lm px; push_cast; ring
    have e2 : (k : ℝ) - 1 / 2 + 2 * n + px = lp k n := by unfold lp Lp px; push_cast; ring
    rw [e1, e2]; unfold tn ck hh; ring
  have hsum : Summable (fun n => tn k (w ^ 2) n) := by
    rw [← summable_nat_add_iff 1]
    have hs := ((summable_nat_add_iff 1).2 (ck_summable k)).mul_right (1 / lm k 1 + 1 / lp k 1)
    refine Summable.of_nonneg_of_le (fun n => tn_nonneg hk (by omega) hz) (fun n => ?_) hs
    have hc := ck_neg (k := k) (show 1 ≤ n + 1 by omega)
    unfold tn; rw [abs_of_neg hc]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
    · refine (hh_le (lm_pos hk (by omega)) hz).trans (one_div_le_one_div_of_le (lm_pos hk le_rfl) ?_)
      unfold lm Lm; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · refine (hh_le lp_pos hz).trans (one_div_le_one_div_of_le lp_pos ?_)
      unfold lp Lp; push_cast; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have hV := (hasSum_nat_add_iff' 1).2 hsum.hasSum
  have h := SR_ge hk hk2 hz CL C 1 _ le_rfl hC hc (by convert hV using 2 with i; congr 1; ring)
  have hT : Tk k w = -∑' n, tn k (w ^ 2) n := by unfold Tk; rw [tsum_congr et, tsum_neg]
  have h0 : tn k (w ^ 2) 0 = -((c4 k : ℝ) / 4 * hh (lm k 0) (w ^ 2) + (c4 k : ℝ) / 4 * hh (lp k 0) (w ^ 2)) := by
    unfold tn; rw [ck_zero hk hk2]; ring
  rw [sum_range_one, h0] at h
  rw [hT]; linarith

/-! ### the Gaussians -/

/-- the sum `∑ λ (π/γ)^(1/2) e^{-w²/(4γ)}` over a list of (1000 γ, 10^7 λ) -/
noncomputable def Lh : List (ℕ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | c :: l, z => (c.2 : ℝ) / 10 ^ 7 * √(Real.pi / ((c.1 : ℝ) / 1000)) * Real.exp (-(250 / (c.1 : ℝ) * z)) + Lh l z

lemma mu_le {c : ℕ × ℤ × ℤ} (h : muOK c = true) :
    0 < c.1 ∧ (c.2.2 : ℝ) / 10 ^ 20 ≤ (c.2.1 : ℝ) / 10 ^ 7 * √(Real.pi / ((c.1 : ℝ) / 1000)) := by
  simp only [muOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, h⟩ := h
  refine ⟨hg, ?_⟩
  have hg' : (0 : ℝ) < c.1 := by exact_mod_cast hg
  have hq : 0 ≤ Real.pi / ((c.1 : ℝ) / 1000) := by have := Real.pi_pos; positivity
  have hs := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg (Real.pi / ((c.1 : ℝ) / 1000))
  set r := √(Real.pi / ((c.1 : ℝ) / 1000)) with hr
  have hrr : r ^ 2 * c.1 = 1000 * Real.pi := by rw [hs]; field_simp; ring
  split_ifs at h with hl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hl' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast hl
    have h2 : ((c.2.2 ^ 2 * 10 ^ 11 * c.1 : ℤ) : ℝ) ≤ ((10 ^ 20 * c.2.1 ^ 2 * 314159265358979323846 : ℤ) : ℝ) := Int.cast_le.2 h.2
    push_cast at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    have hp : (314159265358979323846 : ℝ) / 10 ^ 20 ≤ Real.pi := by have := Real.pi_gt_d20; norm_num at this ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg (c.2.1 : ℝ))
    refine le_of_mul_le_mul_right ?_ hg'
    calc ((c.2.2 : ℝ) / 10 ^ 20) ^ 2 * c.1 = (c.2.2 : ℝ) ^ 2 * 10 ^ 11 * c.1 / 10 ^ 51 := by ring
      _ ≤ (10 ^ 20 * (c.2.1 : ℝ) ^ 2 * 314159265358979323846) / 10 ^ 51 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (c.2.1 : ℝ) ^ 2 * (314159265358979323846 / 10 ^ 20) / 10 ^ 11 := by ring
      _ ≤ (c.2.1 : ℝ) ^ 2 * Real.pi / 10 ^ 11 := by gcongr
      _ = ((c.2.1 : ℝ) / 10 ^ 7) ^ 2 * (r ^ 2 * c.1) := by rw [hrr]; ring
      _ = _ := by ring
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hl' : (c.2.1 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hl).le
    have hm' : (c.2.2 : ℝ) ≤ 0 := by exact_mod_cast h.1
    have h2 : ((10 ^ 20 * c.2.1 ^ 2 * 314159265358979323847 : ℤ) : ℝ) ≤ ((c.2.2 ^ 2 * 10 ^ 11 * c.1 : ℤ) : ℝ) := Int.cast_le.2 h.2
    push_cast at h2
    have hp : Real.pi ≤ (314159265358979323847 : ℝ) / 10 ^ 20 := by have := Real.pi_lt_d20; norm_num at this ⊢; linarith
    have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg (c.2.1 : ℝ))
    have key : -((c.2.1 : ℝ) / 10 ^ 7 * r) ≤ -((c.2.2 : ℝ) / 10 ^ 20) := by
      refine le_of_sq_le_sq ?_ (by rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg hm' (by positivity))
      refine le_of_mul_le_mul_right ?_ hg'
      calc (-((c.2.1 : ℝ) / 10 ^ 7 * r)) ^ 2 * c.1 = ((c.2.1 : ℝ) / 10 ^ 7) ^ 2 * (r ^ 2 * c.1) := by ring
        _ = (c.2.1 : ℝ) ^ 2 * Real.pi / 10 ^ 11 := by rw [hrr]; ring
        _ ≤ (c.2.1 : ℝ) ^ 2 * (314159265358979323847 / 10 ^ 20) / 10 ^ 11 := by gcongr
        _ = (10 ^ 20 * (c.2.1 : ℝ) ^ 2 * 314159265358979323847) / 10 ^ 51 := by ring
        _ ≤ (c.2.2 : ℝ) ^ 2 * 10 ^ 11 * c.1 / 10 ^ 51 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    linarith

lemma ER_le (z : ℝ) : ∀ l : List (ℕ × ℤ × ℤ), l.all muOK = true → ER l z ≤ Lh (l.map fun c => (c.1, c.2.1)) z := by
  intro l
  induction l with
  | nil => intro _; simp [ER, Lh]
  | cons c l ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [ER, Lh, List.map_cons]
    exact add_le_add (mul_le_mul_of_nonneg_right (mu_le h.1).2 (Real.exp_pos _).le) (ih h.2)

lemma Lh_append (z : ℝ) (l l' : List (ℕ × ℤ)) : Lh (l ++ l') z = Lh l z + Lh l' z := by
  induction l with
  | nil => simp [Lh]
  | cons c l ih =>
    show Lh (c :: (l ++ l')) z = _
    simp only [Lh, ih]; ring

lemma Lh_Fh (f : ℕ × ℤ × ℤ → ℤ) (w : ℝ) (l : List (ℕ × ℤ × ℤ)) (hl : ∀ c ∈ l, 0 < c.1) :
    Lh (l.map fun c => (c.1, f c)) (w ^ 2) = Fh (fun c => (f c : ℝ) / 10 ^ 7) l w := by
  induction l with
  | nil => simp [Lh, Fh]
  | cons c l ih =>
    have hc : (0 : ℝ) < c.1 := by exact_mod_cast hl c (List.mem_cons_self _ _)
    have ih' := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, Lh, Fh, List.sum_cons] at ih' ⊢
    rw [ih', mul_assoc]; congr 4
    unfold gmj; field_simp; ring

/-- the last entry (1000, -200000) is the right side of eq:C3 -/
lemma Lh_rhs (w : ℝ) : Lh [(1000, -200000)] (w ^ 2) = -(0.02 * √Real.pi * Real.exp (-w ^ 2 / 4)) := by
  simp only [Lh]
  have e1 : Real.pi / (((1000 : ℕ) : ℝ) / 1000) = Real.pi := by norm_num
  have e2 : -(250 / ((1000 : ℕ) : ℝ) * w ^ 2) = -w ^ 2 / 4 := by push_cast; ring
  rw [e1, e2]; push_cast; ring

/-! ### `w ≥ 100` -/

/-- the negative Gaussians -/
noncomputable def EN : List (ℕ × ℤ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | c :: l, z => (if c.2.2 < 0 then -(c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z)) else 0) + EN l z
def ENu : List (ℕ × ℤ × ℤ) → ℤ
  | [] => 0
  | c :: l => (if c.2.2 < 0 then -c.2.2 * (eHi (Xz 10000000 c.1) : ℤ) else 0) + ENu l

lemma EN_ge (z : ℝ) : ∀ l, -EN l z ≤ ER l z := by
  intro l
  induction l with
  | nil => simp [EN, ER]
  | cons c l ih =>
    simp only [EN, ER]
    split_ifs with h
    · have : -(c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z)) = -((c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z))) := by ring
      linarith
    · have h' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast not_lt.1 h
      have : 0 ≤ (c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z)) := by positivity
      linarith

/-- `z² e^{-κz}` decreases for `z ≥ 2/κ` -/
lemma sq_exp_le {κ z : ℝ} (hκ : 2 / 10 ^ 4 ≤ κ) (hz : 10 ^ 4 ≤ z) :
    z ^ 2 * Real.exp (-(κ * z)) ≤ 10 ^ 8 * Real.exp (-(κ * 10 ^ 4)) := by
  have h1 : z / 10 ^ 4 ≤ Real.exp (z / 10 ^ 4 - 1) := by have := Real.add_one_le_exp (z / 10 ^ 4 - 1); linarith
  have h2 : (z / 10 ^ 4) ^ 2 ≤ Real.exp (κ * (z - 10 ^ 4)) := by
    calc (z / 10 ^ 4) ^ 2 ≤ Real.exp (z / 10 ^ 4 - 1) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 / 10 ^ 4 * (z - 10 ^ 4)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ (by linarith))
  have e : Real.exp (-(κ * 10 ^ 4)) = Real.exp (κ * (z - 10 ^ 4)) * Real.exp (-(κ * z)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(κ * z))).le
  rw [← e] at h3
  calc _ = 10 ^ 8 * ((z / 10 ^ 4) ^ 2 * Real.exp (-(κ * z))) := by ring
    _ ≤ _ := by gcongr

lemma EN_le {z : ℝ} (hz : 10 ^ 4 ≤ z) : ∀ l : List (ℕ × ℤ × ℤ), (∀ c ∈ l, 0 < c.1 ∧ c.1 ≤ 1250000) →
    z ^ 2 * EN l z ≤ 10 ^ 8 * ((ENu l : ℝ) / 10 ^ 40) := by
  intro l
  induction l with
  | nil => intro _; simp [EN, ENu]
  | cons c l ih =>
    intro h
    have hc := h c (List.mem_cons_self _ _)
    have ih' := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hc1 : (0 : ℝ) < c.1 := by exact_mod_cast hc.1
    have hc2 : (c.1 : ℝ) ≤ 1250000 := by exact_mod_cast hc.2
    simp only [EN, ENu]
    split_ifs with hn
    · have hn' : 0 ≤ -(c.2.2 : ℝ) := by have : (c.2.2 : ℝ) < 0 := by exact_mod_cast hn
                                        linarith
      have h1 := sq_exp_le (κ := 250 / (c.1 : ℝ)) (by rw [div_le_div_iff₀ (by positivity) hc1]; linarith) hz
      have h2 := e_hi 10000000 hc.1
      have hz4 : zm 10000000 = 10 ^ 4 := by unfold zm; norm_num
      rw [hz4] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ -(c.2.2 : ℝ) / 10 ^ 20 by positivity)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ -(c.2.2 : ℝ) * 10 ^ 8 / 10 ^ 40 by positivity)
      rw [Int.cast_add, mul_add]
      have e1 : (10 : ℝ) ^ 8 * (((-c.2.2 * (eHi (Xz 10000000 c.1) : ℤ) : ℤ) : ℝ) + (ENu l : ℝ)) / 10 ^ 40
          = -(c.2.2 : ℝ) * 10 ^ 8 / 10 ^ 40 * (eHi (Xz 10000000 c.1) : ℝ) + 10 ^ 8 * ((ENu l : ℝ) / 10 ^ 40) := by push_cast; ring
      rw [← mul_div_assoc, e1]
      refine add_le_add (le_trans (le_of_eq (by ring)) (h3.trans (le_trans (le_of_eq (by ring)) h4))) ih'
    · rw [Int.cast_add, mul_add]; push_cast; rw [mul_zero, zero_add, zero_add]; exact ih'

lemma T_large {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {w : ℝ} (hw : 100 ≤ w) : 1.9 / w ^ 3 ≤ Tk k w := by
  have hw0 : 0 < w := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  have hpi := Real.pi_gt_three
  have hA : AA (w / 2) (xx k 2.4) ≤ 0.09 := by
    refine (AA_le_inv (by linarith) _).trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ hw0]; linarith
  have hA0 : 0 ≤ AA (w / 2) (xx k 2.4) := AA_nonneg (by linarith) _
  have hcos : 0.99 ≤ Real.cos (AA (w / 2) (xx k 2.4)) := by
    have := Real.one_sub_sq_div_two_le_cos (x := AA (w / 2) (xx k 2.4))
    have h2 := pow_le_pow_left₀ hA0 hA 2
    norm_num at h2; linarith
  have h := TT_lower' hk hw0 (p := 2.4) (by norm_num) (by norm_num) (by unfold xx; linarith) (by linarith) (by linarith)
  rw [Tk_eq_TT]
  refine le_trans ?_ h
  have hB : ((k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2 ≤ (1.002 * w) ^ 2 := by
    have h1 : ((k : ℝ) + 3 / 2 + 2.4) ^ 2 ≤ 5.9 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 100 ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
    linarith
  have hB0 : 0 < ((k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2 := by positivity
  have h3 : ((1.002 * w) ^ 2) ^ (-(3 / 2) : ℝ) ≤ (((k : ℝ) + 3 / 2 + 2.4) ^ 2 + w ^ 2) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_nonpos hB0 hB (by norm_num)
  have h4 : ((1.002 * w) ^ 2) ^ (-(3 / 2) : ℝ) = ((1.002 * w) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (1.002 * w) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(3 / 2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [h4] at h3
  calc 1.9 / w ^ 3 ≤ 2 * 0.99 * ((1.002 * w) ^ 3)⁻¹ := by
        rw [mul_pow, mul_inv, div_eq_mul_inv, ← mul_assoc]
        have : 0 ≤ (w ^ 3)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right (by norm_num) this
    _ ≤ _ := by gcongr

/-! ### the kernel run -/
set_option maxRecDepth 100000

def rhsL : List (ℕ × ℤ) := [(1000, -200000)]
def shape : List Pt → Bool
  | p :: q :: l => decide (p.m = 0) && decide (((q :: l).getLast (List.cons_ne_nil _ _)).m = 10000000)
  | _ => false
def firstOK (k : ℕ) : List ℕ → Bool
  | C :: _ => decide (10 ^ 20 ≤ 2 ^ (k + 2) * C)
  | [] => false

lemma m1a : mL1.map (fun c => (c.1, c.2.1)) = certL.map (fun c => (c.1, c.2.1)) ++ rhsL := by decide +kernel
lemma m2a : mL2.map (fun c => (c.1, c.2.1)) = certL.map (fun c => (c.1, c.2.2)) ++ rhsL := by decide +kernel
lemma m1b : mL1.all muOK = true := by decide +kernel
lemma m2b : mL2.all muOK = true := by decide +kernel
lemma m1c : (mL1.all fun c => decide (0 < c.1) && decide (c.1 ≤ 1250000)) = true := by decide +kernel
lemma m2c : (mL2.all fun c => decide (0 < c.1) && decide (c.1 ≤ 1250000)) = true := by decide +kernel
lemma m1d : ENu mL1 ≤ 10 ^ 34 := by decide +kernel
lemma m2d : ENu mL2 ≤ 10 ^ 34 := by decide +kernel
lemma f1 : firstOK 1 cL1 = true := by decide +kernel
lemma f2 : firstOK 2 cL2 = true := by decide +kernel
lemma ch1 : chain 1 1 cL1 = true := by decide +kernel
lemma ch2 : chain 2 1 cL2 = true := by decide +kernel
lemma pt1 : (pL1.all (ptOK 1 cL1 mL1)) = true := by decide +kernel
lemma pt2 : (pL2.all (ptOK 2 cL2 mL2)) = true := by decide +kernel
lemma ce1 : cells pL1 = true := by decide +kernel
lemma ce2 : cells pL2 = true := by decide +kernel
lemma sh1 : shape pL1 = true := by decide +kernel
lemma sh2 : shape pL2 = true := by decide +kernel

lemma ck_first {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) : -ck k 1 = 1 / 2 ^ (k + 2) := by
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · unfold ck; simp only [an_succ, an_zero]; norm_num [an_succ, an_zero]
  · unfold ck; simp only [an_succ, an_zero]; norm_num [an_succ, an_zero]

/-- eq:C3 for one `k` from the checks -/
lemma finish {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {CL : List ℕ} {ML : List (ℕ × ℤ × ℤ)} {P : List Pt} {f : ℕ × ℤ × ℤ → ℤ}
    (ha : ML.map (fun c => (c.1, c.2.1)) = certL.map (fun c => (c.1, f c)) ++ rhsL) (hb : ML.all muOK = true)
    (hc : (ML.all fun c => decide (0 < c.1) && decide (c.1 ≤ 1250000)) = true) (hd : ENu ML ≤ 10 ^ 34)
    (hf : firstOK k CL = true) (hch : chain k 1 CL = true) (hP : P.all (ptOK k CL ML) = true) (hce : cells P = true)
    (hsh : shape P = true) {w : ℝ} (hw : 0 < w) :
    0.02 * √Real.pi * Real.exp (-w ^ 2 / 4) < Tk k w + Fh (fun c => (f c : ℝ) / 10 ^ 7) certL w := by
  have hc' : ∀ c ∈ ML, 0 < c.1 ∧ c.1 ≤ 1250000 := fun c h => by
    have := List.all_eq_true.1 hc c h
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  have hG := ER_le (w ^ 2) ML hb
  rw [ha, Lh_append, Lh_Fh f w certL cert_pos] at hG
  have hR : Lh rhsL (w ^ 2) = _ := Lh_rhs w
  rw [hR] at hG
  suffices h : 0 < Tk k w + ER ML (w ^ 2) by linarith
  rcases le_total w 100 with h1 | h1
  · match CL, P, hf, hch, hP, hsh, hce with
    | C :: CL, p :: q :: l, hf, hch, hP, hsh, hce =>
      simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at hsh
      simp only [firstOK, decide_eq_true_eq] at hf
      have hC : 10 ^ 20 * -ck k 1 ≤ C := by
        rw [ck_first hk hk2, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
        have : ((10 ^ 20 : ℕ) : ℝ) ≤ ((2 ^ (k + 2) * C : ℕ) : ℝ) := Nat.cast_le.2 hf
        push_cast at this; linarith
      have h2 := Tk_ge hk hk2 hC hch hw.ne'
      have h3 := cells_sound hk hk2 (fun c h => (hc' c h).1) l p q (fun x hx => List.all_eq_true.1 hP x hx) hce (w ^ 2)
        (by rw [hsh.1]; unfold zm; simp; positivity)
        (by rw [hsh.2]; unfold zm; have := pow_le_pow_left₀ hw.le h1 2; push_cast; norm_num at this ⊢; exact this)
      unfold GG3 at h3; linarith
  · have h2 := T_large hk hk2 h1
    have h3 := EN_ge (w ^ 2) ML
    have hz : 10 ^ 4 ≤ w ^ 2 := by have := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at this ⊢; exact this
    have h4 := EN_le hz ML hc'
    have h5 : (ENu ML : ℝ) ≤ 10 ^ 34 := by exact_mod_cast hd
    have h6 : (w ^ 2) ^ 2 * EN ML (w ^ 2) ≤ 100 := by
      refine h4.trans ?_
      calc (10 : ℝ) ^ 8 * ((ENu ML : ℝ) / 10 ^ 40) ≤ 10 ^ 8 * (10 ^ 34 / 10 ^ 40) := by gcongr
        _ = 100 := by norm_num
    have h7 : (w ^ 2) ^ 2 * (1.9 / w ^ 3) = 1.9 * w := by field_simp; ring
    have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (w ^ 2) ^ 2 by positivity)
    have h9 : 0 < (w ^ 2) ^ 2 * (Tk k w - EN ML (w ^ 2)) := by rw [mul_sub]; linarith
    have h10 : 0 < Tk k w - EN ML (w ^ 2) := by
      by_contra hn; push_neg at hn
      exact absurd h9 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
    linarith

/-- **eq:C3** -/
theorem numC3 : NumC3 := fun w hw =>
  ⟨finish (f := fun c => c.2.1) le_rfl (by norm_num) m1a m1b m1c m1d f1 ch1 pt1 ce1 sh1 hw,
   finish (f := fun c => c.2.2) (by norm_num) le_rfl m2a m2b m2c m2d f2 ch2 pt2 ce2 sh2 hw⟩

end Hub.C3

#print axioms Hub.C3.numC3
