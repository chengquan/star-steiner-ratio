/-
Tails.lean: proof of `NumRN` (r_N = 7.84e-4) and `NumR0` (r_0 = 9.46e-4) with the window s₀ = 0.06.
k ≤ 60: table `vb`; 60 < k ≤ 200000: TailA.lean; k > 200000: telescoping.
-/
import TailA

open Finset Real
set_option linter.unusedVariables false

namespace Hub

lemma teleT (n m : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range m, 1 / (((i + n : ℕ) : ℝ) ^ 2 - 1 / 4) ≤ 1 / ((n : ℝ) - 1 / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : ∑ i ∈ range m, 1 / (((i + n : ℕ) : ℝ) ^ 2 - 1 / 4) = 1 / ((n : ℝ) - 1 / 2) - 1 / ((m : ℝ) + n - 1 / 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [sum_range_succ, ih]; push_cast
      have a : (m : ℝ) + n - 1 / 2 ≠ 0 := by linarith
      have b : (m : ℝ) + 1 + n - 1 / 2 ≠ 0 := by linarith
      have c : ((m : ℝ) + n) ^ 2 - 1 / 4 ≠ 0 := by
        have : ((m : ℝ) + n) ^ 2 - 1 / 4 = (m + n - 1 / 2) * (m + 1 + n - 1 / 2) := by ring
        rw [this]; exact mul_ne_zero a b
      have d : 1 / (((m : ℝ) + n) ^ 2 - 1 / 4) = 1 / ((m : ℝ) + n - 1 / 2) - 1 / ((m : ℝ) + 1 + n - 1 / 2) := by
        rw [div_sub_div _ _ a b, div_eq_div_iff c (mul_ne_zero a b)]; ring
      linarith
  rw [this]
  have : 0 ≤ 1 / ((m : ℝ) + n - 1 / 2) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact one_div_nonneg.2 (by linarith)
  linarith

/-- err₁ for a sequence between `0` and `1/(k²-1/4)`; the first 60 terms by the sums `S1`, `S2` -/
lemma err_phi {φ : ℕ → ℝ} {S1 S2 : ℝ} (h0 : ∀ k, 1 ≤ k → 0 ≤ φ k) (h1 : ∀ k : ℕ, 61 ≤ k → φ k ≤ 1.0000673 * (1 / (k : ℝ) ^ 2))
    (h2 : ∀ k : ℕ, 1 ≤ k → φ k ≤ 1 / ((k : ℝ) ^ 2 - 1 / 4))
    (s1 : ∑ i ∈ range 60, φ (i + 1) ^ 2 * (vb (i + 1) : ℝ) ≤ S1) (s2 : ∑ i ∈ range 60, φ (i + 1) ≤ S2) :
    err1 φ ≤ √(1.5e-8 * (S1 + 0.1505)) + 1.5e-5 * S2 + 1.3743e-6 + 1 / 200000.5 := by
  have hnz : nz = 60 + 199940 := by unfold nz; norm_num
  have hw : err1 φ ≤ errW 1 φ + tailS φ := add_le_add_right (Finset.inf'_le _ (mem_univ 1)) _
  have k1 : ∀ i : ℕ, 60 + i + 1 = 61 + i := fun i => by ring
  have hsq : ∀ i : ℕ, φ (61 + i) ^ 2 * Vk 1 (61 + i) ≤ 1.0001347 * (Vk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2) ^ 2) := fun i => by
    have := pow_le_pow_left₀ (h0 (61 + i) (by omega)) (h1 (61 + i) (by omega)) 2
    have h3 := mul_le_mul_of_nonneg_right this (Vk_nonneg tkPos 1 (61 + i))
    have h4 : 0 ≤ Vk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2) ^ 2 := mul_nonneg (Vk_nonneg tkPos 1 _) (sq_nonneg _)
    generalize 1 / ((61 + i : ℕ) : ℝ) ^ 2 = X at *
    generalize Vk 1 (61 + i) = V at *
    have e : (1.0000673 * X) ^ 2 * V = 1.0000673 ^ 2 * (V * X ^ 2) := by ring
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (by norm_num) h4)
  have hS : ∑ k ∈ range nz, φ (k + 1) ^ 2 * Vk 1 (k + 1) ≤ S1 + 0.1505 := by
    rw [hnz, sum_range_add]; simp only [k1]
    refine add_le_add (le_trans (sum_le_sum fun i hi => ?_) s1) ((sum_le_sum fun i _ => hsq i).trans ?_)
    · exact mul_le_mul_of_nonneg_left (Vk_le_vb 1 (by omega) (by have := mem_range.1 hi; omega)) (sq_nonneg _)
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sumV1 199940) (by norm_num)).trans (by norm_num)
  have hl : ∑ k ∈ range nz, |φ (k + 1)| * lk 1 (k + 1) ≤ 1.5e-5 * S2 + 1.3743e-6 := by
    rw [hnz, sum_range_add]; simp only [k1]
    refine add_le_add ?_ ?_
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s2 (by norm_num))
      rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [abs_of_nonneg (h0 _ (by omega))]; unfold lk Asp; rw [if_pos (by omega)]; ring
    · have : ∀ i ∈ range 199940, |φ (61 + i)| * lk 1 (61 + i) ≤ 1.0000673 * (lk 1 (61 + i) * (1 / ((61 + i : ℕ) : ℝ) ^ 2)) := fun i _ => by
        rw [abs_of_nonneg (h0 _ (by omega))]
        have := mul_le_mul_of_nonneg_right (h1 (61 + i) (by omega)) (lk_nonneg 1 (61 + i)); linarith
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left sumL1 (by norm_num)).trans (by norm_num)
  have ht : tailS φ ≤ 1 / 200000.5 := by
    unfold tailS
    refine tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun m => ?_
    have h := teleT (nz + 1) m (by omega)
    refine le_trans (sum_le_sum fun i _ => ?_) (h.trans (le_of_eq ?_))
    · rw [abs_of_nonneg (h0 _ (by omega)), add_assoc]; exact h2 _ (by omega)
    · rw [hnz]; push_cast; norm_num
  have hr : √(eps0 * ∑ k ∈ range nz, φ (k + 1) ^ 2 * Vk 1 (k + 1)) ≤ √(1.5e-8 * (S1 + 0.1505)) := by
    unfold eps0; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS (by norm_num))
  unfold errW at hw; linarith

lemma sq_low {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (k : ℝ) ^ 2 - 1 / 4 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

lemma hR0a : hsum (fun i => (1 / ((i : ℚ) + 1) ^ 2) ^ 2 * vb (i + 1)) 60 ≤ 55.668 := by decide +kernel
lemma hR0b : hsum (fun i => 1 / ((i : ℚ) + 1) ^ 2) 60 ≤ 1.62841 := by decide +kernel
lemma hRNa : hsum (fun i => (1 / (((i : ℚ) + 1) ^ 2 - 1 / 4)) ^ 2 * vb (i + 1)) 60 ≤ 95.0485 := by decide +kernel
lemma hRNb : hsum (fun i => 1 / (((i : ℚ) + 1) ^ 2 - 1 / 4)) 60 ≤ 1.98348 := by decide +kernel

theorem numR0 : NumR0 := by
  unfold NumR0
  have a := (Rat.cast_le (K := ℝ)).2 hR0a
  have b := (Rat.cast_le (K := ℝ)).2 hR0b
  rw [hsum_cast] at a b
  push_cast at a b
  refine (err_phi (S1 := 55.668) (S2 := 1.62841) (fun k _ => by positivity) (fun k _ => ?_) (fun k hk => ?_) ?_ ?_).trans ?_
  · have : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  · exact one_div_le_one_div_of_le (sq_low hk) (by linarith)
  · push_cast; exact a
  · push_cast; exact b
  · have : √(1.5e-8 * (55.668 + 0.1505)) ≤ 9.1504e-4 := by
      apply Real.sqrt_le_iff.2; constructor <;> norm_num
    norm_num at this ⊢; linarith

theorem numRN : NumRN := by
  unfold NumRN
  have a := (Rat.cast_le (K := ℝ)).2 hRNa
  have b := (Rat.cast_le (K := ℝ)).2 hRNb
  rw [hsum_cast] at a b
  push_cast at a b
  have hpi := Real.pi_pos
  have e : dk = fun k : ℕ => 2 / π * (1 / ((k : ℝ) ^ 2 - 1 / 4)) := by
    funext k; unfold dk
    rw [show 4 * (k : ℝ) ^ 2 - 1 = 4 * ((k : ℝ) ^ 2 - 1 / 4) by ring, div_mul_eq_div_div]; ring
  have h := err_phi (φ := fun k => 1 / ((k : ℝ) ^ 2 - 1 / 4)) (S1 := 95.0485) (S2 := 1.98348)
    (fun k hk => (one_div_pos.2 (sq_low hk)).le) (fun k hk => by
      have h1 : (61 : ℝ) ≤ k := by exact_mod_cast hk
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith) (fun k _ => le_rfl)
    (by push_cast; exact a) (by push_cast; exact b)
  rw [e]
  refine (err1_smul tkPos (by positivity : (0 : ℝ) ≤ 2 / π) _).trans ?_
  have h2 : √(1.5e-8 * (95.0485 + 0.1505)) ≤ 1.19500e-3 := by
    apply Real.sqrt_le_iff.2; constructor <;> norm_num
  have h3 : 2 / π ≤ 0.6366199 := by
    rw [div_le_iff₀ hpi]; have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have h4 : err1 (fun k : ℕ => 1 / ((k : ℝ) ^ 2 - 1 / 4)) ≤ 1.2311272e-3 := h.trans (by norm_num at h2 ⊢; linarith)
  calc _ ≤ 2 / π * 1.2311272e-3 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ 0.6366199 * 1.2311272e-3 := mul_le_mul_of_nonneg_right h3 (by norm_num)
    _ ≤ _ := by norm_num

end Hub

#print axioms Hub.numR0
#print axioms Hub.numRN
