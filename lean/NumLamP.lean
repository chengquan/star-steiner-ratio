/-
NumLamP.lean: proof of `NumLam` (Λ, Section 7.2) with an explicit vector `z_j = √d_{j+2} y_j`, `y_j` integers.
-/
import VTab
import Lambda

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-- `10^9` times an upper bound of `qb k`, `k ≤ 48` -/
def quL : List ℕ :=  [1000000000, 2382817, 2382817, 2543263, 2224049, 2484026, 2841109, 3203993, 3603747, 4031930, 4485494, 4962058, 5460915, 5980488, 6520340, 7079231, 7657169, 8252770, 8866447, 9496625, 10144045, 10807007, 11486484, 12180696, 12890880, 13615000, 14354566, 15107444, 15875312, 16655864, 17451061, 18258344, 19079944, 19913106, 20760334, 21618596, 22490664, 23373317, 24269590, 25175964, 26095790, 27025298, 27968089, 28920157, 29885395, 30859503, 31846662, 32842324, 33850951]
def yL : List ℕ :=  [1000000, 8651, 6974, 6886, 6625, 7173, 7901, 8685, 9546, 10467, 11442, 12464, 13532, 14641, 15792, 16980, 18207, 19468, 20765, 22095, 23459, 24853, 26280]
def LI : ℕ :=  267398218138

def quN (k : ℕ) : ℕ := quL.getD k 0
def yN (j : ℕ) : ℕ := yL.getD j 0
/-- `10^12 · 8/(4k²-1)`, `k = j+2`, rounded up -/
def dI (j : ℕ) : ℕ := 8 * 10 ^ 12 / (4 * (j + 2) ^ 2 - 1) + 1

lemma qu_chk : ∀ i : Fin 48, (vb (i.1 + 1) * 15 / 10 ^ 9 ≤ ((quN (i.1 + 1) : ℚ) / 10 ^ 9 * (1 - 149822 / 10 ^ 8) - 15 / 10 ^ 6 - 149822 / 10 ^ 8) ^ 2)
    ∧ (0 : ℚ) ≤ (quN (i.1 + 1) : ℚ) / 10 ^ 9 * (1 - 149822 / 10 ^ 8) - 15 / 10 ^ 6 - 149822 / 10 ^ 8 := by decide +kernel

lemma qb_le {k : ℕ} (hk : k ≤ 48) : qb k ≤ (quN k : ℝ) / 10 ^ 9 := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have : quN 0 = 10 ^ 9 := by decide +kernel
    rw [this]; unfold qb; norm_num
  · obtain ⟨h1, h2⟩ := qu_chk ⟨k - 1, by omega⟩
    simp only [Nat.sub_add_cancel h0] at h1 h2
    have r1 := (Rat.cast_le (K := ℝ)).2 h1
    have r2 := (Rat.cast_le (K := ℝ)).2 h2
    push_cast at r1 r2
    have ho := om_le; have ho0 := om_nonneg
    unfold qb; rw [if_neg (by omega)]
    refine (min_le_right _ _).trans ?_
    have hV := Vk_le_vb 0 h0 (by omega : k ≤ 60)
    have hs : √(Vk 0 k * eps0) ≤ (quN k : ℝ) / 10 ^ 9 * (1 - 149822 / 10 ^ 8) - 15 / 10 ^ 6 - 149822 / 10 ^ 8 := by
      refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_le_iff.2 ⟨r2, r1⟩)
      unfold eps0
      have := mul_le_mul_of_nonneg_right hV (by norm_num : (0 : ℝ) ≤ 1.5e-8)
      norm_num at this ⊢; linarith
    have hl : lk 0 k = 15 / 10 ^ 6 := by unfold lk Asp; rw [if_pos (by omega)]; norm_num
    rw [div_le_iff₀ (by linarith [om_lt]), hl]
    have hq : (0 : ℝ) ≤ (quN k : ℝ) / 10 ^ 9 := by positivity
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left ho 1) hq
    norm_num at this ho hs ⊢; linarith

/-- the Schur inequality in integers -/
def rowN (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rowN j n + dI n * (quN ((j - n) + (n - j)) + quN (j + n + 4)) * yN n
lemma row_cast (j : ℕ) : ∀ n, ((rowN j n : ℕ) : ℝ) = ∑ k ∈ range n, (dI k : ℝ) * ((quN ((j - k) + (k - j)) : ℝ) + quN (j + k + 4)) * yN k
  | 0 => by simp [rowN]
  | n + 1 => by rw [rowN, sum_range_succ, ← row_cast j n]; push_cast; ring
lemma row_chk : ∀ j : Fin 23, 0 < yN j.1 ∧ rowN j.1 23 ≤ 2 * 10 ^ 9 * LI * yN j.1 := by decide +kernel

lemma dI_ge (j : ℕ) : π * dk (j + 2) ≤ (dI j : ℝ) / 10 ^ 12 := by
  have h1 : 1 ≤ (j + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 4 * (j + 2) ^ 2 := by omega
  have hd : 0 < 4 * (j + 2) ^ 2 - 1 := by omega
  have h : ((8 * 10 ^ 12 : ℕ) : ℝ) / ((4 * (j + 2) ^ 2 - 1 : ℕ) : ℝ) ≤ (dI j : ℝ) := by
    unfold dI; rw [div_le_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast (Nat.lt_div_mul_add (a := 8 * 10 ^ 12) hd).le.trans (le_of_eq (by ring))
  rw [Nat.cast_sub h2] at h
  push_cast at h
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  have hx : (4 * ((j : ℝ) + 2) ^ 2 - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (4 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
    intro h0; linarith
  unfold dk; have := Real.pi_ne_zero; push_cast
  generalize 4 * ((j : ℝ) + 2) ^ 2 - 1 = x at hx
  field_simp; ring

lemma lam_al1 (s d a b y p : ℝ) (hp : p ≠ 0) :
    s / 2 * (d / 10 ^ 12 / p * (a / 10 ^ 9 + b / 10 ^ 9) * y) = s / (2 * p * 10 ^ 21) * (d * (a + b) * y) := by
  simp only [div_eq_mul_inv, mul_inv]; ring

theorem numLam : NumLam := by
  refine ⟨fun j => √(dk (j + 2)) * yN j, fun j hj => ?_, fun j hj => ?_⟩
  · have := (row_chk ⟨j, mem_range.1 hj⟩).1
    exact mul_pos (Real.sqrt_pos.2 (dk_pos (by omega))) (by exact_mod_cast this)
  · have hj' := mem_range.1 hj
    have hrow := (row_chk ⟨j, hj'⟩).2
    have hrow' : (rowN j 23 : ℝ) ≤ 2 * 10 ^ 9 * LI * yN j := by exact_mod_cast hrow
    rw [row_cast] at hrow'
    set s := √(dk (j + 2)) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hpi := Real.pi_pos
    have h1 : ∀ k ∈ range 23, Qb j k * (√(dk (k + 2)) * yN k)
        ≤ s / (2 * π * 10 ^ 21) * ((dI k : ℝ) * ((quN ((j - k) + (k - j)) : ℝ) + quN (j + k + 4)) * yN k) := by
      intro k hk
      have hk' := mem_range.1 hk
      have e : Qb j k * (√(dk (k + 2)) * yN k)
          = s / 2 * (dk (k + 2) * (qb ((j - k) + (k - j)) + qb (j + k + 4)) * yN k) := by
        have := Real.mul_self_sqrt (dk_pos (show 1 ≤ k + 2 by omega)).le
        unfold Qb; linear_combination (s / 2 * (qb ((j - k) + (k - j)) + qb (j + k + 4)) * yN k) * this
      have q1 := qb_le (show (j - k) + (k - j) ≤ 48 by omega)
      have q2 := qb_le (show j + k + 4 ≤ 48 by omega)
      have d1 : dk (k + 2) ≤ (dI k : ℝ) / 10 ^ 12 / π := by rw [le_div_iff₀ hpi, mul_comm]; exact dI_ge k
      have h2 : dk (k + 2) * (qb ((j - k) + (k - j)) + qb (j + k + 4)) * yN k
          ≤ (dI k : ℝ) / 10 ^ 12 / π * ((quN ((j - k) + (k - j)) : ℝ) / 10 ^ 9 + (quN (j + k + 4) : ℝ) / 10 ^ 9) * yN k := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul d1 (add_le_add q1 q2) (add_nonneg (qb_nonneg _) (qb_nonneg _)) (by positivity)
      rw [e]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s / 2)).trans (le_of_eq (lam_al1 _ _ _ _ _ _ hpi.ne'))
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hrow' (by positivity)).trans ?_
    have hL : (LI : ℝ) / 10 ^ 12 ≤ (0.1111 - 4 / (49 * π)) * π := by
      have e : (0.1111 - 4 / (49 * π)) * π = 0.1111 * π - 4 / 49 := by
        rw [sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hpi.ne']
      rw [e]; have := Real.pi_gt_d6; unfold LI; norm_num at this ⊢; linarith
    have hL2 : (LI : ℝ) / 10 ^ 12 / π ≤ 0.1111 - 4 / (49 * π) := by rwa [div_le_iff₀ hpi]
    have := mul_le_mul_of_nonneg_right hL2 (by positivity : 0 ≤ s * (yN j : ℝ))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring

end Hub

#print axioms Hub.numLam
