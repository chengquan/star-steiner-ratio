/-
SumD.lean: from the invariant to bounds for err₁ and err₂
-/
import SumC

open Finset Real
set_option linter.unusedVariables false

namespace Hub

/-! ### conclusion -/
lemma l_one (W : Fin 4) (k : ℕ) : lk W k ≤ 1 := by
  unfold lk; split_ifs
  · unfold Asp; norm_num
  · exact min_le_left _ _

section
variable {L : List (ℕ × ℕ)} {W : Fin 4} {e K : ℕ} {s : SS5}

lemma rest_le (h : Inv L W s) (hk : s.k = K + 1) (hKn : 60 ≤ K) (hK : K ≤ 200000) (hW : WinE W e) :
    nz = K + (200000 - K) ∧ (∀ i, 0 ≤ FF L (K + i + 1)) ∧ tailS (FF L) ≤ (tI L s.ps : ℝ) / 10 ^ 15 ∧
    ∑ i ∈ range (200000 - K), FF L (K + i + 1) ≤ (tI L s.ps : ℝ) / 10 ^ 15 ∧
    ∀ i < 200000 - K, FF L (K + i + 1) * Vk W (K + i + 1) ≤ (fI L s.ps : ℝ) / 10 ^ 12 := by
  have hp := h.ps; rw [hk] at hp
  have hnz : nz = K + (200000 - K) := by unfold nz; omega
  have hn : ∀ i, 0 ≤ FF L (K + i + 1) := fun i => (FF_anti (show K + 1 ≤ K + i + 1 by omega) hp).1
  have ht := tail_le hp
  have e1 : ∀ i, K + 1 + i = K + i + 1 := fun i => by ring
  simp only [e1] at ht
  refine ⟨hnz, hn, ?_, ht _, fun i hi => ?_⟩
  · unfold tailS
    refine tsum_le_of_sum_range_le (fun _ => abs_nonneg _) fun m => ?_
    refine le_trans ?_ (ht (200000 - K + m))
    rw [sum_range_add _ (200000 - K) m]
    have : ∑ i ∈ range m, |FF L (i + nz + 1)| = ∑ i ∈ range m, FF L (K + (200000 - K + i) + 1) :=
      sum_congr rfl fun i _ => by
        rw [hnz, show i + (K + (200000 - K)) + 1 = K + (200000 - K + i) + 1 by ring]; exact abs_of_nonneg (hn _)
    rw [this]; linarith [sum_nonneg fun i (_ : i ∈ range (200000 - K)) => hn i]
  · have a := (FF_anti (show K + 1 ≤ K + i + 1 by omega) hp).2.trans (FF_le hp).2
    have b := V_huge hW (show 61 ≤ K + i + 1 by omega) (by omega)
    refine (mul_le_mul a b (Vk_nonneg tkPos _ _) (by positivity)).trans (le_of_eq ?_); ring

lemma e1_of (h : Inv L W s) (hk : s.k = K + 1) (hKn : 60 ≤ K) (hK : K ≤ 200000) (hW : WinE W e) {R T : ℝ} (hR : 0 ≤ R)
    (h1 : 1.5e-8 * ((s.a1 : ℝ) / 10 ^ 12 + (fI L s.ps : ℝ) / 10 ^ 12 * ((tI L s.ps : ℝ) / 10 ^ 15)) ≤ R ^ 2)
    (h2 : R + (s.a2 : ℝ) / 10 ^ 18 + 2 * ((tI L s.ps : ℝ) / 10 ^ 15) ≤ T) : err1 (FF L) ≤ T := by
  obtain ⟨hnz, hn, r1, r2, r3⟩ := rest_le h hk hKn hK hW
  have a1 := h.a1; have a2 := h.a2
  rw [hk, Nat.add_sub_cancel] at a1 a2
  have hn' : ∀ i, 0 ≤ FF L (i + 1) := fun i => by
    have := h.ps
    unfold FF; clear * - this
    have key : ∀ (L : List (ℕ × ℕ)) (ps : List ℕ) (k : ℕ), PsOk k L ps → 0 ≤ lsum (L.map conv) fun z => 2 * (1 - z) ^ (i + 1) := by
      intro L; induction L with
      | nil => intro ps k _; simp [lsum]
      | cons q L ih =>
        intro ps k hp
        cases ps with
        | nil => exact hp.elim
        | cons p ps =>
          obtain ⟨⟨h0, h1, _⟩, h3⟩ := hp
          have := ih ps k h3
          have r := (r_bds h0 h1).1
          rw [List.map_cons, lsum_cons]
          have : 0 ≤ (conv q).2 * (2 * (1 - (conv q).1) ^ (i + 1)) := by
            show 0 ≤ (q.2 : ℝ) / PM * (2 * (1 - (q.1 : ℝ) / PM) ^ (i + 1)); positivity
          linarith
    exact key L s.ps s.k this
  have hw : err1 (FF L) ≤ errW W (FF L) + tailS (FF L) := add_le_add_right (Finset.inf'_le _ (mem_univ W)) _
  have b1 : ∑ k ∈ range nz, FF L (k + 1) ^ 2 * Vk W (k + 1)
      ≤ (s.a1 : ℝ) / 10 ^ 12 + (fI L s.ps : ℝ) / 10 ^ 12 * ((tI L s.ps : ℝ) / 10 ^ 15) := by
    rw [hnz, sum_range_add]
    refine add_le_add a1 (le_trans (sum_le_sum (g := fun i => (fI L s.ps : ℝ) / 10 ^ 12 * FF L (K + i + 1)) fun i hi => ?_) ?_)
    · have := mul_le_mul_of_nonneg_left (r3 i (mem_range.1 hi)) (hn i)
      linarith
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left r2 (by positivity)
  have b2 : ∑ k ∈ range nz, |FF L (k + 1)| * lk W (k + 1) ≤ (s.a2 : ℝ) / 10 ^ 18 + (tI L s.ps : ℝ) / 10 ^ 15 := by
    simp only [abs_of_nonneg (hn' _)]
    rw [hnz, sum_range_add]
    exact add_le_add a2 ((sum_le_sum fun i _ => mul_le_of_le_one_right (hn i) (l_one W _)).trans r2)
  have b3 : √(eps0 * ∑ k ∈ range nz, FF L (k + 1) ^ 2 * Vk W (k + 1)) ≤ R := by
    apply Real.sqrt_le_iff.2; refine ⟨hR, le_trans ?_ h1⟩
    unfold eps0; exact mul_le_mul_of_nonneg_left b1 (by norm_num)
  unfold errW at hw; linarith

lemma e2_of (h : Inv L W s) (hk : s.k = K + 1) (hKn : 60 ≤ K) (hK : K ≤ 200000) (hW : WinE W e) {M T : ℝ}
    (h0 : (s.a3 : ℝ) / 10 ^ 21 ≤ M) (h1 : (fI L s.ps : ℝ) / 10 ^ 12 ≤ M)
    (h2 : 2 * 1.5e-8 * M + 2 * ((s.a4 : ℝ) / 10 ^ 18) + 3 * ((tI L s.ps : ℝ) / 10 ^ 15) ≤ T) : err2 (FF L) ≤ T := by
  obtain ⟨hnz, hn, r1, r2, r3⟩ := rest_le h hk hKn hK hW
  have a3 := h.a3; have a4 := h.a4
  rw [hk, Nat.add_sub_cancel] at a3 a4
  have hw : err2 (FF L) ≤ errV W (FF L) + tailS (FF L) := add_le_add_right (Finset.inf'_le _ (mem_univ W)) _
  have b1 : (range nz).sup' ⟨0, mem_range.2 nz_pos⟩ (fun k => FF L (k + 1) * Vk W (k + 1)) ≤ M := by
    refine Finset.sup'_le _ _ fun k hk' => ?_
    rcases Nat.lt_or_ge k K with h4 | h4
    · exact (a3 k (mem_range.2 h4)).trans h0
    · have hk2 := mem_range.1 hk'; rw [hnz] at hk2
      have := r3 (k - K) (by omega)
      rw [show K + (k - K) + 1 = k + 1 by omega] at this
      exact this.trans h1
  have b2 : ∑ k ∈ range nz, FF L (k + 1) * lk W (k + 1) ^ 2 ≤ (s.a4 : ℝ) / 10 ^ 18 + (tI L s.ps : ℝ) / 10 ^ 15 := by
    rw [hnz, sum_range_add]
    refine add_le_add a4 ((sum_le_sum fun i _ => ?_).trans r2)
    exact mul_le_of_le_one_right (hn i) (pow_le_one₀ (lk_nonneg W _) (l_one W _))
  have b3 : 2 * eps0 * (range nz).sup' ⟨0, mem_range.2 nz_pos⟩ (fun k => FF L (k + 1) * Vk W (k + 1)) ≤ 2 * 1.5e-8 * M := by
    unfold eps0; exact mul_le_mul_of_nonneg_left b1 (by norm_num)
  unfold errV at hw; linarith
end

lemma win0 : WinE 0 2 := by unfold WinE winr wins; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
lemma win3 : WinE 3 3 := by unfold WinE winr wins; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- start of the loop: `p_j ≥ 10^15 r_j` -/
def st1 : List (ℕ × ℕ) → List ℕ → Bool
  | q :: L, p :: ps => (Nat.ble 1 q.1 && Nat.blt q.1 PM && Nat.beq p (1000 * (PM - q.1))) && st1 L ps
  | [], [] => true
  | _, _ => false
lemma st1_ok : ∀ {L : List (ℕ × ℕ)} {ps : List ℕ}, st1 L ps = true → PsOk 1 L ps
  | [], _, _ => trivial
  | q :: L, [], h => by simp [st1] at h
  | q :: L, p :: ps, h => by
    simp only [st1, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    refine ⟨⟨h0, h1, ?_⟩, st1_ok h3⟩
    have hP : (PM : ℝ) = 10 ^ 12 := by unfold PM; norm_num
    rw [h2]; push_cast [Nat.cast_sub h1.le]; rw [hP]; apply le_of_eq; ring
lemma inv_start {L : List (ℕ × ℕ)} {W : Fin 4} {a : ℕ} {ps : List ℕ} (h : st1 L ps = true) : Inv L W ⟨1, a, ps, 0, 0, 0, 0⟩ :=
  ⟨le_rfl, st1_ok h, by simp, by simp, by simp, by simp⟩

lemma mc_FF (m : Fin 4) : mc m = FF (cI4 m).2.2.2 := by funext k; unfold mc FF; rw [(cI4_cert m).1]

end Hub

#print axioms Hub.e1_of
#print axioms Hub.e2_of
#print axioms Hub.mc_FF
