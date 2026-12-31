/-
Weights.lean: finite algebra of Sections 6 and 7, first part: a ring configuration, eq:e,
the weights (eq:h), Lemma lem:weights, eq:Pdiff, Lemma lem:pairineq.
Points of the ring are X_i = σ_i² e_i with |e_i| = 1, so N(θ_i-θ_j) = |e_i - e_j|.
-/
import Inversion

open Finset
set_option linter.unusedVariables false

namespace Hub

lemma cc_pos : 0 < cc := div_pos (by norm_num) Real.pi_pos
lemma cc_gt : 1.2732 < cc := by
  unfold cc; rw [lt_div_iff₀ Real.pi_pos]; nlinarith [Real.pi_lt_d4]
lemma cc_lt : cc < 1.27325 := by
  unfold cc; rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d6]

/-- `d_k = (8/π)/(4k²-1)`, eq:N -/
noncomputable def dk (k : ℕ) : ℝ := 8 / Real.pi / (4 * (k : ℝ) ^ 2 - 1)
lemma dk_one : dk 1 = 2 / 3 * cc := by unfold dk cc; push_cast; ring
lemma d1_pos : 0 < dk 1 := by rw [dk_one]; linarith [cc_pos]
lemma d1_lt : dk 1 < 0.849 := by rw [dk_one]; linarith [cc_lt]

/-! ### Pairs: real-number lemmas -/

/-- `ψ(w) = w/√(w²+4N²)`; the paper's `φ(v)` is `ψ(2 h_* v)`. -/
noncomputable def psi (N w : ℝ) : ℝ := w / √(w ^ 2 + 4 * N ^ 2)

lemma psi_nonneg {N w : ℝ} (hw : 0 ≤ w) : 0 ≤ psi N w := div_nonneg hw (Real.sqrt_nonneg _)

lemma psi_le_one {N w : ℝ} (hw : 0 ≤ w) : psi N w ≤ 1 := by
  apply div_le_one_of_le₀ _ (Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg N])

lemma psi_mono {N a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : psi N a ≤ psi N b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simpa [psi] using psi_nonneg (N := N) (ha.trans hab)
  have hb : 0 < b := h.trans_le hab
  unfold psi
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg N)]

lemma psi_subadd {N a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : psi N (a + b) ≤ psi N a + psi N b := by
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x / √((x + y) ^ 2 + 4 * N ^ 2) ≤ psi N x := by
    intro x y hx hy
    rcases hx.eq_or_lt with h | h
    · rw [← h]; simp [psi]
    · exact div_le_div_of_nonneg_left hx (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hx hy, sq_nonneg y]))
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [add_comm b a] at h2
  calc psi N (a + b) = a / √((a + b) ^ 2 + 4 * N ^ 2) + b / √((a + b) ^ 2 + 4 * N ^ 2) := by
        unfold psi; rw [add_div]
    _ ≤ _ := add_le_add h1 h2

section pair
variable {s t N L us : ℝ}

lemma e_nonneg (hs : 0 < s) (ht : 0 < t) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (h : L ^ 2 = (s ^ 2 - t ^ 2) ^ 2 + (s * t * N) ^ 2) : 0 ≤ L - s * t * N := by
  have : s * t * N ≤ L := le_of_sq_le_sq (by nlinarith [sq_nonneg (s ^ 2 - t ^ 2)]) hL
  linarith

/-- eq:e, first bound: `e ≤ |D|`. -/
lemma e_le_D (hs : 0 < s) (ht : 0 < t) (hN : 0 ≤ N)
    (h : L ^ 2 = (s ^ 2 - t ^ 2) ^ 2 + (s * t * N) ^ 2) : L - s * t * N ≤ |s ^ 2 - t ^ 2| := by
  have h1 : 0 ≤ s * t * N := by positivity
  have : L ≤ |s ^ 2 - t ^ 2| + s * t * N := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (s ^ 2 - t ^ 2), mul_nonneg (abs_nonneg (s ^ 2 - t ^ 2)) h1]
  linarith

/-- eq:e, second bound: `e ≤ 2 z₀ Δ²/N`, written as `e N ≤ 2 z₀ Δ²`. -/
lemma e_mul_N (hN : 0 ≤ N) (hL : 0 ≤ L) (hus : 0 ≤ us) (hus1 : us < 1)
    (hs : |s - 1| ≤ us) (ht : |t - 1| ≤ us)
    (h : L ^ 2 = (s ^ 2 - t ^ 2) ^ 2 + (s * t * N) ^ 2) :
    (L - s * t * N) * N ≤ 2 * (1 + us ^ 2 / (1 - us) ^ 2) * (s - t) ^ 2 := by
  rw [abs_le] at hs ht
  have h1 : 0 < 1 - us := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have he := e_nonneg hs0 ht0 hN hL h
  have hst : (1 - us) ^ 2 ≤ s * t := by nlinarith
  have hd : (s - t) ^ 2 ≤ 4 * us ^ 2 := by nlinarith
  have hz : us ^ 2 ≤ us ^ 2 / (1 - us) ^ 2 * (s * t) := by
    calc us ^ 2 = us ^ 2 / (1 - us) ^ 2 * (1 - us) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hst (by positivity)
  set z := us ^ 2 / (1 - us) ^ 2
  have h2 : (s + t) ^ 2 ≤ 4 * (1 + z) * (s * t) := by nlinarith
  have hst0 : 0 < s * t := by positivity
  have h3 : (L - s * t * N) * (2 * (s * t * N)) ≤ (s - t) ^ 2 * (s + t) ^ 2 := by
    calc (L - s * t * N) * (2 * (s * t * N)) ≤ (L - s * t * N) * (L + s * t * N) :=
          mul_le_mul_of_nonneg_left (by linarith) he
      _ = _ := by linear_combination h
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (s - t))
  have h5 : (s * t) * ((L - s * t * N) * N) ≤ (s * t) * (2 * (1 + z) * (s - t) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h5 hst0

/-- Inside Lemma lem:weights: `e ≤ |D| φ(|Δ|)`. -/
lemma e_le_psi (hN : 0 ≤ N) (hL : 0 ≤ L) (hus1 : us < 1)
    (hs : |s - 1| ≤ us) (ht : |t - 1| ≤ us)
    (h : L ^ 2 = (s ^ 2 - t ^ 2) ^ 2 + (s * t * N) ^ 2) :
    L - s * t * N ≤ |s ^ 2 - t ^ 2| * psi N (2 * (1 / (1 - us)) * |s - t|) := by
  rw [abs_le] at hs ht
  have h1 : 0 < 1 - us := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have he := e_nonneg hs0 ht0 hN hL h
  have hst0 : 0 < s * t := by positivity
  by_cases hD : s ^ 2 - t ^ 2 = 0
  · have := e_le_D hs0 ht0 hN h
    rw [hD] at this ⊢; simpa using this
  have hD' : 0 < |s ^ 2 - t ^ 2| := abs_pos.2 hD
  set D := |s ^ 2 - t ^ 2| with hDdef
  have hD2 : D ^ 2 = (s ^ 2 - t ^ 2) ^ 2 := sq_abs _
  set v := D / (s * t) with hv
  have hv0 : 0 < v := by positivity
  have hvD : v * (s * t) = D := by rw [hv]; field_simp
  have hvw : v ≤ 2 * (1 / (1 - us)) * |s - t| := by
    have e1 : D = |s - t| * (s + t) := by
      rw [hDdef, show s ^ 2 - t ^ 2 = (s - t) * (s + t) by ring, abs_mul, abs_of_pos (a := s + t)
        (by linarith)]
    have e2 : v = (1 / s + 1 / t) * |s - t| := by rw [hv, e1]; field_simp; ring
    rw [e2]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have a1 : 1 / s ≤ 1 / (1 - us) := one_div_le_one_div_of_le h1 (by linarith)
    have a2 : 1 / t ≤ 1 / (1 - us) := one_div_le_one_div_of_le h1 (by linarith)
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (psi_mono hv0.le hvw) hD'.le)
  have hQ : 0 < √(v ^ 2 + 4 * N ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hQle : √(v ^ 2 + 4 * N ^ 2) * (s * t) ≤ L + s * t * N := by
    have h0 : 0 ≤ s * t * N := by positivity
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (v ^ 2 + 4 * N ^ 2) * (s * t) ^ 2 = D ^ 2 + 4 * (s * t * N) ^ 2 := by rw [← hvD]; ring
    rw [this, hD2]; nlinarith [mul_nonneg he h0]
  have h6 : (L - s * t * N) * √(v ^ 2 + 4 * N ^ 2) ≤ D * v := by
    have h7 := mul_le_mul_of_nonneg_left hQle he
    have h8 : (L - s * t * N) * (L + s * t * N) = D * v * (s * t) := by
      rw [mul_assoc D v, hvD, ← sq, hD2]; linear_combination h
    rw [h8] at h7
    exact le_of_mul_le_mul_right (by linarith) hst0
  unfold psi; rw [← mul_div_assoc, le_div_iff₀ hQ]; exact h6

end pair

/-- Lemma lem:pairineq.  `e` is any number with `0 ≤ e`, `e N ≤ 2 z₀ Δ²` (eq:e), and
`y = max(0, 2(1+ε)-κN)`.  Here `N > 0`; the case `N = 0` is `pairineq_zero`. -/
theorem pairineq {eps y e G N D z0 kap c d : ℝ} (hc : 0 < c) (hN : 0 < N) (hN2 : N ≤ 2)
    (hz0 : 0 ≤ z0) (he : 0 ≤ e) (hez : e * N ≤ 2 * z0 * D ^ 2)
    (hy : y = max 0 (2 * (1 + eps) - kap * N)) (hG : 0 ≤ G) (hd0 : 0 ≤ d) (hd : d ≤ 1)
    (hk : 0 ≤ kap) :
    (1 + eps - y) * e + y * e / (c * |D|) * √(G * (2 * N - d * N ^ 2))
      ≤ z0 * (kap * D ^ 2 + y * (2 - d * N) / c ^ 2 * G) := by
  have hy0 : 0 ≤ y := by rw [hy]; exact le_max_left _ _
  have hyk : 2 * (1 + eps) - y ≤ kap * N := by
    rw [hy]; linarith [le_max_right 0 (2 * (1 + eps) - kap * N)]
  have hdN : 0 ≤ 2 - d * N := by nlinarith
  have hbr : 0 ≤ kap * D ^ 2 + y * (2 - d * N) / c ^ 2 * G := by positivity
  by_cases hD : D = 0
  · have he0 : e = 0 := by
      rw [hD] at hez; nlinarith
    rw [he0]; simp only [mul_zero, zero_div, zero_mul, add_zero]
    exact mul_nonneg hz0 hbr
  have hDa : 0 < |D| := abs_pos.2 hD
  have hR2 : √(G * (2 * N - d * N ^ 2)) ^ 2 = G * (2 - d * N) * N := by
    rw [Real.sq_sqrt (by rw [show 2 * N - d * N ^ 2 = N * (2 - d * N) by ring]; positivity)]; ring
  set R := √(G * (2 * N - d * N ^ 2)) with hR
  set A := |D| with hA
  have hD2 : D ^ 2 = A ^ 2 := (sq_abs D).symm
  rw [hD2] at hez hbr ⊢
  set z := e * N / (2 * A ^ 2) with hz
  have hz1 : 0 ≤ z := by positivity
  have hz2 : z ≤ z0 := by rw [hz, div_le_iff₀ (by positivity)]; linarith
  have hee : e = 2 * z * A ^ 2 / N := by rw [hz]; field_simp; ring
  have amgm : 2 * A * (R / c) ≤ A ^ 2 + (R / c) ^ 2 := two_mul_le_add_sq _ _
  have h1 : (1 + eps - y) * e + y * e / (c * A) * R
      = z / N * (2 * (1 + eps - y) * A ^ 2 + y * (2 * A * (R / c))) := by
    rw [hee]; field_simp; ring
  have h2 : 2 * (1 + eps - y) * A ^ 2 + y * (2 * A * (R / c))
      ≤ N * (kap * A ^ 2 + y * (2 - d * N) / c ^ 2 * G) := by
    have h3 := mul_le_mul_of_nonneg_left amgm hy0
    have h4 := mul_le_mul_of_nonneg_right hyk (sq_nonneg A)
    have h5 : N * (kap * A ^ 2 + y * (2 - d * N) / c ^ 2 * G)
        = kap * N * A ^ 2 + y * (R / c) ^ 2 := by rw [div_pow, hR2]; field_simp; ring
    rw [h5]; nlinarith
  rw [h1]
  calc _ ≤ z / N * (N * (kap * A ^ 2 + y * (2 - d * N) / c ^ 2 * G)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = z * (kap * A ^ 2 + y * (2 - d * N) / c ^ 2 * G) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz2 hbr

/-- The case `N = 0` of Lemma lem:pairineq (without the assumption `Δ ≠ 0`, which is not needed). -/
theorem pairineq_zero {eps y e G D z0 kap c d : ℝ} (hz0 : 0 ≤ z0) (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hy : y = max 0 (2 * (1 + eps) - kap * 0)) (hG : 0 ≤ G) (hk : 0 ≤ kap) :
    (1 + eps - y) * e + y * e / (c * |D|) * √(G * (2 * 0 - d * 0 ^ 2))
      ≤ z0 * (kap * D ^ 2 + y * (2 - d * 0) / c ^ 2 * G) := by
  have hy' : y = 2 * (1 + eps) := by rw [hy, max_eq_right]; ring; linarith
  have h0 : 0 ≤ y := by rw [hy']; linarith
  have h1 : 0 ≤ z0 * (kap * D ^ 2 + y * (2 - d * 0) / c ^ 2 * G) := by
    rw [mul_zero, sub_zero]; positivity
  have h2 : (1 + eps - y) * e ≤ 0 := by rw [hy']; nlinarith
  simpa using h2.trans (by simpa using h1)

/-! ### Kernels -/

section kernel
variable {ι : Type} [Fintype ι]

def Qf (K : ι → ι → ℝ) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * w j * K i j

/-- positive semidefinite -/
def PSD (K : ι → ι → ℝ) : Prop := ∀ v, 0 ≤ Qf K v v

lemma Qf_symm {K : ι → ι → ℝ} (hK : ∀ i j, K i j = K j i) (v w : ι → ℝ) : Qf K v w = Qf K w v := by
  unfold Qf; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hK]; ring

/-- Cauchy–Schwarz for a positive semidefinite kernel -/
lemma PSD.cs {K : ι → ι → ℝ} (h : PSD K) (hK : ∀ i j, K i j = K j i) (v w : ι → ℝ) :
    Qf K v w ^ 2 ≤ Qf K v v * Qf K w w := by
  have key : ∀ t : ℝ, 0 ≤ Qf K w w * (t * t) + 2 * Qf K v w * t + Qf K v v := by
    intro t
    have h1 : Qf K (fun i => v i + t * w i) (fun i => v i + t * w i)
        = Qf K v v + t * Qf K v w + t * Qf K w v + t * t * Qf K w w := by
      unfold Qf; simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have h2 := h fun i => v i + t * w i
    rw [h1, Qf_symm hK w v] at h2; linarith
  have := discrim_le_zero key
  unfold discrim at this; nlinarith

/-- `|(v,K(δ_Y-δ_X))|² ≤ (v,Kv)(K_YY - 2K_YX + K_XX)` -/
lemma PSD.cs_diff {K : ι → ι → ℝ} (h : PSD K) (hK : ∀ i j, K i j = K j i) (v : ι → ℝ) (Y X : ι) :
    (∑ i, v i * (K i Y - K i X)) ^ 2 ≤ Qf K v v * (K Y Y - 2 * K Y X + K X X) := by
  classical
  set w : ι → ℝ := fun j => (if j = Y then 1 else 0) - (if j = X then 1 else 0) with hw
  have e1 : ∀ f : ι → ℝ, ∑ j, w j * f j = f Y - f X := fun f => by
    simp [hw, sub_mul, sum_sub_distrib]
  have e2 : Qf K v w = ∑ i, v i * (K i Y - K i X) := by
    unfold Qf; refine sum_congr rfl fun i _ => ?_
    rw [← e1 (fun j => K i j), mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e3 : Qf K w w = K Y Y - 2 * K Y X + K X X := by
    have : Qf K w w = ∑ i, w i * (K i Y - K i X) := by
      unfold Qf; refine sum_congr rfl fun i _ => ?_
      rw [← e1 (fun j => K i j), mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this, e1 (fun i => K i Y - K i X), hK X Y]; ring
  rw [← e2, ← e3]; exact h.cs hK v w

end kernel

end Hub

#print axioms Hub.e_mul_N
#print axioms Hub.e_le_psi
#print axioms Hub.psi_subadd
#print axioms Hub.pairineq
#print axioms Hub.pairineq_zero
#print axioms Hub.PSD.cs_diff
