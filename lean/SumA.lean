/-
SumA.lean: loop over `k` in integers for the errors of the majorants; meaning of the lists
-/
import VTab
import Maj

open Finset Real
set_option linter.unusedVariables false

namespace Hub

def BB : ℕ := 10 ^ 7
structure SS5 where
  k : ℕ
  au : ℕ
  ps : List ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
deriving DecidableEq

def fI : List (ℕ × ℕ) → List ℕ → ℕ
  | q :: L, p :: ps => 2 * q.2 * p + fI L ps
  | _, _ => 0
def tI : List (ℕ × ℕ) → List ℕ → ℕ
  | q :: L, p :: ps => (2 * q.2 * p / q.1 + 1) + tI L ps
  | _, _ => 0
def pU : List (ℕ × ℕ) → List ℕ → List ℕ
  | q :: L, p :: ps => (p * (PM - q.1) / PM + 1) :: pU L ps
  | _, _ => []
def rt (k a : ℕ) : ℕ :=
  let y := (4 * a + k * BB ^ 5 / (61 * a ^ 4)) / 5 + 1
  (4 * y + k * BB ^ 5 / (61 * y ^ 4)) / 5 + 1
def V3 (e k x al : ℕ) : ℕ :=
  (266814 * BB ^ e * (10 * k + 39) ^ 3 / (10 ^ 7 * al ^ e) + 1) + (222345 * (10 * k + 39) * x ^ e / (100 * BB ^ e) + 1)
    + (185287500 * x ^ (3 * e) / ((10 * k + 39) * BB ^ (3 * e)) + 1)
def adv (L : List (ℕ × ℕ)) (s : SS5) (x V l : ℕ) : SS5 :=
  let f := fI L s.ps / 10 ^ 9 + 1
  ⟨s.k + 1, x, pU L s.ps, s.a1 + f * f * V / 10 ^ 27 + 1, s.a2 + f * l / 10 ^ 15 + 1, max s.a3 (f * V),
    s.a4 + f * l * l / 10 ^ 30 + 1⟩
def stepS (L : List (ℕ × ℕ)) (e : ℕ) (s : SS5) : SS5 :=
  if Nat.ble s.k 60 = true then adv L s s.au (10 * vbL.getD (s.k - 1) 0) (15 * 10 ^ 9)
  else
    let x := rt s.k s.au
    if (Nat.ble 4 x && Nat.ble (s.k * BB ^ 5) (61 * x ^ 5) && Nat.ble (61 * (x - 3) ^ 5) (s.k * BB ^ 5)) = true then
      adv L s x (V3 e s.k x (x - 3)) (250000000000 * x ^ (2 * e) / (3 * BB ^ (2 * e)) + 1)
    else ⟨0, 0, [], 0, 0, 0, 0⟩
def runS (L : List (ℕ × ℕ)) (e : ℕ) : ℕ → SS5 → SS5
  | 0, s => s
  | f + 1, s => runS L e f (stepS L e s)

/-! ### meaning -/
noncomputable def FF (L : List (ℕ × ℕ)) (k : ℕ) : ℝ := lsum (L.map conv) fun z => 2 * (1 - z) ^ k
def PsOk (k : ℕ) : List (ℕ × ℕ) → List ℕ → Prop
  | q :: L, p :: ps => (0 < q.1 ∧ q.1 < PM ∧ 10 ^ 15 * (1 - (q.1 : ℝ) / PM) ^ k ≤ p) ∧ PsOk k L ps
  | [], _ => True
  | _ :: _, [] => False

lemma FF_nil (k : ℕ) : FF [] k = 0 := by simp [FF, lsum]
lemma FF_cons (q : ℕ × ℕ) (L : List (ℕ × ℕ)) (k : ℕ) :
    FF (q :: L) k = (q.2 : ℝ) / PM * (2 * (1 - (q.1 : ℝ) / PM) ^ k) + FF L k := by
  unfold FF; rw [List.map_cons, lsum_cons]; rfl

lemma nat_div_up (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le.trans (le_of_eq (by ring))

lemma r_bds {q : ℕ × ℕ} (h0 : 0 < q.1) (h1 : q.1 < PM) : 0 < 1 - (q.1 : ℝ) / PM ∧ 1 - (q.1 : ℝ) / PM < 1 := by
  have hP := PM_pos
  have a : (q.1 : ℝ) / PM < 1 := by rw [div_lt_one hP]; exact_mod_cast h1
  have b : 0 < (q.1 : ℝ) / PM := div_pos (by exact_mod_cast h0) hP
  constructor <;> linarith

lemma FF_le {k : ℕ} : ∀ {L : List (ℕ × ℕ)} {ps : List ℕ}, PsOk k L ps → 0 ≤ FF L k ∧ FF L k ≤ (fI L ps : ℝ) / 10 ^ 27
  | [], ps, _ => by rw [FF_nil]; exact ⟨le_rfl, by positivity⟩
  | q :: L, [], h => h.elim
  | q :: L, p :: ps, h => by
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := FF_le h3
    obtain ⟨r0, r1⟩ := r_bds h0 h1
    rw [FF_cons, fI]
    have hP : (PM : ℝ) = 10 ^ 12 := by unfold PM; norm_num
    refine ⟨by positivity, ?_⟩
    push_cast
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q.2)
    have e : (q.2 : ℝ) / PM * (2 * (1 - (q.1 : ℝ) / PM) ^ k) = 2 * (q.2 * (10 ^ 15 * (1 - (q.1 : ℝ) / PM) ^ k)) / 10 ^ 27 := by
      rw [hP]; ring
    rw [e, add_div]
    refine add_le_add ?_ i2
    gcongr ?_ / _; linarith

lemma pU_ok {k : ℕ} : ∀ {L : List (ℕ × ℕ)} {ps : List ℕ}, PsOk k L ps → PsOk (k + 1) L (pU L ps)
  | [], ps, _ => trivial
  | q :: L, [], h => h.elim
  | q :: L, p :: ps, h => by
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
    refine ⟨⟨h0, h1, ?_⟩, pU_ok h3⟩
    obtain ⟨r0, r1⟩ := r_bds h0 h1
    have hP := PM_pos
    refine le_trans ?_ (nat_div_up _ _ (by unfold PM; norm_num))
    push_cast [Nat.cast_sub h1.le]
    have := mul_le_mul_of_nonneg_right h2 r0.le
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
    field_simp

/-- geometric tail -/
lemma tail_le {k : ℕ} : ∀ {L : List (ℕ × ℕ)} {ps : List ℕ}, PsOk k L ps → ∀ n, ∑ i ∈ range n, FF L (k + i) ≤ (tI L ps : ℝ) / 10 ^ 15
  | [], ps, _, n => by simp only [FF_nil, sum_const_zero]; positivity
  | q :: L, [], h, n => h.elim
  | q :: L, p :: ps, h, n => by
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
    have ih := tail_le h3 n
    obtain ⟨r0, r1⟩ := r_bds h0 h1
    have hP := PM_pos
    simp only [FF_cons]
    rw [sum_add_distrib, tI]; push_cast; rw [add_div]
    refine add_le_add ?_ ih
    set r := 1 - (q.1 : ℝ) / PM with hr
    have g : ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
      rw [geom_sum_eq r1.ne, ← neg_div_neg_eq]
      have : 0 < 1 - r := by linarith
      rw [neg_sub, neg_sub]
      have := pow_pos r0 n
      gcongr; linarith
    have e : ∑ i ∈ range n, (q.2 : ℝ) / PM * (2 * r ^ (k + i)) = (q.2 : ℝ) / PM * 2 * r ^ k * ∑ i ∈ range n, r ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [pow_add]; ring
    have hq : (0 : ℝ) < q.1 := by exact_mod_cast h0
    have h5 := nat_div_up (2 * q.2 * p) q.1 h0
    rw [e]
    calc _ ≤ (q.2 : ℝ) / PM * 2 * r ^ k * (1 / (1 - r)) := by gcongr
      _ = 2 * q.2 * (10 ^ 15 * r ^ k) / q.1 / 10 ^ 15 := by rw [hr]; field_simp; ring
      _ ≤ 2 * q.2 * p / q.1 / 10 ^ 15 := by gcongr
      _ ≤ _ := by push_cast at h5; gcongr

lemma FF_anti {k j : ℕ} (hkj : k ≤ j) : ∀ {L : List (ℕ × ℕ)} {ps : List ℕ}, PsOk k L ps → 0 ≤ FF L j ∧ FF L j ≤ FF L k
  | [], ps, _ => by simp [FF_nil]
  | q :: L, [], h => h.elim
  | q :: L, p :: ps, h => by
    obtain ⟨⟨h0, h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := FF_anti hkj h3
    obtain ⟨r0, r1⟩ := r_bds h0 h1
    rw [FF_cons, FF_cons]
    refine ⟨by positivity, ?_⟩
    have := pow_le_pow_of_le_one r0.le r1.le hkj
    gcongr

end Hub

#print axioms Hub.tail_le
#print axioms Hub.pU_ok
