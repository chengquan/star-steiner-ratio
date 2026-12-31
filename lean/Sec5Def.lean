/-
Sec5Def.lean: Section 5.1 of the paper.  The certificate (Table tab:cert, exact decimals), the functions F_k, Z_k, S, P_k,
the two numerical inequalities eq:C3 and eq:C5 as named hypotheses, and the transform of P_k.
-/
import GamMoments

open Finset MeasureTheory Filter
open scoped Real

namespace Hub

/-- Table tab:cert: `(1000 γ_j, 10⁷ λ_j', 10⁷ λ_j'')` -/
def certL : List (ℕ × ℤ × ℤ) :=
  [(100, 10779561, 9944581), (165, -24426174, -24014240), (272, 30521421, 33430465),
   (450, -27170668, -32950552), (742, 21071240, 26866889), (1224, -11855901, -17529269),
   (2021, 5015066, 10566718), (3335, -232290, -5559881), (5504, -1186348, 2853276),
   (9084, 621585, -1666682), (14992, -19753, 1058455), (24743, -165516, -640851),
   (40835, 136183, 91512), (67394, -142842, 278678), (111227, 98281, -468519),
   (183568, -77903, 419361), (302959, 39806, -245658), (500000, -16705, 65717)]

/-- `λ_j'' ` add up to 1/4 -/
lemma cert_quarter : (certL.map fun c => c.2.2).sum = 2500000 := by decide
/-- `10⁷ λ`, `λ = ∑ λ_j'` -/
lemma cert_lam : (certL.map fun c => c.2.1).sum = 2989043 := by decide
lemma cert_pos : ∀ c ∈ certL, 0 < c.1 := by decide

noncomputable def gmj (c : ℕ × ℤ × ℤ) : ℝ := (c.1 : ℝ) / 1000
noncomputable def la1 (c : ℕ × ℤ × ℤ) : ℝ := (c.2.1 : ℝ) / 10 ^ 7
noncomputable def la2 (c : ℕ × ℤ × ℤ) : ℝ := (c.2.2 : ℝ) / 10 ^ 7

/-- `∑_j λ_j e^{-γ_j t²}` -/
noncomputable def Fg (a : ℕ × ℤ × ℤ → ℝ) (l : List (ℕ × ℤ × ℤ)) (t : ℝ) : ℝ :=
  (l.map fun c => a c * Real.exp (-(gmj c * t ^ 2))).sum
/-- its transform -/
noncomputable def Fh (a : ℕ × ℤ × ℤ → ℝ) (l : List (ℕ × ℤ × ℤ)) (w : ℝ) : ℝ :=
  (l.map fun c => a c * (√(π / gmj c) * Real.exp (-(1 / (4 * gmj c)) * w ^ 2))).sum

noncomputable def F1 (t : ℝ) : ℝ := Fg la1 certL t
noncomputable def F2 (t : ℝ) : ℝ := Fg la2 certL t
/-- `λ = ∑ λ_j'` -/
noncomputable def lam : ℝ := 0.2989043
noncomputable def Z1 (t : ℝ) : ℝ := lam * Real.cosh (1.9 * t) - F1 t
noncomputable def Z2 (t : ℝ) : ℝ := 1 / 4 * Real.cosh (0.9 * t) - F2 t
/-- `E(e^{-|t|}) e^{|t|/2}` -/
noncomputable def EE (t : ℝ) : ℝ := Es (Real.exp (-|t|)) * Real.exp (|t| / 2)
/-- `S` of eq:mean for `g = 3.8`, `c' = c` -/
noncomputable def SS (t : ℝ) : ℝ := cc * Real.cosh (2.9 * t) - EE t * Real.cosh (2.4 * t)

/-- **eq:C3** (paper: by computer for `w ≤ 200`) -/
def NumC3 : Prop := ∀ w : ℝ, 0 < w →
  0.02 * √π * Real.exp (-w ^ 2 / 4) < Tk 1 w + Fh la1 certL w ∧
  0.02 * √π * Real.exp (-w ^ 2 / 4) < Tk 2 w + Fh la2 certL w
/-- **eq:C5** (paper: by computer for `t ≤ 6`) -/
def NumC5 : Prop := ∀ t : ℝ, 0 ≤ t → 0.1 * min (t ^ 2) 0.01 - eps0 ≤ SS t - |Z1 t| - |Z2 t|

/-- the kernels `K_k`, `P_k` -/
noncomputable def Kk (k : ℕ) (t : ℝ) : ℝ := Bk k t * Real.cosh (px * t)
noncomputable def Pk (k : ℕ) : ℝ → ℝ :=
  if k = 1 then fun t => Kk 1 t - Real.cosh (1.9 * t) + F1 t
  else if k = 2 then fun t => Kk 2 t - 1 / 4 * Real.cosh (0.9 * t) + F2 t
  else Kk k

lemma Pk_one : Pk 1 = fun t => Kk 1 t - Real.cosh (1.9 * t) + F1 t := if_pos rfl
lemma Pk_two : Pk 2 = fun t => Kk 2 t - 1 / 4 * Real.cosh (0.9 * t) + F2 t :=
  (if_neg (by norm_num)).trans (if_pos rfl)
lemma Pk_high {k : ℕ} (hk : 3 ≤ k) : Pk k = Kk k := by
  unfold Pk; rw [if_neg (by omega), if_neg (by omega)]

lemma Fg_tr (a : ℕ × ℤ × ℤ → ℝ) (l : List (ℕ × ℤ × ℤ)) (hl : ∀ c ∈ l, 0 < c.1) : HasTr (Fg a l) (Fh a l) := by
  induction l with
  | nil =>
    refine ⟨?_, fun t => ?_⟩
    · show Integrable fun w => Fh a [] w
      simp [Fh]
    · simp [Fg, Fh]
  | cons c l ih =>
    have hc : 0 < gmj c := by
      have : (0 : ℝ) < c.1 := by exact_mod_cast hl c (List.mem_cons_self _ _)
      unfold gmj; positivity
    refine (((gauss_tr hc).smul (a c)).add (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))).congr
      (fun t => ?_) (fun w => ?_)
    · simp [Fg]
    · simp [Fh]

lemma ck_one : ck 1 0 = 1 := by unfold ck; rw [an_zero, zero_add, an_succ, an_zero]; norm_num
lemma ck_two : ck 2 0 = 1 / 4 := by unfold ck; rw [an_zero, zero_add, an_succ, an_succ, an_zero]; norm_num

lemma P1_tr : HasTr (Pk 1) (fun w => Tk 1 w + Fh la1 certL w) := by
  have h := (gamma_gt 1 le_rfl (p := 2.4) (by norm_num) (by norm_num)).add (Fg_tr la1 certL cert_pos)
  refine h.congr (fun t => ?_) (fun w => by rw [Tk_eq_TT])
  simp only [Pk, if_pos, Kk, px, F1]
  rw [ck_one, one_mul]; congr 4; norm_num

lemma P2_tr : HasTr (Pk 2) (fun w => Tk 2 w + Fh la2 certL w) := by
  have h := (gamma_gt 2 (by norm_num) (p := 2.4) (by norm_num) (by norm_num)).add (Fg_tr la2 certL cert_pos)
  refine h.congr (fun t => ?_) (fun w => by rw [Tk_eq_TT])
  simp only [Pk, if_pos, Kk, px, F2]
  rw [ck_two, if_neg (by norm_num)]; congr 4; norm_num

lemma Fh_even (a : ℕ × ℤ × ℤ → ℝ) (l : List (ℕ × ℤ × ℤ)) (w : ℝ) : Fh a l (-w) = Fh a l w := by
  unfold Fh; simp only [neg_sq]

/-- all `P_k` have a positive transform -/
theorem Pk_tr (h3 : NumC3) {k : ℕ} (hk : 1 ≤ k) : ∃ T, HasTr (Pk k) T ∧ (∀ᵐ w, 0 < T w) ∧
    (k ≤ 2 → ∀ᵐ w, 0.02 * √π * Real.exp (-w ^ 2 / 4) < T w) := by
  have hpos : ∀ w : ℝ, 0 < 0.02 * √π * Real.exp (-w ^ 2 / 4) := fun w => by
    have := Real.sqrt_pos.2 Real.pi_pos; positivity
  have ev : ∀ (j : ℕ) (a : ℕ × ℤ × ℤ → ℝ),
      (∀ w, 0 < w → 0.02 * √π * Real.exp (-w ^ 2 / 4) < Tk j w + Fh a certL w) →
      ∀ᵐ w, 0.02 * √π * Real.exp (-w ^ 2 / 4) < Tk j w + Fh a certL w := fun j a h =>
    ae_even h fun w hw => by simpa only [neg_sq, Fh_even, Tk_eq_TT, TT_even] using hw
  rcases Nat.lt_or_ge k 3 with h | h
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · have := ev 1 la1 fun w hw => (h3 w hw).1
      exact ⟨_, P1_tr, this.mono fun w hw => (hpos w).trans hw, fun _ => this⟩
    · have := ev 2 la2 fun w hw => (h3 w hw).2
      exact ⟨_, P2_tr, this.mono fun w hw => (hpos w).trans hw, fun _ => this⟩
  · refine ⟨_, ?_, TT_pos' h, fun h2 => by omega⟩
    have := K_tr h
    refine this.congr (fun t => ?_) (fun _ => rfl)
    unfold Pk; rw [if_neg (by omega), if_neg (by omega)]; rfl

end Hub

#print axioms Hub.Pk_tr
