/-
NumC5.lean: eq:C5 on 0 ≤ t ≤ 2 by 52 cells for each of the four sign patterns of |Z_1|, |Z_2|.  The checker works with
integers (unit 10^-20) and is evaluated by the kernel (`decide +kernel`, no compiler, no axiom).
-/
import NumE
import NumExp
import NumCell
import NumC5Data

open Finset
set_option linter.unusedVariables false

namespace Hub.C5

/-! ### the checker -/

def cLi : ℤ := 127323954473516268614
def cUi : ℤ := 127323954473516268617
/-- `10^20 · (k/10) · m/10^7` -/
def Xa (k m : ℕ) : ℕ := k * m * 10 ^ 12
def Xg (g m : ℕ) : ℕ := g * m ^ 2 * 1000

def plN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | u :: U, z => u + z * plN U z / 10 ^ 20

def t1 (l u L : ℕ) : ℕ := 15907725963 * (10 ^ 20 - l) ^ 2 * (u + 3 * 10 ^ 20) * L / (16 * 10 ^ 17 * l * 10 ^ 20) + 1
def t2 (u : ℕ) : ℕ := 15907725963 * (7 * u * 10 ^ 20 + u ^ 2) / (32 * 10 ^ 11 * 10 ^ 20) + 1
def t3 (u : ℕ) : ℕ := (16 * u * 10 ^ 20 + u ^ 2) / (64 * 10 ^ 20) + 1
def t4 (l : ℕ) : ℕ := l ^ 3 * plN Ul l / (10 ^ 20) ^ 3
def t5 : ℕ := plN Ul (10 ^ 20)
def EUz (l u L : ℕ) : ℤ :=
  cUi + (t1 l u L : ℤ) + (t2 u : ℤ) - 3976931490750000000 + (t3 u : ℤ) - 26562500000000000000 + (t5 : ℤ) - (t4 l : ℤ)
def EUp (m L : ℕ) : ℤ := if m = 0 then cUi else EUz (eLo (Xa 20 m)) (eHi (Xa 20 m)) L

/-- `2 cosh` from below and from above, from `e^{-x} ∈ [l,u]` -/
def chL (X : ℕ) : ℕ := 10 ^ 40 / eHi X + eLo X
def chU (X : ℕ) : ℕ := 10 ^ 40 / eLo X + 1 + eHi X
/-- `e^{2.9t} + e^{-1.9t}` from above -/
def fU (m : ℕ) : ℕ := 10 ^ 40 / eLo (Xa 29 m) + 1 + eHi (Xa 19 m)
def scI (s : Bool) (l u : ℕ) : ℤ := if s then -(u : ℤ) else (l : ℤ)
def gL (s1 s2 : Bool) (m : ℕ) : List (ℕ × ℤ × ℤ) → ℤ
  | [] => 0
  | c :: l => (if 0 ≤ sg s1 * c.2.1 + sg s2 * c.2.2 then (sg s1 * c.2.1 + sg s2 * c.2.2) * (eLo (Xg c.1 m) : ℤ)
      else (sg s1 * c.2.1 + sg s2 * c.2.2) * (eHi (Xg c.1 m) : ℤ)) + gL s1 s2 m l
def gU (s1 s2 : Bool) (m : ℕ) : List (ℕ × ℤ × ℤ) → ℤ
  | [] => 0
  | c :: l => (if 0 ≤ sg s1 * c.2.1 + sg s2 * c.2.2 then (sg s1 * c.2.1 + sg s2 * c.2.2) * (eHi (Xg c.1 m) : ℤ)
      else (sg s1 * c.2.1 + sg s2 * c.2.2) * (eLo (Xg c.1 m) : ℤ)) + gU s1 s2 m l
def gM (m : ℕ) : List (ℕ × ℤ × ℤ) → ℕ
  | [] => 0
  | c :: l => (c.2.1.natAbs + c.2.2.natAbs) * c.1 ^ 2 * eHi (Xg c.1 m) + gM m l

def ptOK (s1 s2 : Bool) (p : Pt) : Bool :=
  (decide (p.m = 0) || (decide (0 < eLo (Xa 20 p.m)) && decide (eHi (p.L * 10 ^ 14) + eHi (Xa 20 p.m) ≤ 10 ^ 20)))
  && decide (0 < eLo (Xa 29 p.m)) && decide (0 < eLo (Xa 19 p.m)) && decide (0 < eLo (Xa 9 p.m))
  && decide (2 * p.t * 10 ^ 20 * 40000000 ≤ 40000000 * (cLi * chL (Xa 29 p.m)
      - EUp p.m p.L * (fU p.m : ℤ))
      + 10 ^ 20 * (11956172 * scI s1 (chL (Xa 19 p.m)) (chU (Xa 19 p.m)) + 10 ^ 7 * scI s2 (chL (Xa 9 p.m)) (chU (Xa 9 p.m))))
  && decide (p.gl * 10 ^ 7 ≤ gL s1 s2 p.m certL) && decide (gU s1 s2 p.m certL ≤ p.gu * 10 ^ 7)
  && decide (gM p.m certL ≤ p.M * 10 ^ 13) && decide (10 ^ 40 / eLo (Xa 29 p.m) + 1 + 10 ^ 20 ≤ p.c)

def Qq (b x : ℕ) : ℤ := if b ≤ 10 ^ 6 then (x : ℤ) ^ 2 * 10 ^ 5 else 10 ^ 17
def dd (p q : Pt) : ℤ := max 0 (q.gu - Qq q.m q.m - (p.gl - Qq q.m p.m))
def loss (p q : Pt) : ℤ :=
  (p.M : ℤ) * ((q.m : ℤ) ^ 2 - (p.m : ℤ) ^ 2) ^ 2 / (8 * 10 ^ 28) + 1 + 3 * (q.c : ℤ) * ((q.m : ℤ) - p.m) ^ 2 / (4 * 10 ^ 14) + 1
    + dd p q * ((q.m : ℤ) - p.m) / (4 * ((p.m : ℤ) + q.m)) + 1
def cellOK (p q : Pt) : Bool :=
  decide (p.m < q.m) && decide (loss p q ≤ p.t + p.gl - Qq q.m p.m + 15 * 10 ^ 11)
    && decide (loss p q ≤ q.t + q.gl - Qq q.m q.m + 15 * 10 ^ 11)
def cells : List Pt → Bool
  | p :: q :: l => cellOK p q && cells (q :: l)
  | _ => true

/-! ### soundness -/

lemma cL_le : (cLi : ℝ) ≤ 10 ^ 20 * cc := by
  have h := Real.pi_lt_d20
  unfold cc cLi; rw [← mul_div_assoc, le_div_iff₀ Real.pi_pos]; push_cast; nlinarith
lemma cU_ge : 10 ^ 20 * cc ≤ (cUi : ℝ) := by
  have h := Real.pi_gt_d20
  unfold cc cUi; rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos]; push_cast; nlinarith

lemma pl_nonneg (U : List ℕ) {Z : ℝ} (hZ : 0 ≤ Z) : 0 ≤ pl U Z := by
  induction U with
  | nil => simp [pl]
  | cons u U ih => unfold pl; positivity

lemma plN_le (U : List ℕ) {z : ℕ} {Z : ℝ} (h : (z : ℝ) ≤ 10 ^ 20 * Z) : (plN U z : ℝ) ≤ 10 ^ 20 * pl U Z := by
  have hZ : 0 ≤ Z := by have : (0 : ℝ) ≤ z := Nat.cast_nonneg z
                        by_contra hn; push_neg at hn; nlinarith
  induction U with
  | nil => simp [plN, pl]
  | cons u U ih =>
    have h2 : ((z * plN U z / 10 ^ 20 : ℕ) : ℝ) ≤ 10 ^ 20 * (Z * pl U Z) := by
      refine Nat.cast_div_le.trans ?_
      push_cast; rw [div_le_iff₀ (by positivity)]
      calc (z : ℝ) * plN U z ≤ (10 ^ 20 * Z) * (10 ^ 20 * pl U Z) := mul_le_mul h ih (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    unfold plN pl; push_cast at h2 ⊢
    have : (10 : ℝ) ^ 20 * ((u : ℝ) / 10 ^ 20 + Z * pl U Z) = u + 10 ^ 20 * (Z * pl U Z) := by field_simp; ring
    linarith

lemma pl_one : ∀ U : List ℕ, 10 ^ 20 * pl U 1 = (plN U (10 ^ 20) : ℝ) := fun U => by
  induction U with
  | nil => simp [pl, plN]
  | cons u U ih =>
    show 10 ^ 20 * ((u : ℝ) / 10 ^ 20 + 1 * pl U 1) = ((u + 10 ^ 20 * plN U (10 ^ 20) / 10 ^ 20 : ℕ) : ℝ)
    rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.cast_add, ← ih]; field_simp; ring

section
variable {l u L : ℕ} {Z : ℝ}

lemma t2_ge (hZ : 0 < Z) (hu : 10 ^ 20 * Z ≤ (u : ℝ)) : 10 ^ 20 * ((kq : ℝ) * (7 / 16 * Z + 1 / 16 * Z ^ 2)) ≤ (t2 u : ℝ) := by
  have hu2 : (10 ^ 20 * Z) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  unfold t2
  refine le_trans ?_ (div_succ_ge _ _ (by norm_num))
  unfold kq; push_cast; rw [le_div_iff₀ (by norm_num)]
  generalize (u : ℝ) = x at *
  have h1 : 7 * (10 ^ 20 * Z) * 10 ^ 20 + (10 ^ 20 * Z) ^ 2 ≤ 7 * x * 10 ^ 20 + x ^ 2 := by linarith
  linarith

lemma t3_ge (hZ : 0 < Z) (hu : 10 ^ 20 * Z ≤ (u : ℝ)) : 10 ^ 20 * (1 / 4 * Z + 1 / 64 * Z ^ 2) ≤ (t3 u : ℝ) := by
  have hu2 : (10 ^ 20 * Z) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  unfold t3
  refine le_trans ?_ (div_succ_ge _ _ (by norm_num))
  push_cast; rw [le_div_iff₀ (by norm_num)]
  generalize (u : ℝ) = x at *
  linarith

lemma t4_le (hZ : 0 < Z) (hl : (l : ℝ) ≤ 10 ^ 20 * Z) : (t4 l : ℝ) ≤ 10 ^ 20 * (Z ^ 3 * pl Ul Z) := by
  unfold t4
  refine Nat.cast_div_le.trans ?_
  have h := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg l) hl 3) (plN_le Ul hl) (Nat.cast_nonneg _) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  push_cast; ring

lemma t1_ge (hZ : 0 < Z) (hZ1 : Z < 1) (hl0 : 0 < l) (hl : (l : ℝ) ≤ 10 ^ 20 * Z) (hu : 10 ^ 20 * Z ≤ (u : ℝ)) :
    10 ^ 20 * ((kq : ℝ) * (PZ Z * (L / 10 ^ 6))) ≤ (t1 l u L : ℝ) := by
  have hl1 : l ≤ 10 ^ 20 := by
    have : (l : ℝ) ≤ 10 ^ 20 := by linarith
    exact_mod_cast this
  have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
  unfold t1
  refine le_trans ?_ (div_succ_ge _ _ (Nat.mul_pos (Nat.mul_pos (by norm_num) hl0) (by norm_num)))
  have c0 : ((10 ^ 20 - l : ℕ) : ℝ) = 10 ^ 20 - (l : ℝ) := by rw [Nat.cast_sub hl1]; push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, c0]
  have c1 : PZ Z ≤ ((10 ^ 20 - (l : ℝ)) / 10 ^ 20) ^ 2 * (((u : ℝ) + 3 * 10 ^ 20) / 10 ^ 20) / (8 * ((l : ℝ) / 10 ^ 20)) := by
    unfold PZ
    have d1 : 1 - Z ≤ (10 ^ 20 - (l : ℝ)) / 10 ^ 20 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have d2 : Z + 3 ≤ ((u : ℝ) + 3 * 10 ^ 20) / 10 ^ 20 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have d3 : (l : ℝ) / 10 ^ 20 ≤ Z := by rw [div_le_iff₀ (by norm_num)]; linarith
    have d4 : 0 ≤ 1 - Z := by linarith
    have d5 : 0 < (l : ℝ) / 10 ^ 20 := by positivity
    gcongr
  have hk : (0 : ℝ) ≤ kq := by unfold kq; push_cast; norm_num
  calc _ ≤ 10 ^ 20 * ((kq : ℝ) * (((10 ^ 20 - (l : ℝ)) / 10 ^ 20) ^ 2 * (((u : ℝ) + 3 * 10 ^ 20) / 10 ^ 20) / (8 * ((l : ℝ) / 10 ^ 20))
        * (L / 10 ^ 6))) := by gcongr
    _ = _ := by
      unfold kq; push_cast
      generalize (10 ^ 20 - (l : ℝ)) = y
      generalize (l : ℝ) = x at *
      have := hl0'.ne'
      field_simp; ring
end

/-- bound of `E` on a grid point -/
lemma EUz_ge {l u L : ℕ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (hl0 : 0 < l) (hl : (l : ℝ) ≤ 10 ^ 20 * s ^ 2)
    (hu : 10 ^ 20 * s ^ 2 ≤ (u : ℝ)) (hL : -Real.log (1 - s ^ 2) ≤ (L : ℝ) / 10 ^ 6) :
    10 ^ 20 * Es s ≤ (EUz l u L : ℝ) := by
  have h := Es_le h0 h1 hL
  have hZ0 : 0 < s ^ 2 := by positivity
  have hZ1 : s ^ 2 < 1 := pow_lt_one₀ h0.le h1 two_ne_zero
  have a1 := t1_ge (L := L) hZ0 hZ1 hl0 hl hu
  have a2 := t2_ge hZ0 hu
  have a3 := t3_ge hZ0 hu
  have a4 := t4_le hZ0 hl
  have a5 : 10 ^ 20 * pl Ul 1 = (t5 : ℝ) := pl_one Ul
  have a6 := cU_ge
  have hk : 10 ^ 20 * ((kq : ℝ) * (1 / 2)) = 3976931490750000000 := by unfold kq; push_cast; norm_num
  have e : (EUz l u L : ℝ) = cUi + t1 l u L + t2 u - 3976931490750000000 + t3 u - 26562500000000000000 + t5 - t4 l := by
    unfold EUz; push_cast; ring
  rw [e]
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 10 ^ 20 by positivity)
  unfold Eup at h'
  generalize (t1 l u L : ℝ) = x1 at *
  generalize (t2 u : ℝ) = x2 at *
  generalize (t3 u : ℝ) = x3 at *
  generalize (t4 l : ℝ) = x4 at *
  generalize (t5 : ℝ) = x5 at *
  generalize (cUi : ℝ) = x6 at *
  generalize pl Ul 1 = p1 at *
  generalize pl Ul (s ^ 2) = p2 at *
  generalize PZ (s ^ 2) = p3 at *
  generalize (kq : ℝ) = k at *
  generalize s ^ 2 = Z at *
  linarith

lemma exp_inv (x : ℝ) : (10 : ℝ) ^ 40 = 10 ^ 20 * Real.exp x * (10 ^ 20 * Real.exp (-x)) := by
  have e1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-(10 : ℝ) ^ 40) * e1

lemma chL_le {X : ℕ} : (chL X : ℝ) ≤ 10 ^ 20 * (2 * Real.cosh ((X : ℝ) / 10 ^ 20)) := by
  have h1 := eLo_le X; have h2 := eHi_ge X
  have h3 : (((10 : ℕ) ^ 40 / eHi X : ℕ) : ℝ) ≤ 10 ^ 20 * Real.exp ((X : ℝ) / 10 ^ 20) := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (lt_of_lt_of_le (by positivity) h2), exp_inv ((X : ℝ) / 10 ^ 20)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold chL; rw [Real.cosh_eq, Nat.cast_add]; linarith

lemma expU {X : ℕ} (h0 : 0 < eLo X) : 10 ^ 20 * Real.exp ((X : ℝ) / 10 ^ 20) ≤ ((10 ^ 40 / eLo X + 1 : ℕ) : ℝ) := by
  have h1 := eLo_le X
  have h0' : (0 : ℝ) < eLo X := by exact_mod_cast h0
  refine le_trans ?_ (div_succ_ge _ _ h0)
  rw [Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ h0', exp_inv ((X : ℝ) / 10 ^ 20)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma chU_ge {X : ℕ} (h0 : 0 < eLo X) : 10 ^ 20 * (2 * Real.cosh ((X : ℝ) / 10 ^ 20)) ≤ (chU X : ℝ) := by
  have h1 := expU h0; have h2 := eHi_ge X
  unfold chU; rw [Real.cosh_eq, Nat.cast_add]; linarith

lemma scI_le (s : Bool) {l u : ℕ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) : ((scI s l u : ℤ) : ℝ) ≤ -(sg s * x) := by
  cases s <;> simp [scI, sg] <;> linarith

end Hub.C5

#print axioms Hub.C5.EUz_ge
