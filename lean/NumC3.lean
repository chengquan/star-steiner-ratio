/-
NumC3.lean: eq:C3.  T_k by 200 terms and a crude tail; everything is a function of z = w²; cells with chords in z.
Checker with integers (unit 10^-20) for evaluation by the kernel.
-/
import NumExp
import NumCell
import NumC3Data

open Finset
set_option linter.unusedVariables false

namespace Hub.C3
open Hub.C5 (eLo eHi eLo_le eHi_ge div_succ_ge exp_chord exp_chord_low)

/-! ### the checker -/

/-- `10 L_n^∓` -/
def Lm (k n : ℕ) : ℤ := 10 * k + 20 * n - 29
def Lp (k n : ℕ) : ℤ := 10 * k + 20 * n + 19
def c4 (k : ℕ) : ℤ := if k = 1 then 4 else 1
def chain (k : ℕ) : ℕ → List ℕ → Bool
  | n, C :: C' :: l => decide ((2 * n - 1) * (2 * n + 2 * k - 1) * C ≤ 4 * (n + 1) * (n + k + 1) * C') && chain k (n + 1) (C' :: l)
  | n, [_] => decide (200 ≤ n)
  | _, [] => false
/-- a negative term from above, `10^20 · C · L/(L²+z)` -/
def hU (C : ℕ) (L : ℤ) (m : ℕ) : ℤ := (C : ℤ) * 100 * L / (10 * L ^ 2 + m) + 1
def SU (k m : ℕ) : ℕ → List ℕ → ℤ
  | n, C :: C' :: l => hU C (Lm k n) m + hU C (Lp k n) m + SU k m (n + 1) (C' :: l)
  | _, [C] => ((35 * C / 100 + 1 : ℕ) : ℤ)
  | _, [] => 0
def h0 (k : ℕ) (L : ℤ) (m : ℕ) : ℤ := 25 * c4 k * 10 ^ 20 * L / (10 * L ^ 2 + m)
def Xz (m g : ℕ) : ℕ := 10 ^ 20 * m / (4 * g)
def EL (m : ℕ) : List (ℕ × ℤ × ℤ) → ℤ
  | [] => 0
  | c :: l => (if 0 ≤ c.2.2 then c.2.2 * (eLo (Xz m c.1 + 1) : ℤ) / 10 ^ 20 else c.2.2 * (eHi (Xz m c.1) : ℤ) / 10 ^ 20) + EL m l
def EM (m : ℕ) : List (ℕ × ℤ × ℤ) → ℤ
  | [] => 0
  | c :: l => (if 0 ≤ c.2.2 then c.2.2 * (eHi (Xz m c.1) : ℤ) * 62500 / (c.1 ^ 2 * 10 ^ 20) + 1 else 0) + EM m l
def mh (c L : ℤ) (m : ℕ) : ℤ := c * L * 5000000000000000000000000000 / (10 * L ^ 2 + m) ^ 3 + 1
def ptOK (k : ℕ) (CL : List ℕ) (ML : List (ℕ × ℤ × ℤ)) (p : Pt) : Bool :=
  decide (p.G ≤ h0 k (Lm k 0) p.m + h0 k (Lp k 0) p.m - SU k p.m 1 CL + EL p.m ML)
  && decide (mh (c4 k) (Lp k 0) p.m + EM p.m ML ≤ p.M)
def cellOK (p q : Pt) : Bool :=
  decide (p.m < q.m) && decide ((p.M : ℤ) * ((q.m : ℤ) - p.m) ^ 2 / (8 * 10 ^ 6) + 1 < p.G)
    && decide ((p.M : ℤ) * ((q.m : ℤ) - p.m) ^ 2 / (8 * 10 ^ 6) + 1 < q.G)
def cells : List Pt → Bool
  | p :: q :: l => cellOK p q && cells (q :: l)
  | _ => true
/-- the coefficients `10^20 λ (π/γ)^(1/2)`, rounded down -/
def muOK (c : ℕ × ℤ × ℤ) : Bool :=
  decide (0 < c.1) && (if 0 ≤ c.2.1 then decide (0 ≤ c.2.2) && decide (c.2.2 ^ 2 * 10 ^ 11 * c.1 ≤ 10 ^ 20 * c.2.1 ^ 2 * 314159265358979323846)
    else decide (c.2.2 ≤ 0) && decide (10 ^ 20 * c.2.1 ^ 2 * 314159265358979323847 ≤ c.2.2 ^ 2 * 10 ^ 11 * c.1))

/-! ### functions with a chord bound -/

/-- `f ≥ chord - l` on `[a,b]` -/
def Low (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) * f a + θ * f b - l ≤ f ((1 - θ) * a + θ * b)

lemma Low.add {f g : ℝ → ℝ} {a b l l' : ℝ} (hf : Low f a b l) (hg : Low g a b l') : Low (fun z => f z + g z) a b (l + l') := by
  intro θ h0 h1; have h2 := hf θ h0 h1; have h3 := hg θ h0 h1
  show (1 - θ) * (f a + g a) + θ * (f b + g b) - (l + l') ≤ f _ + g _
  linarith

lemma Low.const (c a b : ℝ) : Low (fun _ => c) a b 0 := by
  intro θ _ _; show (1 - θ) * c + θ * c - 0 ≤ c; linarith

lemma Low.cell {f : ℝ → ℝ} {a b l z : ℝ} (h : Low f a b l) (hab : a < b) (h1 : a ≤ z) (h2 : z ≤ b) (hA : l < f a) (hB : l < f b) :
    0 < f z := by
  have hba : 0 < b - a := sub_pos.2 hab
  have k0 : 0 ≤ (z - a) / (b - a) := div_nonneg (by linarith) hba.le
  have k1 : (z - a) / (b - a) ≤ 1 := by rw [div_le_one hba]; linarith
  have h3 := h _ k0 k1
  have e : (z - a) / (b - a) * (b - a) = z - a := div_mul_cancel₀ _ hba.ne'
  generalize (z - a) / (b - a) = θ at *
  have ez : (1 - θ) * a + θ * b = z := by linarith
  rw [ez] at h3
  rcases eq_or_lt_of_le k0 with h4 | h4
  · rw [← h4] at h3; linarith
  · have h5 := mul_lt_mul_of_pos_left hB h4
    have h6 := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.2 k1)
    linarith

/-- `1/(D+z)` -/
lemma inv_chord {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < (1 - θ) * A + θ * B ∧ (1 - θ) * A⁻¹ + θ * B⁻¹ - ((1 - θ) * A + θ * B)⁻¹
      = θ * (1 - θ) * (B - A) ^ 2 * (A⁻¹ * B⁻¹ * ((1 - θ) * A + θ * B)⁻¹) := by
  have hX : 0 < (1 - θ) * A + θ * B := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simpa using hA
    · have := mul_pos h hB; have := mul_nonneg (sub_nonneg.2 h1) hA.le; linarith
  refine ⟨hX, ?_⟩
  have hX' := hX.ne'; have hA' := hA.ne'; have hB' := hB.ne'
  field_simp; ring

lemma low_neg {D m a b : ℝ} (ha : 0 < D + a) (hb : 0 < D + b) (hm : m ≤ 0) : Low (fun z => m / (D + z)) a b 0 := by
  intro θ h0 h1
  obtain ⟨hX, e⟩ := inv_chord ha hb h0 h1
  have e2 : D + ((1 - θ) * a + θ * b) = (1 - θ) * (D + a) + θ * (D + b) := by ring
  show (1 - θ) * (m / (D + a)) + θ * (m / (D + b)) - 0 ≤ m / (D + ((1 - θ) * a + θ * b))
  rw [e2]; simp only [div_eq_mul_inv]
  have h2 : 0 ≤ θ * (1 - θ) * (D + b - (D + a)) ^ 2 * ((D + a)⁻¹ * (D + b)⁻¹ * ((1 - θ) * (D + a) + θ * (D + b))⁻¹) := by
    have := sub_nonneg.2 h1; positivity
  rw [← e] at h2
  have := mul_le_mul_of_nonpos_left h2 hm
  linarith

lemma low_pos {D m a b : ℝ} (ha : 0 < D + a) (hab : a ≤ b) (hm : 0 ≤ m) :
    Low (fun z => m / (D + z)) a b ((b - a) ^ 2 / 8 * (2 * m * ((D + a)⁻¹) ^ 3)) := by
  intro θ h0 h1
  have hb : 0 < D + b := by linarith
  obtain ⟨hX, e⟩ := inv_chord ha hb h0 h1
  have e2 : D + ((1 - θ) * a + θ * b) = (1 - θ) * (D + a) + θ * (D + b) := by ring
  show (1 - θ) * (m / (D + a)) + θ * (m / (D + b)) - _ ≤ m / (D + ((1 - θ) * a + θ * b))
  rw [e2]; simp only [div_eq_mul_inv]
  have i1 : (D + b)⁻¹ ≤ (D + a)⁻¹ := inv_anti₀ ha (by linarith)
  have i2 : ((1 - θ) * (D + a) + θ * (D + b))⁻¹ ≤ (D + a)⁻¹ := inv_anti₀ ha (by nlinarith)
  have i3 : 0 < (D + a)⁻¹ := inv_pos.2 ha
  have h2 : θ * (1 - θ) * (D + b - (D + a)) ^ 2 * ((D + a)⁻¹ * (D + b)⁻¹ * ((1 - θ) * (D + a) + θ * (D + b))⁻¹)
      ≤ 1 / 4 * (b - a) ^ 2 * ((D + a)⁻¹ * (D + a)⁻¹ * (D + a)⁻¹) := by
    have j1 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * θ - 1)]
    have j2 : D + b - (D + a) = b - a := by ring
    rw [j2]
    have := inv_pos.2 hX; have := inv_pos.2 hb
    gcongr
  rw [← e] at h2
  have := mul_le_mul_of_nonneg_left h2 hm
  linarith

lemma low_exp_neg {κ m a b : ℝ} (hm : m ≤ 0) : Low (fun z => m * Real.exp (-(κ * z))) a b 0 := by
  intro θ h0 h1
  have h3 := exp_chord (-κ) a b h0 h1
  simp only [neg_mul] at h3
  have h4 := mul_le_mul_of_nonpos_left h3 hm
  show (1 - θ) * (m * Real.exp (-(κ * a))) + θ * (m * Real.exp (-(κ * b))) - 0 ≤ m * Real.exp (-(κ * ((1 - θ) * a + θ * b)))
  linarith

lemma low_exp_pos {κ m a b : ℝ} (hκ : 0 ≤ κ) (hab : a ≤ b) (hm : 0 ≤ m) :
    Low (fun z => m * Real.exp (-(κ * z))) a b ((b - a) ^ 2 / 8 * (m * κ ^ 2 * Real.exp (-(κ * a)))) := by
  intro θ h0 h1
  have h4 := mul_le_mul_of_nonneg_left (exp_chord_low hκ hab h0 h1) hm
  show (1 - θ) * (m * Real.exp (-(κ * a))) + θ * (m * Real.exp (-(κ * b))) - _ ≤ m * Real.exp (-(κ * ((1 - θ) * a + θ * b)))
  linarith

/-! ### the function that is computed -/

noncomputable def hh (L z : ℝ) : ℝ := L / (L ^ 2 + z)
/-- `L_n^∓` -/
noncomputable def lm (k n : ℕ) : ℝ := (Lm k n : ℝ) / 10
noncomputable def lp (k n : ℕ) : ℝ := (Lp k n : ℝ) / 10
noncomputable def SR (k : ℕ) (z : ℝ) : ℕ → List ℕ → ℝ
  | n, C :: C' :: l => (C : ℝ) / 10 ^ 20 * (hh (lm k n) z + hh (lp k n) z) + SR k z (n + 1) (C' :: l)
  | _, [C] => 35 / 100 * ((C : ℝ) / 10 ^ 20)
  | _, [] => 0
noncomputable def ER : List (ℕ × ℤ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | c :: l, z => (c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z)) + ER l z
noncomputable def EK : List (ℕ × ℤ × ℤ) → ℝ → ℝ
  | [], _ => 0
  | c :: l, z => (if 0 ≤ c.2.2 then (c.2.2 : ℝ) / 10 ^ 20 * (250 / (c.1 : ℝ)) ^ 2 * Real.exp (-(250 / (c.1 : ℝ) * z)) else 0) + EK l z
noncomputable def GG3 (k : ℕ) (CL : List ℕ) (ML : List (ℕ × ℤ × ℤ)) (z : ℝ) : ℝ :=
  (c4 k : ℝ) / 4 * hh (lm k 0) z + (c4 k : ℝ) / 4 * hh (lp k 0) z + -SR k z 1 CL + ER ML z
noncomputable def MM3 (k : ℕ) (ML : List (ℕ × ℤ × ℤ)) (z : ℝ) : ℝ :=
  2 * ((c4 k : ℝ) / 4 * lp k 0) * ((lp k 0 ^ 2 + z)⁻¹) ^ 3 + EK ML z

lemma lm_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < lm k n := by
  unfold lm Lm; have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast; linarith
lemma lp_pos {k n : ℕ} : 0 < lp k n := by unfold lp Lp; push_cast; positivity
lemma c4_pos (k : ℕ) : (0 : ℝ) < c4 k := by unfold c4; split_ifs <;> norm_num

lemma low_SR {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ (l : List ℕ) (C n : ℕ), 1 ≤ n → Low (fun z => -SR k z n (C :: l)) a b 0 := by
  intro l
  induction l with
  | nil => intro C n _; simp only [SR]; exact Low.const _ _ _
  | cons C' l ih =>
    intro C n hn
    have h1 := lm_pos hk hn; have h2 := lp_pos (k := k) (n := n)
    have m1 : -((C : ℝ) / 10 ^ 20 * lm k n) ≤ 0 := by rw [neg_nonpos]; positivity
    have m2 : -((C : ℝ) / 10 ^ 20 * lp k n) ≤ 0 := by rw [neg_nonpos]; positivity
    have := ((low_neg (D := lm k n ^ 2) (a := a) (b := b) (by positivity) (by positivity) m1).add
      (low_neg (D := lp k n ^ 2) (a := a) (b := b) (by positivity) (by positivity) m2)).add (ih C' (n + 1) (by omega))
    simp only [add_zero] at this
    convert this using 2 with z
    simp only [SR, hh]; ring

lemma low_ER {a b : ℝ} (hab : a ≤ b) : ∀ l : List (ℕ × ℤ × ℤ), Low (ER l) a b ((b - a) ^ 2 / 8 * EK l a) := by
  intro l
  induction l with
  | nil => simp only [ER, EK, mul_zero]; exact Low.const _ _ _
  | cons c l ih =>
    simp only [EK, mul_add]
    refine Low.add (f := fun z => (c.2.2 : ℝ) / 10 ^ 20 * Real.exp (-(250 / (c.1 : ℝ) * z))) ?_ ih
    split_ifs with h
    · have h' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast h
      exact low_exp_pos (by positivity) hab (by positivity)
    · have h' : (c.2.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      rw [mul_zero]; exact low_exp_neg (div_nonpos_of_nonpos_of_nonneg h' (by positivity))

theorem low_GG3 {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) (C : ℕ) (CL : List ℕ) (ML : List (ℕ × ℤ × ℤ)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Low (GG3 k (C :: CL) ML) a b ((b - a) ^ 2 / 8 * MM3 k ML a) := by
  have hb := ha.trans hab
  have hc := c4_pos k
  have h1 : lm k 0 < 0 := by
    unfold lm Lm; have h1 : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    push_cast; linarith
  have h1' : 0 < lm k 0 ^ 2 := by rw [sq]; exact mul_pos_of_neg_of_neg h1 h1
  have h2 := lp_pos (k := k) (n := 0)
  have m1 : (c4 k : ℝ) / 4 * lm k 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h1.le
  have := (((low_neg (D := lm k 0 ^ 2) (a := a) (b := b) (by positivity) (by positivity) m1).add
    (low_pos (D := lp k 0 ^ 2) (m := (c4 k : ℝ) / 4 * lp k 0) (a := a) (b := b) (by positivity) hab (by positivity))).add
    (low_SR hk ha hb CL C 1 le_rfl)).add (low_ER hab ML)
  convert this using 1
  · funext z; simp only [GG3, hh]; ring
  · unfold MM3; ring

/-! ### soundness of the evaluation -/

noncomputable def zm (m : ℕ) : ℝ := (m : ℝ) / 10 ^ 3

lemma hh_eq (L : ℤ) (m : ℕ) : hh ((L : ℝ) / 10) (zm m) = 100 * L / (10 * L ^ 2 + m) := by
  unfold hh zm
  have e : ((L : ℝ) / 10) ^ 2 + (m : ℝ) / 10 ^ 3 = (10 * L ^ 2 + m) / 1000 := by ring
  rw [e, div_div_eq_mul_div]; congr 1; ring

lemma fl_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast Int.ediv_mul_le a hb.ne'
lemma fl_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℤ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]; exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

lemma den_pos {L : ℤ} (hL : L ≠ 0) (m : ℕ) : 0 < 10 * L ^ 2 + (m : ℤ) := by positivity

lemma hU_ge (C : ℕ) {L : ℤ} (hL : L ≠ 0) (m : ℕ) : 10 ^ 20 * ((C : ℝ) / 10 ^ 20 * hh ((L : ℝ) / 10) (zm m)) ≤ (hU C L m : ℝ) := by
  have h := fl_ge ((C : ℤ) * 100 * L) _ (den_pos hL m)
  rw [hh_eq]; unfold hU
  push_cast at h ⊢
  refine (le_of_eq ?_).trans h
  field_simp; ring

lemma Lm_ne (k n : ℕ) : Lm k n ≠ 0 := by unfold Lm; omega
lemma Lp_ne (k n : ℕ) : Lp k n ≠ 0 := by unfold Lp; omega

lemma SU_ge (k m : ℕ) : ∀ (l : List ℕ) (C n : ℕ), 10 ^ 20 * SR k (zm m) n (C :: l) ≤ (SU k m n (C :: l) : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro C n
    have h := div_succ_ge (35 * C) 100 (by norm_num)
    simp only [SR, SU, Int.cast_natCast]
    refine le_trans (le_of_eq ?_) h
    push_cast; ring
  | cons C' l ih =>
    intro C n
    have h1 := hU_ge C (Lm_ne k n) m; have h2 := hU_ge C (Lp_ne k n) m; have h3 := ih C' (n + 1)
    simp only [SR, SU, Int.cast_add]; unfold lm lp; linarith

lemma h0_le (k : ℕ) {L : ℤ} (hL : L ≠ 0) (m : ℕ) : (h0 k L m : ℝ) ≤ 10 ^ 20 * ((c4 k : ℝ) / 4 * hh ((L : ℝ) / 10) (zm m)) := by
  have h := fl_le (25 * c4 k * 10 ^ 20 * L) _ (den_pos hL m)
  rw [hh_eq]; unfold h0
  refine h.trans (le_of_eq ?_)
  push_cast; ring

lemma Xz_bd (m : ℕ) {g : ℕ} (hg : 0 < g) : ((Xz m g : ℕ) : ℝ) / 10 ^ 20 ≤ 250 / (g : ℝ) * zm m
    ∧ 250 / (g : ℝ) * zm m ≤ ((Xz m g + 1 : ℕ) : ℝ) / 10 ^ 20 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have e : 250 / (g : ℝ) * zm m = ((10 ^ 20 * m : ℕ) : ℝ) / ((4 * g : ℕ) : ℝ) / 10 ^ 20 := by
    unfold zm; push_cast; field_simp; ring
  rw [e]; unfold Xz
  exact ⟨by gcongr; exact Nat.cast_div_le, by gcongr; exact div_succ_ge _ _ (by positivity)⟩

lemma e_lo (m : ℕ) {g : ℕ} (hg : 0 < g) : (eLo (Xz m g + 1) : ℝ) ≤ 10 ^ 20 * Real.exp (-(250 / (g : ℝ) * zm m)) := by
  refine (eLo_le _).trans ?_
  have := (Xz_bd m hg).2
  gcongr
lemma e_hi (m : ℕ) {g : ℕ} (hg : 0 < g) : 10 ^ 20 * Real.exp (-(250 / (g : ℝ) * zm m)) ≤ (eHi (Xz m g) : ℝ) := by
  refine le_trans ?_ (eHi_ge _)
  have := (Xz_bd m hg).1
  gcongr

lemma EL_le (m : ℕ) (l : List (ℕ × ℤ × ℤ)) (hl : ∀ c ∈ l, 0 < c.1) : (EL m l : ℝ) ≤ 10 ^ 20 * ER l (zm m) := by
  induction l with
  | nil => simp [EL, ER]
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self _ _)
    have ih' := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    simp only [EL, ER, Int.cast_add, mul_add]
    refine add_le_add ?_ ih'
    split_ifs with h
    · have h' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast h
      refine (fl_le _ _ (by norm_num)).trans ?_
      have := mul_le_mul_of_nonneg_left (e_lo m hc) h'
      rw [div_le_iff₀ (by norm_num)]; push_cast; linarith
    · have h' : (c.2.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      refine (fl_le _ _ (by norm_num)).trans ?_
      have := mul_le_mul_of_nonpos_left (e_hi m hc) h'
      rw [div_le_iff₀ (by norm_num)]; push_cast; linarith

lemma EM_ge (m : ℕ) (l : List (ℕ × ℤ × ℤ)) (hl : ∀ c ∈ l, 0 < c.1) : 10 ^ 20 * EK l (zm m) ≤ (EM m l : ℝ) := by
  induction l with
  | nil => simp [EM, EK]
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self _ _)
    have hc' : (0 : ℝ) < c.1 := by exact_mod_cast hc
    have ih' := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    simp only [EM, EK, Int.cast_add, mul_add]
    refine add_le_add ?_ ih'
    split_ifs with h
    · have h' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast h
      have h2 := fl_ge (c.2.2 * (eHi (Xz m c.1) : ℤ) * 62500) (c.1 ^ 2 * 10 ^ 20) (by positivity)
      rw [Int.cast_add, Int.cast_one]
      refine le_trans ?_ h2
      have := mul_le_mul_of_nonneg_left (e_hi m hc) (show 0 ≤ (c.2.2 : ℝ) * 62500 / ((c.1 : ℝ) ^ 2 * 10 ^ 20) by positivity)
      refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
      · field_simp; ring
      · push_cast; ring
    · simp

lemma mh_ge (c : ℤ) {L : ℤ} (hL : L ≠ 0) (m : ℕ) :
    10 ^ 20 * (2 * ((c : ℝ) / 4 * ((L : ℝ) / 10)) * ((((L : ℝ) / 10) ^ 2 + zm m)⁻¹) ^ 3) ≤ (mh c L m : ℝ) := by
  have hd := den_pos hL m
  have a2 := fl_ge (c * L * 5000000000000000000000000000) ((10 * L ^ 2 + (m : ℤ)) ^ 3) (pow_pos hd 3)
  have hd' : (0 : ℝ) < 10 * (L : ℝ) ^ 2 + m := by exact_mod_cast hd
  unfold mh; rw [Int.cast_add, Int.cast_one]
  refine le_trans (le_of_eq ?_) a2
  unfold zm
  have e : ((L : ℝ) / 10) ^ 2 + (m : ℝ) / 10 ^ 3 = (10 * (L : ℝ) ^ 2 + m) / 1000 := by ring
  rw [e, inv_div, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_ofNat]
  generalize 10 * (L : ℝ) ^ 2 + (m : ℝ) = Y at *
  field_simp; ring

structure PtS (k : ℕ) (CL : List ℕ) (ML : List (ℕ × ℤ × ℤ)) (p : Pt) : Prop where
  g : (p.G : ℝ) ≤ 10 ^ 20 * GG3 k CL ML (zm p.m)
  m : 10 ^ 20 * MM3 k ML (zm p.m) ≤ (p.M : ℝ)

theorem pt_sound {k : ℕ} {C : ℕ} {CL : List ℕ} {ML : List (ℕ × ℤ × ℤ)} (hl : ∀ c ∈ ML, 0 < c.1) {p : Pt}
    (h : ptOK k (C :: CL) ML p = true) : PtS k (C :: CL) ML p := by
  simp only [ptOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have h1' : (p.G : ℝ) ≤ _ := Int.cast_le.2 h1
    rw [Int.cast_add, Int.cast_sub, Int.cast_add] at h1'
    have a1 := h0_le k (Lm_ne k 0) p.m; have a2 := h0_le k (Lp_ne k 0) p.m
    have a3 := SU_ge k p.m CL C 1; have a4 := EL_le p.m ML hl
    unfold GG3 lm lp; linarith
  · have h2' : _ ≤ ((p.M : ℤ) : ℝ) := Int.cast_le.2 h2
    rw [Int.cast_add, Int.cast_natCast] at h2'
    have a1 := EM_ge p.m ML hl
    have a2 := mh_ge (c4 k) (Lp_ne k 0) p.m
    unfold MM3; rw [mul_add]; unfold lp; linarith

theorem cells_sound {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2) {C : ℕ} {CL : List ℕ} {ML : List (ℕ × ℤ × ℤ)} (hl : ∀ c ∈ ML, 0 < c.1) :
    ∀ (l : List Pt) (p q : Pt), (∀ x ∈ p :: q :: l, ptOK k (C :: CL) ML x = true) → cells (p :: q :: l) = true →
    ∀ z : ℝ, zm p.m ≤ z → z ≤ zm ((q :: l).getLast (List.cons_ne_nil _ _)).m → 0 < GG3 k (C :: CL) ML z := by
  have one : ∀ p q : Pt, PtS k (C :: CL) ML p → PtS k (C :: CL) ML q → cellOK p q = true → ∀ z : ℝ, zm p.m ≤ z → z ≤ zm q.m →
      0 < GG3 k (C :: CL) ML z := by
    intro p q hp hq h z h1 h2
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hm, hA⟩, hB⟩ := h
    have hm' : (p.m : ℝ) < q.m := by exact_mod_cast hm
    have hab : zm p.m < zm q.m := by unfold zm; gcongr
    have ha : 0 ≤ zm p.m := by unfold zm; positivity
    have a1 := fl_ge ((p.M : ℤ) * ((q.m : ℤ) - p.m) ^ 2) (8 * 10 ^ 6) (by norm_num)
    have hA' : _ < (p.G : ℝ) := Int.cast_lt.2 hA
    have hB' : _ < (q.G : ℝ) := Int.cast_lt.2 hB
    rw [Int.cast_add, Int.cast_one] at hA' hB'
    have a2 : 10 ^ 20 * ((zm q.m - zm p.m) ^ 2 / 8 * MM3 k ML (zm p.m))
        ≤ (((p.M : ℤ) * ((q.m : ℤ) - p.m) ^ 2 : ℤ) : ℝ) / ((8 * 10 ^ 6 : ℤ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hp.m (show 0 ≤ (zm q.m - zm p.m) ^ 2 / 8 by positivity)
      refine (le_of_eq (by ring)).trans (this.trans (le_of_eq ?_))
      unfold zm; push_cast; ring
    have S0 : (0 : ℝ) < 10 ^ 20 := by positivity
    exact (low_GG3 hk hk2 C CL ML ha hab.le).cell hab h1 h2
      (lt_of_mul_lt_mul_left (by linarith [hp.g]) S0.le) (lt_of_mul_lt_mul_left (by linarith [hq.g]) S0.le)
  intro l
  induction l with
  | nil =>
    intro p q hp hc z h1 h2
    simp only [cells, Bool.and_eq_true] at hc
    exact one p q (pt_sound hl (hp p (by simp))) (pt_sound hl (hp q (by simp))) hc.1 z h1 h2
  | cons r l ih =>
    intro p q hp hc z h1 h2
    rw [cells, Bool.and_eq_true] at hc
    rcases le_or_lt z (zm q.m) with h | h
    · exact one p q (pt_sound hl (hp p (by simp))) (pt_sound hl (hp q (by simp))) hc.1 z h1 h
    · refine ih q r (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc.2 z h.le ?_
      rwa [List.getLast_cons (List.cons_ne_nil r l)] at h2

end Hub.C3

#print axioms Hub.C3.cells_sound
