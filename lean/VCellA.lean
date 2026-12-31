/-
VCellA.lean: series of `T_k` cut with a tail bound, integer cells for `T_k(w) P(w²) ≥ 1` (used in VC3, VC4, VC5)
-/
import VLow

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

/-! ### the series with a tail bound -/
noncomputable def lor (L u : ℝ) : ℝ := L / (L ^ 2 + u)
noncomputable def tt (k n : ℕ) (u : ℝ) : ℝ :=
  -2 * an n * an (n + k) * (lor ((k : ℝ) - 1 / 2 + 2 * n - 2.4) u + lor ((k : ℝ) - 1 / 2 + 2 * n + 2.4) u)

lemma lor_le {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) : lor L u ≤ 1 / L := by
  unfold lor; rw [div_le_div_iff₀ (by positivity) hL]; nlinarith
lemma lor_nonneg {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) : 0 ≤ lor L u := by unfold lor; positivity
lemma lor_anti {L u v : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (h : u ≤ v) : lor L v ≤ lor L u := by
  unfold lor; exact div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)

lemma an_abs_anti {n m : ℕ} (h : n ≤ m) : |an m| ≤ |an n| := by
  have : Antitone fun n => |an n| := antitone_nat_of_succ_le fun n => by
    rw [an_succ, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_one (by positivity), abs_le]
    constructor <;> linarith
  exact this h

lemma an_tail_sum (N m : ℕ) : ∑ i ∈ range m, |an (i + (N + 1))| ≤ -2 * ((N : ℝ) + 1) * an (N + 1) := by
  have h1 : ∑ i ∈ range m, |an (i + (N + 1))| = -∑ i ∈ range m, an (N + 1 + i) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [show i + (N + 1) = (N + i) + 1 by ring, show N + 1 + i = (N + i) + 1 by ring]
    exact abs_of_neg (an_neg _)
  have h2 := sum_an (N + m)
  rw [show N + m + 1 = N + 1 + m by ring, sum_range_add, sum_an N] at h2
  have h3 := an_neg (N + m)
  have h4 : 0 ≤ -2 * (((N + m : ℕ) : ℝ) + 1) * an (N + 1 + m) := by
    rw [show N + 1 + m = N + m + 1 by ring]
    have : (0 : ℝ) ≤ ((N + m : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [h1]; linarith

noncomputable def tauT (k N : ℕ) : ℝ :=
  4 * (-an (N + 1 + k)) * (-2 * ((N : ℝ) + 1) * an (N + 1)) / ((k : ℝ) - 1 / 2 + 2 * (N + 1) - 2.4)

lemma alT {A B S a L : ℝ} (h : A * (B * S) ≤ A * (a * (1 / L + 1 / L))) : 2 * A * B * S ≤ 4 * a / L * A := by
  calc 2 * A * B * S = 2 * (A * (B * S)) := by ring
    _ ≤ 2 * (A * (a * (1 / L + 1 / L))) := mul_le_mul_of_nonneg_left h zero_le_two
    _ = _ := by ring
lemma T_cut {k : ℕ} (hk : 3 ≤ k) (N : ℕ) {w : ℝ} (hw : 0 < w) :
    ∑ n ∈ range (N + 1), tt k n (w ^ 2) - tauT k N ≤ Tk k w := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : Tk k w = ∑' n, tt k n (w ^ 2) := rfl
  set L := (k : ℝ) - 1 / 2 + 2 * (N + 1) - 2.4 with hL
  have hL0 : 0 < L := by rw [hL]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; norm_num; linarith
  set C := 4 * (-an (N + 1 + k)) / L with hC
  have ha : 0 < -an (N + 1 + k) := by
    rw [show N + 1 + k = (N + k) + 1 by ring]; linarith [an_neg (N + k)]
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hterm : ∀ i, |tt k (i + (N + 1)) (w ^ 2)| ≤ C * |an (i + (N + 1))| := fun i => by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have c1 : L ≤ (k : ℝ) - 1 / 2 + 2 * ((i + (N + 1) : ℕ) : ℝ) - 2.4 := by rw [hL]; push_cast; linarith
    have c2 : L ≤ (k : ℝ) - 1 / 2 + 2 * ((i + (N + 1) : ℕ) : ℝ) + 2.4 := by linarith
    have l1 := (lor_le (lt_of_lt_of_le hL0 c1) (sq_nonneg w)).trans (one_div_le_one_div_of_le hL0 c1)
    have l2 := (lor_le (lt_of_lt_of_le hL0 c2) (sq_nonneg w)).trans (one_div_le_one_div_of_le hL0 c2)
    have l3 := lor_nonneg (lt_of_lt_of_le hL0 c1) (sq_nonneg w)
    have l4 := lor_nonneg (lt_of_lt_of_le hL0 c2) (sq_nonneg w)
    have h5 : |an (i + (N + 1) + k)| ≤ -an (N + 1 + k) := by
      refine (an_abs_anti (show N + 1 + k ≤ i + (N + 1) + k by omega)).trans (le_of_eq ?_)
      exact abs_of_neg (by linarith)
    unfold tt
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (add_nonneg l3 l4)]
    have h6 := mul_le_mul h5 (add_le_add l1 l2) (add_nonneg l3 l4) ha.le
    have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg (an (i + (N + 1))))
    have e : |(-2 : ℝ)| = 2 := by norm_num
    rw [e, hC]
    exact alT h7
  have hs1 : Summable fun i => C * |an (i + (N + 1))| := ((summable_nat_add_iff (N + 1)).2 an_summable).mul_left C
  have hs2 : Summable fun i => tt k (i + (N + 1)) (w ^ 2) :=
    Summable.of_norm_bounded _ hs1 fun i => by rw [Real.norm_eq_abs]; exact hterm i
  have hs : Summable fun n => tt k n (w ^ 2) := (summable_nat_add_iff (N + 1)).1 hs2
  rw [hT, ← sum_add_tsum_nat_add (N + 1) hs]
  have h1 : -(∑' i, C * |an (i + (N + 1))|) ≤ ∑' i, tt k (i + (N + 1)) (w ^ 2) := by
    rw [← tsum_neg]; exact tsum_le_tsum (fun i => (abs_le.1 (hterm i)).1) hs1.neg hs2
  have h2 : ∑' i, C * |an (i + (N + 1))| ≤ tauT k N := by
    rw [tsum_mul_left]
    have := tsum_le_of_sum_range_le (fun n => abs_nonneg _) (an_tail_sum N)
    refine (mul_le_mul_of_nonneg_left this hC0).trans (le_of_eq ?_)
    unfold tauT; rw [hC]; ring
  linarith

/-! ### integers -/
def CM : ℕ := 10 ^ 12
def SSc : ℕ := 10 ^ 15
def anQ : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((n : ℚ) - 1 / 2) / (n + 1) * anQ n
lemma anQ_cast : ∀ n, ((anQ n : ℚ) : ℝ) = an n
  | 0 => by unfold anQ; simp [an_zero]
  | n + 1 => by rw [anQ, an_succ, ← anQ_cast n]; push_cast; ring

structure CD where
  k : ℕ
  c0 : ℕ
  L0 : ℕ
  M0 : ℕ
  tau : ℕ
  dv : ℕ
  s0 : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  ds : List ℕ

/-- `d ≥ 10^15 · 2 a_n a_{n+k}` along the list -/
def chkL (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: l => decide (2 * anQ n * anQ (n + k) * SSc ≤ d) && chkL k (n + 1) l
def okD (d : CD) : Bool :=
  Nat.ble 3 d.k && Nat.beq (d.L0 + 29) (10 * d.k) && Nat.beq d.M0 (10 * d.k + 19) && Nat.ble 1 d.dv && Nat.ble 1 d.s0 &&
  decide ((d.c0 : ℚ) ≤ -2 * anQ d.k * SSc) && chkL d.k 1 d.ds &&
  decide (4 * (-anQ (d.ds.length + 1 + d.k)) * (-2 * ((d.ds.length : ℚ) + 1) * anQ (d.ds.length + 1))
    / ((d.k : ℚ) - 1 / 2 + 2 * (d.ds.length + 1) - 12 / 5) * SSc ≤ d.tau)

def posI (d : CD) (b : ℕ) : ℕ :=
  d.c0 * 10 * d.L0 * CM / (d.L0 * d.L0 * CM + 100 * b) + d.c0 * 10 * d.M0 * CM / (d.M0 * d.M0 * CM + 100 * b)
def negI (a : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | L, M, d :: l => (d * 10 * L * CM / (L * L * CM + 100 * a) + 1) + (d * 10 * M * CM / (M * M * CM + 100 * a) + 1)
      + negI a (L + 20) (M + 20) l
def cellC (d : CD) (a b eU eL : ℕ) : Bool :=
  let n := negI a (d.L0 + 20) (d.M0 + 20) d.ds + d.tau
  let t := posI d b - n
  Nat.ble n (posI d b) &&
  Nat.ble (SSc * 10 ^ 6 * CM ^ 2 + t * (eU * (d.p * CM + d.q * b)))
    (t * (d.a0 * CM ^ 2 + d.a1 * a * CM + d.a2 * a * a + d.r * (a * a / CM) * eL))
def nU (s eU : ℕ) : ℕ := if Nat.ble s CM = true then eU * (CM - s + s * s / (2 * CM) + 1) / CM + 1 else eU
def nL (s eL : ℕ) : ℕ := eL * (CM - s) / CM
def runC (d : CD) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, x => x
  | f + 1, (a, eU, eL) =>
    let s := a / d.dv + d.s0
    if cellC d a (a + s) eU (nL s eL) = true then runC d f (a + s, nU s eU, nL s eL) else (0, 0, 0)

lemma CM_pos : (0 : ℝ) < CM := by unfold CM; norm_num
lemma SS_pos : (0 : ℝ) < SSc := by unfold SSc; norm_num
/-- the majorant of `1/T_k`, `u = w²` -/
noncomputable def Pol (d : CD) (u : ℝ) : ℝ :=
  (d.a0 + d.a1 * u + d.a2 * u ^ 2 + exp (-u) * (d.r * u ^ 2 - d.p - d.q * u)) / 10 ^ 6
def CovC (d : CD) (a b : ℕ) : Prop :=
  ∀ w : ℝ, 0 < w → (a : ℝ) / CM ≤ w ^ 2 → w ^ 2 < (b : ℝ) / CM → 1 ≤ Tk d.k w * Pol d (w ^ 2)
lemma CovC.trans {d : CD} {a b c : ℕ} (h : CovC d a b) (h' : CovC d b c) : CovC d a c := fun w h0 h1 h2 => by
  rcases lt_or_le (w ^ 2) ((b : ℝ) / CM) with h4 | h4
  · exact h w h0 h1 h4
  · exact h' w h0 h4 h2
def StC (x : ℕ × ℕ × ℕ) : Prop := exp (-((x.1 : ℝ) / CM)) * CM ≤ x.2.1 ∧ (x.2.2 : ℝ) ≤ exp (-((x.1 : ℝ) / CM)) * CM

lemma lor_eq (d L a : ℕ) : ((d * 10 * L * CM : ℕ) : ℝ) / ((L * L * CM + 100 * a : ℕ) : ℝ) = d * lor ((L : ℝ) / 10) ((a : ℝ) / CM) := by
  have hC := CM_pos
  unfold lor; push_cast
  have e : ((L : ℝ) / 10) ^ 2 + (a : ℝ) / CM = (L * L * CM + 100 * a) / (100 * CM) := by field_simp; ring
  rw [e, div_div_eq_mul_div]; ring
lemma lor_dn {d L b : ℕ} {x u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (hx : (d : ℝ) ≤ x * SSc) (h : u ≤ (b : ℝ) / CM) :
    ((d * 10 * L * CM / (L * L * CM + 100 * b) : ℕ) : ℝ) ≤ x * lor ((L : ℝ) / 10) u * SSc := by
  have hL' : (0 : ℝ) < (L : ℝ) / 10 := by positivity
  refine Nat.cast_div_le.trans ?_
  rw [lor_eq]
  have h1 := lor_anti hL' hu h
  have h2 := lor_nonneg hL' (hu.trans h)
  calc _ ≤ x * SSc * lor ((L : ℝ) / 10) u := mul_le_mul hx h1 h2 ((Nat.cast_nonneg d).trans hx)
    _ = _ := by ring
lemma lor_up {d L a : ℕ} {x u : ℝ} (hL : 0 < L) (hx0 : 0 ≤ x) (hx : x * SSc ≤ d) (h : (a : ℝ) / CM ≤ u) :
    x * lor ((L : ℝ) / 10) u * SSc ≤ ((d * 10 * L * CM / (L * L * CM + 100 * a) + 1 : ℕ) : ℝ) := by
  have hL' : (0 : ℝ) < (L : ℝ) / 10 := by positivity
  have ha : (0 : ℝ) ≤ (a : ℝ) / CM := div_nonneg (Nat.cast_nonneg _) CM_pos.le
  have hB : 0 < L * L * CM + 100 * a := by
    have : 0 < CM := by unfold CM; norm_num
    positivity
  have h3 : ((d * 10 * L * CM : ℕ) : ℝ) / ((L * L * CM + 100 * a : ℕ) : ℝ)
      ≤ ((d * 10 * L * CM / (L * L * CM + 100 * a) + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hB)]
    exact_mod_cast (Nat.lt_div_mul_add (a := d * 10 * L * CM) hB).le.trans (le_of_eq (by ring))
  refine le_trans ?_ h3
  rw [lor_eq]
  have h1 := lor_anti hL' ha h
  have h2 := lor_nonneg hL' (ha.trans h)
  calc x * lor ((L : ℝ) / 10) u * SSc = x * SSc * lor ((L : ℝ) / 10) u := by ring
    _ ≤ _ := mul_le_mul hx h1 h2 (Nat.cast_nonneg d)

lemma an_mul_nonneg {n k : ℕ} (hn : 1 ≤ n) : 0 ≤ 2 * an n * an (n + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := an_neg m; have h2 := an_neg (m + k)
  rw [show m + 1 + k = m + k + 1 by ring]; nlinarith

lemma negI_le {k a : ℕ} {u : ℝ} (hk : 3 ≤ k) (h : (a : ℝ) / CM ≤ u) : ∀ (l : List ℕ) (n L M : ℕ), 1 ≤ n → chkL k n l = true →
    L + 29 = 10 * k + 20 * n → M = 10 * k + 19 + 20 * n →
    -(∑ i ∈ range l.length, tt k (n + i) u) * SSc ≤ negI a L M l
  | [], n, L, M, _, _, _, _ => by simp [negI]
  | d :: l, n, L, M, hn, hc, hL, hM => by
    unfold chkL at hc; rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    have ih := negI_le hk h l (n + 1) (L + 20) (M + 20) (by omega) hc.2 (by omega) (by omega)
    have hd := (Rat.cast_le (K := ℝ)).2 hc.1
    push_cast [anQ_cast] at hd
    have e1 : (k : ℝ) - 1 / 2 + 2 * (n : ℝ) - 2.4 = (L : ℝ) / 10 := by
      have : (L : ℝ) + 29 = 10 * k + 20 * n := by exact_mod_cast hL
      norm_num; linarith
    have e2 : (k : ℝ) - 1 / 2 + 2 * (n : ℝ) + 2.4 = (M : ℝ) / 10 := by
      have : (M : ℝ) = 10 * k + 19 + 20 * n := by exact_mod_cast hM
      norm_num; linarith
    have b1 := lor_up (L := L) (by omega) (an_mul_nonneg (k := k) hn) hd h
    have b2 := lor_up (L := M) (by omega) (an_mul_nonneg (k := k) hn) hd h
    rw [List.length_cons, sum_range_succ', negI]
    have e3 : ∑ i ∈ range l.length, tt k (n + (i + 1)) u = ∑ i ∈ range l.length, tt k (n + 1 + i) u :=
      sum_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring]
    have e4 : tt k (n + 0) u = -(2 * an n * an (n + k) * lor ((L : ℝ) / 10) u + 2 * an n * an (n + k) * lor ((M : ℝ) / 10) u) := by
      rw [add_zero]; unfold tt; rw [e1, e2]; ring
    rw [e3, e4]
    push_cast at b1 b2 ih ⊢
    linarith

lemma okD_spec {d : CD} (hok : okD d = true) : 3 ≤ d.k ∧ d.L0 + 29 = 10 * d.k ∧ d.M0 = 10 * d.k + 19 ∧
    (d.c0 : ℝ) ≤ -2 * an d.k * SSc ∧ chkL d.k 1 d.ds = true ∧ tauT d.k d.ds.length * SSc ≤ d.tau := by
  unfold okD at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨k3, l0⟩, m0⟩, _⟩, _⟩, hc0⟩, hds⟩, htau⟩ := hok
  have hc := (Rat.cast_le (K := ℝ)).2 hc0
  have ht := (Rat.cast_le (K := ℝ)).2 htau
  push_cast [anQ_cast] at hc ht
  refine ⟨k3, l0, m0, hc, hds, le_trans (le_of_eq ?_) ht⟩
  unfold tauT; norm_num
lemma t_alg {t1 t2 x1 x2 g n τ T Y S : ℝ} (hS : 0 ≤ S) (h1 : t1 ≤ x1 * S) (h2 : t2 ≤ x2 * S) (hn : -g * S ≤ n) (ht : Y * S ≤ τ)
    (hT : g + (x1 + x2) - Y ≤ T) : t1 + t2 - (n + τ) ≤ T * S := by
  have := mul_le_mul_of_nonneg_right hT hS
  have e : (g + (x1 + x2) - Y) * S = x1 * S + x2 * S + g * S - Y * S := by ring
  rw [e] at this; linarith
lemma t_low {d : CD} (hok : okD d = true) {a b : ℕ} (h3 : negI a (d.L0 + 20) (d.M0 + 20) d.ds + d.tau ≤ posI d b)
    {w : ℝ} (hw : 0 < w) (h1 : (a : ℝ) / CM ≤ w ^ 2) (h2 : w ^ 2 < (b : ℝ) / CM) :
    ((posI d b - (negI a (d.L0 + 20) (d.M0 + 20) d.ds + d.tau) : ℕ) : ℝ) ≤ Tk d.k w * SSc := by
  obtain ⟨k3, l0, m0, hc, hds, ht⟩ := okD_spec hok
  have hu0 : 0 ≤ w ^ 2 := sq_nonneg w
  have hn := negI_le k3 h1 d.ds 1 (d.L0 + 20) (d.M0 + 20) le_rfl hds (by omega) (by omega)
  have hcut := T_cut k3 d.ds.length hw
  have hp1 := lor_dn (L := d.L0) (by omega) hu0 hc h2.le
  have hp2 := lor_dn (L := d.M0) (by omega) hu0 hc h2.le
  have e1 : (d.k : ℝ) - 1 / 2 + 2 * ((0 : ℕ) : ℝ) - 2.4 = (d.L0 : ℝ) / 10 := by
    have : (d.L0 : ℝ) + 29 = 10 * d.k := by exact_mod_cast l0
    push_cast; norm_num; linarith only [this]
  have e2 : (d.k : ℝ) - 1 / 2 + 2 * ((0 : ℕ) : ℝ) + 2.4 = (d.M0 : ℝ) / 10 := by
    have : (d.M0 : ℝ) = 10 * d.k + 19 := by exact_mod_cast m0
    push_cast; norm_num; linarith only [this]
  have e0 : tt d.k 0 (w ^ 2) = -2 * an d.k * lor ((d.L0 : ℝ) / 10) (w ^ 2) + -2 * an d.k * lor ((d.M0 : ℝ) / 10) (w ^ 2) := by
    unfold tt; rw [e1, e2, an_zero, zero_add, mul_one, mul_add]
  have es : ∑ i ∈ range d.ds.length, tt d.k (1 + i) (w ^ 2) = ∑ i ∈ range d.ds.length, tt d.k (i + 1) (w ^ 2) :=
    sum_congr rfl fun i _ => by rw [add_comm]
  rw [sum_range_succ', e0] at hcut
  rw [es] at hn
  rw [Nat.cast_sub h3]
  unfold posI
  rw [Nat.cast_add, Nat.cast_add]
  exact t_alg SS_pos.le hp1 hp2 hn ht hcut
lemma P_alg {A0 A1 A2 p q r a b u C U L E g : ℝ} (p1 : 0 ≤ A1) (p2 : 0 ≤ A2) (pp : 0 ≤ p) (pq : 0 ≤ q) (pr : 0 ≤ r)
    (ha : 0 ≤ a) (hC : 0 < C) (hu : 0 ≤ u) (hE : 0 ≤ E) (hU0 : 0 ≤ U) (hL0 : 0 ≤ L)
    (hau : a ≤ u * C) (hub : u * C ≤ b) (E1 : E * C ≤ U) (E2 : L ≤ E * C) (hg : g ≤ u ^ 2 * C) :
    A0 * C ^ 2 + A1 * a * C + A2 * a * a + r * g * L - U * (p * C + q * b)
      ≤ (A0 + A1 * u + A2 * u ^ 2 + E * (r * u ^ 2 - p - q * u)) * C ^ 2 := by
  have q1 : A1 * a * C ≤ A1 * (u * C) * C := by gcongr
  have q2 : A2 * a * a ≤ A2 * (u * C) * (u * C) := by gcongr
  have q3 : r * g * L ≤ r * (u ^ 2 * C) * (E * C) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hg pr) E2 hL0 (by positivity)
  have q4 : E * C * (p * C + q * (u * C)) ≤ U * (p * C + q * b) :=
    mul_le_mul E1 (add_le_add_left (mul_le_mul_of_nonneg_left hub pq) _) (by positivity) hU0
  have e : (A0 + A1 * u + A2 * u ^ 2 + E * (r * u ^ 2 - p - q * u)) * C ^ 2 = A0 * C ^ 2 + A1 * (u * C) * C
    + A2 * (u * C) * (u * C) + r * (u ^ 2 * C) * (E * C) - E * C * (p * C + q * (u * C)) := by ring
  rw [e]
  exact sub_le_sub (add_le_add (add_le_add (add_le_add_left q1 _) q2) q3) q4
lemma F_alg {t T X P S c K : ℝ} (hK : 0 < K) (hS : 0 < S) (hc : 0 < c) (ht0 : 0 ≤ t) (hT : t ≤ T * S) (hXP : X ≤ P * c)
    (h5 : S * K * c ≤ t * X) : 1 ≤ T * (P / K) := by
  have h0 : 0 < t * X := lt_of_lt_of_le (by positivity) h5
  have hX : 0 < X := by
    rcases ht0.lt_or_eq with h | h
    · exact (mul_pos_iff_of_pos_left h).1 h0
    · rw [← h, zero_mul] at h0; exact absurd h0 (lt_irrefl 0)
  have h6 := h5.trans (mul_le_mul hT hXP hX.le (ht0.trans hT))
  rw [← mul_div_assoc, le_div_iff₀ hK, one_mul]
  have e : T * S * (P * c) = T * P * (S * c) := by ring
  have e' : S * K * c = K * (S * c) := by ring
  rw [e, e'] at h6
  exact le_of_mul_le_mul_right h6 (mul_pos hS hc)
lemma cellC_ok {d : CD} (hok : okD d = true) {a b eU eL : ℕ} (h : cellC d a b eU eL = true)
    (hU : exp (-((a : ℝ) / CM)) * CM ≤ eU) (hL : (eL : ℝ) ≤ exp (-((b : ℝ) / CM)) * CM) : CovC d a b := by
  intro w hw h1 h2
  unfold cellC at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h3, h4⟩ := h
  have hT := t_low hok h3 hw h1 h2
  clear hok h3
  generalize posI d b - (negI a (d.L0 + 20) (d.M0 + 20) d.ds + d.tau) = t at *
  have hC := CM_pos
  have hu0 : 0 ≤ w ^ 2 := sq_nonneg w
  generalize w ^ 2 = u at *
  have h4' : ((SSc * 10 ^ 6 * CM ^ 2 + t * (eU * (d.p * CM + d.q * b)) : ℕ) : ℝ)
      ≤ ((t * (d.a0 * CM ^ 2 + d.a1 * a * CM + d.a2 * a * a + d.r * (a * a / CM) * eL) : ℕ) : ℝ) := Nat.cast_le.2 h4
  have hau : (a : ℝ) ≤ u * CM := (div_le_iff₀ hC).1 h1
  have hub : u * CM ≤ b := ((lt_div_iff₀ hC).1 h2).le
  have E1 : exp (-u) * CM ≤ eU :=
    le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg h1)) hC.le) hU
  have E2 : (eL : ℝ) ≤ exp (-u) * CM :=
    hL.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg h2.le)) hC.le)
  have hg : ((a * a / CM : ℕ) : ℝ) ≤ u ^ 2 * CM := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ hC, Nat.cast_mul]
    exact (mul_le_mul hau hau (Nat.cast_nonneg a) (mul_nonneg hu0 hC.le)).trans (le_of_eq (by ring))
  generalize a * a / CM = g at *
  have hX := P_alg (A0 := (d.a0 : ℝ)) (Nat.cast_nonneg (α := ℝ) d.a1) (Nat.cast_nonneg (α := ℝ) d.a2) (Nat.cast_nonneg (α := ℝ) d.p)
    (Nat.cast_nonneg (α := ℝ) d.q) (Nat.cast_nonneg (α := ℝ) d.r) (Nat.cast_nonneg (α := ℝ) a) hC hu0 (exp_pos (-u)).le
    (Nat.cast_nonneg (α := ℝ) eU) (Nat.cast_nonneg (α := ℝ) eL) hau hub E1 E2 hg
  unfold Pol
  refine F_alg (by norm_num) SS_pos (pow_pos hC 2) (Nat.cast_nonneg t) hT hX ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h4'
  rw [mul_sub]
  exact le_sub_iff_add_le.2 h4'

end Hub

#print axioms Hub.cellC_ok
