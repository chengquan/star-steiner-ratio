/-
CubeC2.lean: eq:C2 of Theorem thm:cube for all `t ≥ 0`:
`1.2733 cosh 2t - E(e^{-t}) e^{t/2} cosh(3t/2) ≥ 0.196 (cosh t - e^{-t²/4})`.
On `[0,1]` 14 cells with chords (the machinery of eq:C5), `t ≥ 1` by hand. The grid is made by cube_data.py and is not trusted.
-/
import NumC5Main

open Finset

namespace Hub.Cube
open Hub.C5

/-- `E(e^{-t}) e^{t/2} cosh(3t/2)` -/
noncomputable def f2 (t : ℝ) : ℝ := EE t * Real.cosh (1.5 * t)
/-- left side minus right side of eq:C2 -/
noncomputable def D2 (t : ℝ) : ℝ :=
  1.2733 * Real.cosh (2 * t) + 0.196 * Real.exp (-(1 / 4 * t ^ 2)) - f2 t - 0.196 * Real.cosh t

lemma f2_eq {t : ℝ} (ht : 0 ≤ t) : f2 t = Es (Real.exp (-t)) * ((Real.exp (2 * t) + Real.exp (-t)) / 2) := by
  unfold f2 EE; rw [abs_of_nonneg ht, Real.cosh_eq, mul_assoc]; congr 1
  have e1 : Real.exp (2 * t) = Real.exp (t / 2) * Real.exp (1.5 * t) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-t) = Real.exp (t / 2) * Real.exp (-(1.5 * t)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

lemma f2_hasSum {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => an n ^ 2 / 2 * (Real.exp ((2 - 2 * n) * t) + Real.exp ((-1 - 2 * n) * t))) (f2 t) := by
  have h := (E_summable (Real.exp_pos (-t)).le (Real.exp_le_one_iff.2 (by linarith))).hasSum.mul_right
    ((Real.exp (2 * t) + Real.exp (-t)) / 2)
  rw [f2_eq ht]
  convert h using 1
  funext n
  have e1 : Real.exp ((2 - 2 * n) * t) = Real.exp (-t) ^ (2 * n) * Real.exp (2 * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp ((-1 - 2 * n) * t) = Real.exp (-t) ^ (2 * n) * Real.exp (-t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]; ring

lemma f2_chord {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    f2 ((1 - θ) * a + θ * b) ≤ (1 - θ) * f2 a + θ * f2 b := by
  have hb := ha.trans hab
  refine hasSum_le (fun n => ?_) (f2_hasSum (add_nonneg (mul_nonneg (sub_nonneg.2 h1) ha) (mul_nonneg h0 hb)))
    (((f2_hasSum ha).mul_left (1 - θ)).add ((f2_hasSum hb).mul_left θ))
  have h2 := exp_chord (2 - 2 * n) a b h0 h1
  have h3 := exp_chord (-1 - 2 * n) a b h0 h1
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (show 0 ≤ an n ^ 2 / 2 by positivity)
  refine h4.trans (le_of_eq ?_); ring

lemma cosh2_low {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * Real.cosh (2 * a) + θ * Real.cosh (2 * b) - (b - a) ^ 2 / 4 * (Real.exp (2 * b) + 1)
      ≤ Real.cosh (2 * ((1 - θ) * a + θ * b)) := by
  have h2 := exp_chord_low' (κ := 2) (by norm_num) hab h0 h1
  have h3 := exp_chord_low (κ := 2) (by norm_num) hab h0 h1
  have h5 : Real.exp (-(2 * a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (b - a) ^ 2 / 4 by positivity)
  simp only [Real.cosh_eq]; linarith

/-- one cell -/
theorem cell2 {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : a ≤ t) (h2 : t ≤ b)
    (hA : 1.2733 * ((b - a) ^ 2 / 4 * (Real.exp (2 * b) + 1)) + 0.196 * ((b ^ 2 - a ^ 2) ^ 2 / 128) ≤ D2 a)
    (hB : 1.2733 * ((b - a) ^ 2 / 4 * (Real.exp (2 * b) + 1)) + 0.196 * ((b ^ 2 - a ^ 2) ^ 2 / 128) ≤ D2 b) : 0 ≤ D2 t := by
  obtain ⟨θ, η, k0, k1, j0, j1, kt, jt, m0, _⟩ := cell_par ha hab h1 h2
  have hz : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab.le 2
  have c1 := cosh2_low ha hab.le k0 k1
  have c2 := f2_chord ha hab.le k0 k1
  have c3 := cosh_chord 1 a b k0 k1
  have c4 := exp_chord_low (κ := 1 / 4) (by norm_num) hz j0 j1
  rw [← kt] at c1 c2 c3; rw [← jt] at c4
  simp only [one_mul] at c3
  have c5 : Real.exp (-(1 / 4 * a ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sq_nonneg a])
  have c6 : Real.exp (-(1 / 4 * b ^ 2)) ≤ Real.exp (-(1 / 4 * a ^ 2)) := Real.exp_le_exp.2 (by linarith)
  have c7 := mul_le_mul_of_nonneg_left c5 (show 0 ≤ (b ^ 2 - a ^ 2) ^ 2 / 128 by positivity)
  have c8 := mul_nonneg m0 (sub_nonneg.2 c6)
  have hA' := mul_le_mul_of_nonneg_left hA (sub_nonneg.2 k1)
  have hB' := mul_le_mul_of_nonneg_left hB k0
  unfold D2 at hA' hB' ⊢
  linarith

/-! ### the checker (unit `10^-20`, `t = m/10^7`) -/

def Nv (m L : ℕ) : ℤ :=
  12733 * 10 ^ 20 * (chL (Xa 20 m) : ℤ) + 3920 * 10 ^ 20 * (eLo (m ^ 2 * 250000) : ℤ)
    - 10000 * (EUp m L * ((10 ^ 40 / eLo (Xa 20 m) + 1 + eHi (Xa 10 m) : ℕ) : ℤ)) - 1960 * 10 ^ 20 * (chU (Xa 10 m) : ℤ)
def pt2 (x : ℕ × ℕ) : Bool :=
  (decide (x.1 = 0) || (decide (0 < eLo (Xa 20 x.1)) && decide (eHi (x.2 * 10 ^ 14) + eHi (Xa 20 x.1) ≤ 10 ^ 20)))
  && decide (0 < eLo (Xa 20 x.1)) && decide (0 < eLo (Xa 10 x.1))
def loss2 (p q : ℕ) : ℤ :=
  6366500000 * ((q : ℤ) - p) ^ 2 * ((10 ^ 40 / eLo (Xa 20 q) + 1 + 10 ^ 20 : ℕ) : ℤ)
    + 30625000000000 * ((q : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2
def cel2 (x y : ℕ × ℕ) : Bool :=
  decide (x.1 < y.1) && pt2 x && pt2 y && decide (loss2 x.1 y.1 ≤ Nv x.1 x.2) && decide (loss2 x.1 y.1 ≤ Nv y.1 y.2)
def cels : List (ℕ × ℕ) → Bool
  | x :: y :: l => cel2 x y && cels (y :: l)
  | _ => true

/-- grid points and hints `≥ -10^6 log(1 - e^{-2t})` -/
def grid2 : List (ℕ × ℕ) := [(83145, 4104911), (154459, 3492671), (225259, 3122384), (295550, 2857765), (382312, 2608944),
  (505914, 2340992), (694503, 2042644), (1001708, 1706231), (1495418, 1352850), (2270927, 1007763), (3530430, 680374),
  (5414444, 413421), (7980434, 226510), (10000000, 145414)]

set_option maxRecDepth 100000 in
lemma grid2_ok : cels ((0, 0) :: grid2) = true := by decide +kernel

/-! ### soundness -/

lemma pt2_sound {x : ℕ × ℕ} (h : pt2 x = true) : (Nv x.1 x.2 : ℝ) ≤ 2 * 10 ^ 44 * D2 (tm x.1) := by
  obtain ⟨m, L⟩ := x
  simp only [pt2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨h0, h20⟩, h10⟩ := h
  have ht0 : 0 ≤ tm m := by unfold tm; positivity
  have x20 : ((Xa 20 m : ℕ) : ℝ) / 10 ^ 20 = 2 * tm m := by rw [Xa_eq]; norm_num
  have x10 : ((Xa 10 m : ℕ) : ℝ) / 10 ^ 20 = tm m := by rw [Xa_eq]; norm_num
  have xq : ((m ^ 2 * 250000 : ℕ) : ℝ) / 10 ^ 20 = 1 / 4 * tm m ^ 2 := by unfold tm; push_cast; ring
  have hE : 10 ^ 20 * Es (Real.exp (-tm m)) ≤ (EUp m L : ℝ) := by
    unfold EUp
    split_ifs with hm
    · have : tm m = 0 := by unfold tm; rw [hm]; simp
      rw [this, neg_zero, Real.exp_zero, Es_one]; exact cU_ge
    · rcases h0 with h0 | ⟨h0, hL⟩
      · exact absurd h0 hm
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have htp : 0 < tm m := by unfold tm; positivity
      have hs : Real.exp (-tm m) ^ 2 = Real.exp (-(2 * tm m)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hs1 : Real.exp (-tm m) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      have q1 := eLo_le (Xa 20 m); have q2 := eHi_ge (Xa 20 m)
      rw [x20] at q1 q2
      refine EUz_ge (Real.exp_pos _) hs1 h0 (by rwa [hs]) (by rwa [hs]) ?_
      rw [hs]; exact hint_log q2 hL
  have hF : 10 ^ 20 * (Real.exp (2 * tm m) + Real.exp (-tm m))
      ≤ ((10 ^ 40 / eLo (Xa 20 m) + 1 + eHi (Xa 10 m) : ℕ) : ℝ) := by
    have q1 := expU h20; have q2 := eHi_ge (Xa 10 m)
    rw [x20] at q1; rw [x10] at q2
    rw [Nat.cast_add]; linarith
  have r1 := chL_le (X := Xa 20 m); rw [x20] at r1
  have r2 := chU_ge h10; rw [x10] at r2
  have r3 := eLo_le (m ^ 2 * 250000); rw [xq] at r3
  have r5 := mul_le_mul hE hF (by positivity) ((mul_nonneg (by positivity) Es_nonneg).trans hE)
  unfold Nv
  rw [Int.cast_sub, Int.cast_sub, Int.cast_add, Int.cast_mul 10000, Int.cast_mul (EUp m L), Int.cast_natCast]
  unfold D2; rw [f2_eq ht0]
  generalize ((10 ^ 40 / eLo (Xa 20 m) + 1 + eHi (Xa 10 m) : ℕ) : ℝ) = FF at *
  push_cast
  generalize Es (Real.exp (-tm m)) = e at *
  generalize Real.exp (2 * tm m) + Real.exp (-tm m) = f at *
  generalize Real.cosh (2 * tm m) = c1 at *
  generalize Real.cosh (tm m) = c2 at *
  generalize Real.exp (-(1 / 4 * tm m ^ 2)) = c3 at *
  linarith

lemma cel2_sound {x y : ℕ × ℕ} (h : cel2 x y = true) {t : ℝ} (h1 : tm x.1 ≤ t) (h2 : t ≤ tm y.1) : 0 ≤ D2 t := by
  simp only [cel2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, px'⟩, py'⟩, hA⟩, hB⟩ := h
  have hm' : (x.1 : ℝ) < y.1 := by exact_mod_cast hm
  have h20 : 0 < eLo (Xa 20 y.1) := by
    simp only [pt2, Bool.and_eq_true, decide_eq_true_eq] at py'; exact py'.1.2
  have x20 : ((Xa 20 y.1 : ℕ) : ℝ) / 10 ^ 20 = 2 * tm y.1 := by rw [Xa_eq]; norm_num
  have q1 := expU h20; rw [x20] at q1
  have hl : 2 * 10 ^ 44 * (1.2733 * ((tm y.1 - tm x.1) ^ 2 / 4 * (Real.exp (2 * tm y.1) + 1))
      + 0.196 * ((tm y.1 ^ 2 - tm x.1 ^ 2) ^ 2 / 128)) ≤ (loss2 x.1 y.1 : ℝ) := by
    unfold loss2
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add]
    generalize ((10 ^ 40 / eLo (Xa 20 y.1) + 1 : ℕ) : ℝ) = A at *
    have h3 : 10 ^ 20 * (Real.exp (2 * tm y.1) + 1) ≤ A + 10 ^ 20 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 6366500000 * ((y.1 : ℝ) - x.1) ^ 2 by positivity)
    generalize Real.exp (2 * tm y.1) + 1 = B at *
    unfold tm; push_cast; linarith
  have hA' : (loss2 x.1 y.1 : ℝ) ≤ Nv x.1 x.2 := Int.cast_le.2 hA
  have hB' : (loss2 x.1 y.1 : ℝ) ≤ Nv y.1 y.2 := Int.cast_le.2 hB
  have S0 : (0 : ℝ) < 2 * 10 ^ 44 := by positivity
  exact cell2 (by unfold tm; positivity) (by unfold tm; gcongr) h1 h2
    (le_of_mul_le_mul_left (hl.trans (hA'.trans (pt2_sound px'))) S0)
    (le_of_mul_le_mul_left (hl.trans (hB'.trans (pt2_sound py'))) S0)

lemma cels_sound : ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ), cels (x :: l) = true → ∀ t : ℝ, tm x.1 ≤ t →
    t < tm ((x :: l).getLast (List.cons_ne_nil _ _)).1 → 0 ≤ D2 t := by
  intro l
  induction l with
  | nil => intro x _ t h1 h2; simp only [List.getLast_singleton] at h2; linarith
  | cons y l ih =>
    intro x h t h1 h2
    rw [cels, Bool.and_eq_true] at h
    rcases le_or_lt t (tm y.1) with h3 | h3
    · exact cel2_sound h.1 h1 h3
    · refine ih y h.2 t h3.le ?_
      rwa [List.getLast_cons (List.cons_ne_nil y l)] at h2

lemma D2_small {t : ℝ} (ht : 0 ≤ t) (h : t < 1) : 0 ≤ D2 t := by
  refine cels_sound grid2 (0, 0) grid2_ok t (by simpa [tm] using ht) (h.trans_le ?_)
  rw [show (((0, 0) :: grid2).getLast (List.cons_ne_nil _ _)).1 = 10000000 by decide]; unfold tm; norm_num

lemma D2_large {t : ℝ} (ht : 1 ≤ t) : 0 ≤ D2 t := by
  have ht0 : 0 ≤ t := by linarith
  have h27 : 2.718 ≤ Real.exp t := by
    have := Real.exp_le_exp.2 ht; linarith [Real.exp_one_gt_d9]
  have hB : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have hi : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hE := Es_tail (Real.exp_pos (-t)).le (Real.exp_le_one_iff.2 (by linarith))
  have hc := cc_lt
  have hE0 : 0 ≤ Es (Real.exp (-t)) := Es_nonneg
  have h3 := Real.exp_pos (-(1 / 4 * t ^ 2))
  have h4 := Real.exp_pos (-(2 * t))
  have h5 := Real.exp_pos (-t)
  unfold D2; rw [f2_eq ht0, Real.cosh_eq, Real.cosh_eq, hB]
  set e := Real.exp t with he
  set d := Real.exp (-t) with hd
  have hd1 : d ≤ 0.368 := by nlinarith
  have hd2 : d ≤ 0.05 * (e * e) := by nlinarith
  have hE1 : Es d ≤ 1.0371 := by nlinarith [mul_nonneg h5.le h5.le]
  have hf : Es d * ((e * e + d) / 2) ≤ 1.0371 * (1.05 * (e * e) / 2) :=
    mul_le_mul hE1 (by linarith) (by positivity) (by norm_num)
  have h6 : 2.718 * e ≤ e * e := mul_le_mul_of_nonneg_right h27 (by linarith)
  linarith

/-- **eq:C2** for all `t ≥ 0` (paper: by computer for `t ≤ 6`) -/
theorem numC2 {t : ℝ} (ht : 0 ≤ t) :
    0.196 * (Real.cosh t - Real.exp (-(1 / 4 * t ^ 2))) ≤ 1.2733 * Real.cosh (2 * t) - EE t * Real.cosh (1.5 * t) := by
  have h : 0 ≤ D2 t := by
    rcases lt_or_le t 1 with h | h
    · exact D2_small ht h
    · exact D2_large h
  unfold D2 f2 at h; linarith

end Hub.Cube

#print axioms Hub.Cube.numC2
