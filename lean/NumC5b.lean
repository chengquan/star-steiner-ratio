/-
NumC5b.lean: soundness of the checker of NumC5.lean: `cells_sound`.
-/
import NumC5

open Finset
set_option linter.unusedVariables false

namespace Hub.C5

/-- the real number of a grid point -/
noncomputable def tm (m : ℕ) : ℝ := (m : ℝ) / 10 ^ 7
lemma Xa_eq (k m : ℕ) : ((Xa k m : ℕ) : ℝ) / 10 ^ 20 = (k : ℝ) / 10 * tm m := by unfold Xa tm; push_cast; field_simp; ring
lemma Xg_eq (c : ℕ × ℤ × ℤ) (m : ℕ) : ((Xg c.1 m : ℕ) : ℝ) / 10 ^ 20 = gmj c * tm m ^ 2 := by
  unfold Xg tm gmj; push_cast; field_simp; ring

lemma mu_eq (s1 s2 : Bool) (c : ℕ × ℤ × ℤ) :
    ((sg s1 * c.2.1 + sg s2 * c.2.2 : ℤ) : ℝ) = 10 ^ 7 * (sg s1 * la1 c + sg s2 * la2 c) := by
  unfold la1 la2; push_cast; field_simp

lemma gL_le (s1 s2 : Bool) (m : ℕ) (l : List (ℕ × ℤ × ℤ)) : (gL s1 s2 m l : ℝ) ≤ 10 ^ 27 * Gf s1 s2 l (tm m ^ 2) := by
  induction l with
  | nil => simp [gL, Gf]
  | cons c l ih =>
    have h1 := eLo_le (Xg c.1 m); have h2 := eHi_ge (Xg c.1 m)
    rw [Xg_eq] at h1 h2
    have hm := mu_eq s1 s2 c
    simp only [Gf, List.map_cons, List.sum_cons, gL] at ih ⊢
    rw [Int.cast_add]
    split_ifs with h
    · have h' : (0 : ℝ) ≤ ((sg s1 * c.2.1 + sg s2 * c.2.2 : ℤ) : ℝ) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h1 h'
      rw [Int.cast_mul, Int.cast_natCast]; rw [hm] at this ⊢; linarith
    · have h' : ((sg s1 * c.2.1 + sg s2 * c.2.2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      have := mul_le_mul_of_nonpos_left h2 h'
      rw [Int.cast_mul, Int.cast_natCast]; rw [hm] at this ⊢; linarith

lemma gU_ge (s1 s2 : Bool) (m : ℕ) (l : List (ℕ × ℤ × ℤ)) : 10 ^ 27 * Gf s1 s2 l (tm m ^ 2) ≤ (gU s1 s2 m l : ℝ) := by
  induction l with
  | nil => simp [gU, Gf]
  | cons c l ih =>
    have h1 := eLo_le (Xg c.1 m); have h2 := eHi_ge (Xg c.1 m)
    rw [Xg_eq] at h1 h2
    have hm := mu_eq s1 s2 c
    simp only [Gf, List.map_cons, List.sum_cons, gU] at ih ⊢
    rw [Int.cast_add]
    split_ifs with h
    · have h' : (0 : ℝ) ≤ ((sg s1 * c.2.1 + sg s2 * c.2.2 : ℤ) : ℝ) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h2 h'
      rw [Int.cast_mul, Int.cast_natCast]; rw [hm] at this ⊢; linarith
    · have h' : ((sg s1 * c.2.1 + sg s2 * c.2.2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      have := mul_le_mul_of_nonpos_left h1 h'
      rw [Int.cast_mul, Int.cast_natCast]; rw [hm] at this ⊢; linarith

lemma gM_ge (m : ℕ) (l : List (ℕ × ℤ × ℤ)) : 10 ^ 33 * Mg l (tm m ^ 2) ≤ (gM m l : ℝ) := by
  induction l with
  | nil => simp [gM, Mg]
  | cons c l ih =>
    have h2 := eHi_ge (Xg c.1 m)
    rw [Xg_eq] at h2
    simp only [Mg, List.map_cons, List.sum_cons, gM] at ih ⊢
    push_cast
    have e1 : |la1 c| = |(c.2.1 : ℝ)| / 10 ^ 7 := by unfold la1; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7)]
    have e2 : |la2 c| = |(c.2.2 : ℝ)| / 10 ^ 7 := by unfold la2; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 7)]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (|(c.2.1 : ℝ)| + |(c.2.2 : ℝ)|) * (c.1 : ℝ) ^ 2 by positivity)
    have e3 : (10 : ℝ) ^ 33 * ((|la1 c| + |la2 c|) * gmj c ^ 2 * Real.exp (-(gmj c * tm m ^ 2)))
        = (|(c.2.1 : ℝ)| + |(c.2.2 : ℝ)|) * (c.1 : ℝ) ^ 2 * (10 ^ 20 * Real.exp (-(gmj c * tm m ^ 2))) := by
      rw [e1, e2]; generalize Real.exp (-(gmj c * tm m ^ 2)) = Y; unfold gmj; ring
    rw [mul_add, e3]
    have n1 : ((c.2.1.natAbs : ℕ) : ℝ) = |(c.2.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have n2 : ((c.2.2.natAbs : ℕ) : ℝ) = |(c.2.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    linarith

lemma Es_nonneg {s : ℝ} : 0 ≤ Es s := tsum_nonneg fun n => by rw [pow_mul]; positivity

structure PtS (s1 s2 : Bool) (p : Pt) : Prop where
  t : (p.t : ℝ) ≤ 10 ^ 20 * Tf s1 s2 (tm p.m)
  gl : (p.gl : ℝ) ≤ 10 ^ 20 * Gf s1 s2 certL (tm p.m ^ 2)
  gu : 10 ^ 20 * Gf s1 s2 certL (tm p.m ^ 2) ≤ (p.gu : ℝ)
  M : 10 ^ 20 * Mg certL (tm p.m ^ 2) ≤ (p.M : ℝ)
  c : 10 ^ 20 * (Real.exp (2.9 * tm p.m) + 1) ≤ (p.c : ℝ)

lemma hint_log {L u : ℕ} {z : ℝ} (hu : 10 ^ 20 * z ≤ (u : ℝ)) (h : eHi (L * 10 ^ 14) + u ≤ 10 ^ 20) :
    -Real.log (1 - z) ≤ (L : ℝ) / 10 ^ 6 := by
  have q3 := eHi_ge (L * 10 ^ 14)
  have xL : ((L * 10 ^ 14 : ℕ) : ℝ) / 10 ^ 20 = (L : ℝ) / 10 ^ 6 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
  rw [xL] at q3
  have hL' : ((eHi (L * 10 ^ 14) + u : ℕ) : ℝ) ≤ ((10 ^ 20 : ℕ) : ℝ) := Nat.cast_le.2 h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hL'
  generalize (eHi (L * 10 ^ 14) : ℝ) = A at *
  have q4 : Real.exp (-((L : ℝ) / 10 ^ 6)) ≤ 1 - z := by linarith
  have := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) q4)).2 q4
  linarith

theorem pt_sound {s1 s2 : Bool} {p : Pt} (h : ptOK s1 s2 p = true) : PtS s1 s2 p := by
  simp only [ptOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h29⟩, h19⟩, h9⟩, hT⟩, hgl⟩, hgu⟩, hM⟩, hc⟩ := h
  have ht0 : 0 ≤ tm p.m := by unfold tm; positivity
  have x29 : ((Xa 29 p.m : ℕ) : ℝ) / 10 ^ 20 = 2.9 * tm p.m := by rw [Xa_eq]; norm_num
  have x19 : ((Xa 19 p.m : ℕ) : ℝ) / 10 ^ 20 = 1.9 * tm p.m := by rw [Xa_eq]; norm_num
  have x9 : ((Xa 9 p.m : ℕ) : ℝ) / 10 ^ 20 = 0.9 * tm p.m := by rw [Xa_eq]; norm_num
  have x20 : ((Xa 20 p.m : ℕ) : ℝ) / 10 ^ 20 = 2 * tm p.m := by rw [Xa_eq]; norm_num
  have hE : 10 ^ 20 * Es (Real.exp (-tm p.m)) ≤ (EUp p.m p.L : ℝ) := by
    unfold EUp
    split_ifs with hm
    · have : tm p.m = 0 := by unfold tm; rw [hm]; simp
      rw [this, neg_zero, Real.exp_zero, Es_one]; exact cU_ge
    · rcases h0 with h0 | ⟨h0, hL⟩
      · exact absurd h0 hm
      have hm' : (0 : ℝ) < p.m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have htp : 0 < tm p.m := by unfold tm; positivity
      have hs : Real.exp (-tm p.m) ^ 2 = Real.exp (-(2 * tm p.m)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hs1 : Real.exp (-tm p.m) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      have q1 := eLo_le (Xa 20 p.m); have q2 := eHi_ge (Xa 20 p.m)
      rw [x20] at q1 q2
      refine EUz_ge (Real.exp_pos _) hs1 h0 (by rwa [hs]) (by rwa [hs]) ?_
      rw [hs]; exact hint_log q2 hL
  have hF : 10 ^ 20 * (Real.exp (2.9 * tm p.m) + Real.exp (-(1.9 * tm p.m)))
      ≤ (fU p.m : ℝ) := by
    have q1 := expU h29; have q2 := eHi_ge (Xa 19 p.m)
    rw [x29] at q1; rw [x19] at q2
    unfold fU; rw [Nat.cast_add]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have r1 := chL_le (X := Xa 29 p.m); rw [x29] at r1
    have r2 := scI_le s1 (chL_le (X := Xa 19 p.m)) (chU_ge h19); rw [x19] at r2
    have r3 := scI_le s2 (chL_le (X := Xa 9 p.m)) (chU_ge h9); rw [x9] at r3
    have r4 : (cLi : ℝ) * chL (Xa 29 p.m) ≤ 10 ^ 20 * cc * (10 ^ 20 * (2 * Real.cosh (2.9 * tm p.m))) :=
      mul_le_mul cL_le r1 (Nat.cast_nonneg _) (by have := cc_pos; positivity)
    have r5 := mul_le_mul hE hF (by positivity) ((mul_nonneg (by positivity) Es_nonneg).trans hE)
    have hT' : ((2 * p.t * 10 ^ 20 * 40000000 : ℤ) : ℝ) ≤ _ := Int.cast_le.2 hT
    push_cast at hT'
    unfold Tf lam; rw [ff_eq ht0]
    generalize Es (Real.exp (-tm p.m)) = e at *
    generalize Real.exp (2.9 * tm p.m) + Real.exp (-(1.9 * tm p.m)) = f at *
    generalize Real.cosh (2.9 * tm p.m) = c1 at *
    generalize Real.cosh (1.9 * tm p.m) = c2 at *
    generalize Real.cosh (0.9 * tm p.m) = c3 at *
    have : (8 : ℝ) * 10 ^ 27 * p.t ≤ 8 * 10 ^ 27 * (10 ^ 20 * (cc * c1 - e * (f / 2) - sg s1 * (0.2989043 * c2) - sg s2 * (1 / 4 * c3))) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have := gL_le s1 s2 p.m certL
    have h' : ((p.gl * 10 ^ 7 : ℤ) : ℝ) ≤ _ := Int.cast_le.2 hgl
    push_cast at h'; linarith
  · have := gU_ge s1 s2 p.m certL
    have h' : _ ≤ ((p.gu * 10 ^ 7 : ℤ) : ℝ) := Int.cast_le.2 hgu
    push_cast at h'; linarith
  · have := gM_ge p.m certL
    have h' : _ ≤ ((p.M * 10 ^ 13 : ℕ) : ℝ) := Nat.cast_le.2 hM
    push_cast at h'; linarith
  · have q1 := expU h29; rw [x29] at q1
    have h' : _ ≤ (p.c : ℝ) := Nat.cast_le.2 hc
    rw [Nat.cast_add] at h'; push_cast at h' q1; linarith

/-- the value `Tf + Gf - 0.1 min(t²,0.01) + ε₀` -/
noncomputable def Vf (s1 s2 : Bool) (t : ℝ) : ℝ := Tf s1 s2 t + Gf s1 s2 certL (t ^ 2) - 0.1 * min (t ^ 2) 0.01 + eps0

lemma fl_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℤ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

theorem cell_sound {s1 s2 : Bool} {p q : Pt} (hp : PtS s1 s2 p) (hq : PtS s1 s2 q) (h : cellOK p q = true)
    {t : ℝ} (h1 : tm p.m ≤ t) (h2 : t ≤ tm q.m) : 0 ≤ Vf s1 s2 t := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hA⟩, hB⟩ := h
  have hm' : (p.m : ℝ) < q.m := by exact_mod_cast hm
  have ha0 : 0 ≤ tm p.m := by unfold tm; positivity
  have hab : tm p.m < tm q.m := by unfold tm; gcongr
  -- the allowance as a linear function of t²
  obtain ⟨q0, q1, hQ, hQa, hQb⟩ : ∃ q0 q1 : ℝ, (∀ t : ℝ, 0.1 * min (t ^ 2) 0.01 ≤ q0 + q1 * t ^ 2) ∧
      ((Qq q.m p.m : ℤ) : ℝ) = 10 ^ 20 * (q0 + q1 * tm p.m ^ 2) ∧ ((Qq q.m q.m : ℤ) : ℝ) = 10 ^ 20 * (q0 + q1 * tm q.m ^ 2) := by
    unfold Qq; split_ifs with hb
    · refine ⟨0, 0.1, fun t => ?_, ?_, ?_⟩
      · have := min_le_left (t ^ 2) 0.01; linarith
      · unfold tm; push_cast; ring
      · unfold tm; push_cast; ring
    · refine ⟨0.001, 0, fun t => ?_, ?_, ?_⟩
      · have := min_le_right (t ^ 2) (0.01 : ℝ); linarith
      · push_cast; norm_num
      · push_cast; norm_num
  have hd0 : (0 : ℝ) ≤ dd p q := by exact_mod_cast le_max_left _ _
  have hd1 : (q.gu : ℝ) - Qq q.m q.m - (p.gl - Qq q.m p.m) ≤ dd p q := by exact_mod_cast le_max_right _ _
  have l1 := fl_ge ((p.M : ℤ) * ((q.m : ℤ) ^ 2 - (p.m : ℤ) ^ 2) ^ 2) (8 * 10 ^ 28) (by norm_num)
  have l2 := fl_ge (3 * (q.c : ℤ) * ((q.m : ℤ) - p.m) ^ 2) (4 * 10 ^ 14) (by norm_num)
  have l3 := fl_ge (dd p q * ((q.m : ℤ) - p.m)) (4 * ((p.m : ℤ) + q.m)) (by omega)
  have k1 : 10 ^ 20 * (3 / 4 * (tm q.m - tm p.m) ^ 2 * (Real.exp (2.9 * tm q.m) + 1))
      ≤ ((3 * (q.c : ℤ) * ((q.m : ℤ) - p.m) ^ 2 : ℤ) : ℝ) / ((4 * 10 ^ 14 : ℤ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hq.c (show 0 ≤ 3 / 4 * (tm q.m - tm p.m) ^ 2 by positivity)
    refine (le_of_eq (by ring)).trans (this.trans (le_of_eq ?_))
    unfold tm; push_cast; ring
  have k2 : 10 ^ 20 * ((tm q.m ^ 2 - tm p.m ^ 2) ^ 2 / 8 * Mg certL (tm p.m ^ 2))
      ≤ (((p.M : ℤ) * ((q.m : ℤ) ^ 2 - (p.m : ℤ) ^ 2) ^ 2 : ℤ) : ℝ) / ((8 * 10 ^ 28 : ℤ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hp.M (show 0 ≤ (tm q.m ^ 2 - tm p.m ^ 2) ^ 2 / 8 by positivity)
    refine (le_of_eq (by ring)).trans (this.trans (le_of_eq ?_))
    unfold tm; push_cast; ring
  have k3 : 10 ^ 20 * ((dd p q : ℝ) / 10 ^ 20 * ((tm q.m - tm p.m) / (4 * (tm p.m + tm q.m))))
      = ((dd p q * ((q.m : ℤ) - p.m) : ℤ) : ℝ) / ((4 * ((p.m : ℤ) + q.m) : ℤ) : ℝ) := by
    have hs : (0 : ℝ) < p.m + q.m := by have : (0 : ℝ) ≤ p.m := Nat.cast_nonneg _
                                        linarith
    have e : (tm q.m - tm p.m) / (4 * (tm p.m + tm q.m)) = ((q.m : ℝ) - p.m) / (4 * (p.m + q.m)) := by
      unfold tm; field_simp
    rw [e]; push_cast; field_simp; ring
  have hA' : ((loss p q : ℤ) : ℝ) ≤ _ := Int.cast_le.2 hA
  have hB' : ((loss p q : ℤ) : ℝ) ≤ _ := Int.cast_le.2 hB
  unfold loss at hA' hB'
  rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add] at hA' hB'
  simp only [Int.cast_add (p.t + p.gl - Qq q.m p.m), Int.cast_add (q.t + q.gl - Qq q.m q.m), Int.cast_sub, Int.cast_add p.t,
    Int.cast_add q.t, Int.cast_one] at hA' hB'
  push_cast at l1 l2 l3 k1 k2 k3 hA' hB'
  have T1 := hp.t; have T2 := hp.gl; have T3 := hq.t; have T4 := hq.gl; have T5 := hq.gu
  have he : (10 : ℝ) ^ 20 * eps0 = 15 * 10 ^ 11 := by unfold eps0; norm_num
  have S0 : (0 : ℝ) < 10 ^ 20 := by positivity
  have key := cell_nonneg s1 s2 certL (t := t) (q0 := q0) (q1 := q1) (d := (dd p q : ℝ) / 10 ^ 20) (ε := eps0) ha0 hab h1 h2
    (by positivity)
    (by rw [le_div_iff₀ S0]; rw [hQa, hQb] at hd1; linarith)
    (by refine le_of_mul_le_mul_left ?_ S0; linarith)
    (by refine le_of_mul_le_mul_left ?_ S0; linarith)
  have := hQ t
  unfold Vf; linarith

theorem cells_sound {s1 s2 : Bool} : ∀ (l : List Pt) (p q : Pt), (∀ x ∈ p :: q :: l, ptOK s1 s2 x = true) →
    cells (p :: q :: l) = true → ∀ t : ℝ, tm p.m ≤ t → t ≤ tm ((q :: l).getLast (List.cons_ne_nil _ _)).m → 0 ≤ Vf s1 s2 t := by
  intro l
  induction l with
  | nil =>
    intro p q hp hc t h1 h2
    simp only [cells, Bool.and_eq_true] at hc
    exact cell_sound (pt_sound (hp p (by simp))) (pt_sound (hp q (by simp))) hc.1 h1 h2
  | cons r l ih =>
    intro p q hp hc t h1 h2
    rw [cells, Bool.and_eq_true] at hc
    rcases le_or_lt t (tm q.m) with h | h
    · exact cell_sound (pt_sound (hp p (by simp))) (pt_sound (hp q (by simp))) hc.1 h1 h
    · refine ih q r (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc.2 t h.le ?_
      rwa [List.getLast_cons (List.cons_ne_nil r l)] at h2

end Hub.C5

#print axioms Hub.C5.cells_sound
