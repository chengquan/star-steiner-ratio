/-
Maj.lean: proof of `NumMaj` (Table tab:comp, "four majorants") by integer arithmetic in the kernel.
Grid N_{j+1} = N_j + N_j/512 + D/1000; on a cell [a,b] the value of ȳφ at a is compared with a lower
bound of the majorant at b (both functions decrease).  Generated constants: scale 10^12.
-/
import Bounds
import YSer

open Finset
set_option linter.unusedVariables false

namespace Hub

def PM : ℕ := 10 ^ 12
/-- lower bound of `10^12 ∑ w (1-r²)/((1-r)²+r b²)` -/
def gLm (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: l => p.2 * p.1 * (2 * PM - p.1) * PM / (PM * p.1 * p.1 + (PM - p.1) * b * b) + gLm b l

/-- integer form of `cert`, scale `10^12`: D, -A₀, step, pairs (1-r, w) -/
def cI4 : Fin 4 → ℕ × ℕ × ℕ × List (ℕ × ℕ) := ![
  (22400000000, 11631166000, 22400000,
    [(9070481000, 723108000), (12906440000, 8300008000), (18364648000, 4168536000), (26131163000, 4036110000), (37182184000, 4292554000), (52906745000, 2901972000), (75281313000, 5107294000), (107118216000, 2180588000), (152419130000, 5760959000), (216878063000, 2270516000), (308597052000, 5956108000), (439104531000, 3461951000), (624804380000, 7144069000), (889037770000, 7432537000)]),
  (2030000000, 1463975000, 2030000,
    [(4798423000, 6738897000), (92936329000, 1491385000), (249582719000, 520981000), (409005370000, 733531000), (670260318000, 639223000), (950000000000, 982216000)]),
  (5100000000, 2954111000, 5100000,
    [(3815420000, 1470113000), (5922746000, 5487161000), (34391093000, 2152500000), (53385916000, 1447595000), (128643590000, 1899735000), (199695776000, 790206000), (309991370000, 1310541000), (481205219000, 1490804000), (746983578000, 1694088000), (950000000000, 1277533000)]),
  (44800000000, 28265672000, 44800000,
    [(8960000000, 84935000), (22840916000, 10388127000), (31201970000, 14982502000), (42623637000, 1002325000), (58226275000, 14200508000), (108656574000, 13270102000), (148430964000, 1140708000), (202765007000, 12493538000), (276988352000, 2802776000), (378381598000, 12053190000), (516890448000, 6008032000), (706101292000, 14546713000), (950000000000, 15353078000)])]

/-- comparison on the cell `[a,b]` -/
def cellOKm (D A : ℕ) (g a : ℕ) : Bool :=
  Nat.ble A g && Nat.ble ((284 * 10 ^ 17 - 13489875 * a) ^ 2 * D ^ 2) ((g - A) ^ 2 * 10 ^ 14 * (D ^ 2 + 4 * a ^ 2))
def runG (D A s : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, a => a
  | f + 1, a => if cellOKm D A (gLm (a + a / 512 + s) L) a = true then runG D A s L f (a + a / 512 + s) else 0
def runM (m : Fin 4) (f a : ℕ) : ℕ := runG (cI4 m).1 (cI4 m).2.1 (cI4 m).2.2.1 (cI4 m).2.2.2 f a

/-- the majorant is proved for `a ≤ 10^12 N < b`, `N ≤ 2` -/
def Cov (m : Fin 4) (a b : ℕ) : Prop :=
  ∀ N : ℝ, (a : ℝ) / PM ≤ N → N < (b : ℝ) / PM → N ≤ 2 → Fm (cD m) N ≤ mG m N
lemma Cov.trans {m : Fin 4} {a b c : ℕ} (h : Cov m a b) (h' : Cov m b c) : Cov m a c := fun N h1 h2 h3 => by
  rcases lt_or_le N ((b : ℝ) / PM) with h4 | h4
  · exact h N h1 h4 h3
  · exact h' N h4 h2 h3

lemma PM_pos : (0 : ℝ) < PM := by unfold PM; norm_num
/-- the pairs as real numbers -/
noncomputable def conv (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ) / PM, (p.2 : ℝ) / PM)
def GoodI (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, 0 < p.1 ∧ p.1 < PM

lemma poi_anti {z : ℝ} (h0 : 0 < z) (h1 : z < 1) {N b : ℝ} (hN : 0 ≤ N) (h : N ≤ b) : poi z b ≤ poi z N := by
  unfold poi
  have h2 := pow_le_pow_left₀ hN h 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - z)
  have h4 := pow_pos h0 2
  have h5 := mul_nonneg (by linarith : 0 ≤ 1 - z) (sq_nonneg N)
  exact div_le_div_of_nonneg_left (by nlinarith) (by linarith) (by linarith)

lemma gLm_le (b : ℕ) {N : ℝ} (hN : 0 ≤ N) (h : N ≤ (b : ℝ) / PM) : ∀ L : List (ℕ × ℕ), GoodI L →
    (gLm b L : ℝ) ≤ PM * lsum (L.map conv) fun z => poi z N
  | [], _ => by simp [gLm, lsum]
  | p :: l, hg => by
    have ih := gLm_le b hN h l fun q hq => hg q (List.mem_cons_of_mem _ hq)
    obtain ⟨h0, h1⟩ := hg p (List.mem_cons_self _ _)
    have hP := PM_pos
    have z0 : (0 : ℝ) < (p.1 : ℝ) / PM := div_pos (by exact_mod_cast h0) hP
    have h1' : (p.1 : ℝ) < PM := by exact_mod_cast h1
    have z1 : (p.1 : ℝ) / PM < 1 := by rw [div_lt_one hP]; exact h1'
    have h2 := poi_anti z0 z1 hN h
    have t : ((p.2 * p.1 * (2 * PM - p.1) * PM / (PM * p.1 * p.1 + (PM - p.1) * b * b) : ℕ) : ℝ)
        ≤ PM * ((p.2 : ℝ) / PM * poi ((p.1 : ℝ) / PM) N) := by
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) p.2)
      refine Nat.cast_div_le.trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)))
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h1.le, Nat.cast_mul]
        unfold poi
        have a1 : (0 : ℝ) < p.1 := by exact_mod_cast h0
        have a2 : (0 : ℝ) < (PM : ℝ) - p.1 := by linarith
        have a3 : (0 : ℝ) < PM * p.1 * p.1 + ((PM : ℝ) - p.1) * b * b := by positivity
        have a4 : ((p.1 : ℝ) / PM) ^ 2 + (1 - (p.1 : ℝ) / PM) * ((b : ℝ) / PM) ^ 2
            = (PM * p.1 * p.1 + ((PM : ℝ) - p.1) * b * b) / PM ^ 3 := by
          have := hP.ne'; field_simp; ring
        have a5 : 1 - (1 - (p.1 : ℝ) / PM) ^ 2 = p.1 * (2 * PM - p.1) / PM ^ 2 := by
          have := hP.ne'; field_simp; ring
        rw [a4, a5]
        generalize PM * (p.1 : ℝ) * p.1 + ((PM : ℝ) - p.1) * b * b = E at a3
        have := hP.ne'; have := a3.ne'; push_cast; field_simp; ring
      · have := hP.ne'; field_simp
    rw [gLm, List.map_cons, lsum_cons, mul_add]
    push_cast at t ⊢
    exact add_le_add t ih

lemma cI4_cert (m : Fin 4) : (cert m).2.2 = (cI4 m).2.2.2.map conv ∧
    (cert m).2.1 = -((cI4 m).2.1 : ℝ) / PM ∧ cD m = ((cI4 m).1 : ℝ) / PM := by
  unfold cD
  fin_cases m <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cert, cI4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, List.map_cons, List.map_nil, conv, PM] <;> norm_num
lemma cI4_good (m : Fin 4) : GoodI (cI4 m).2.2.2 := by
  unfold GoodI; revert m; decide

lemma cell_ok {m : Fin 4} {a b : ℕ} (h : cellOKm (cI4 m).1 (cI4 m).2.1 (gLm b (cI4 m).2.2.2) a = true) :
    Cov m a b := by
  intro N h1 h2 h3
  have hP := PM_pos
  obtain ⟨c1, c2, c3⟩ := cI4_cert m
  have hN : 0 ≤ N := le_trans (by positivity) h1
  have hg := gLm_le b hN h2.le _ (cI4_good m)
  rw [← c1] at hg
  set g := gLm b (cI4 m).2.2.2
  set A := (cI4 m).2.1
  set D := (cI4 m).1
  unfold cellOKm at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨hA, hq⟩ := h
  have hD : 0 < cD m := Raw.cD_pos m
  have hDr : cD m * PM = D := by rw [c3]; field_simp
  have hk := kap_bd.1
  -- the majorant
  have hG : ((g - A : ℕ) : ℝ) / PM ≤ mG m N := by
    unfold mG; rw [c2, Nat.cast_sub hA, div_le_iff₀ hP, add_mul, div_mul_cancel₀ _ hP.ne']; linarith
  refine le_trans ?_ hG
  have hq' : ((284 * 10 ^ 17 - 13489875 * a : ℕ) : ℝ) ^ 2 * (D : ℝ) ^ 2
      ≤ ((g - A : ℕ) : ℝ) ^ 2 * 10 ^ 14 * ((D : ℝ) ^ 2 + 4 * (a : ℝ) ^ 2) := by exact_mod_cast hq
  set G := ((g - A : ℕ) : ℝ) with hGd
  have hG0 : 0 ≤ G := Nat.cast_nonneg _
  have hY : (284 * 10 ^ 17 : ℝ) - 13489875 * a ≤ ((284 * 10 ^ 17 - 13489875 * a : ℕ) : ℝ) := by
    have : 284 * 10 ^ 17 ≤ (284 * 10 ^ 17 - 13489875 * a) + 13489875 * a := by omega
    have h5 : ((284 * 10 ^ 17 : ℕ) : ℝ) ≤ ((284 * 10 ^ 17 - 13489875 * a : ℕ) : ℝ) + ((13489875 * a : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h5 ⊢; linarith
  set Y := ((284 * 10 ^ 17 - 13489875 * a : ℕ) : ℝ)
  have hY0 : 0 ≤ Y := Nat.cast_nonneg _
  have haN : (a : ℝ) ≤ N * PM := (div_le_iff₀ hP).1 h1
  have hyb0 : 0 ≤ y0 - kap * N := Raw.ybar_nonneg ⟨hN, h3⟩
  have hyb : (y0 - kap * N) * (10 ^ 7 * PM) ≤ Y := by
    refine le_trans ?_ hY
    have h5 : (1.3489875 : ℝ) * (a : ℝ) ≤ kap * (N * PM) := mul_le_mul hk haN (Nat.cast_nonneg _) kap_pos.le
    have h6 : y0 * (10 ^ 7 * PM) = 284 * 10 ^ 17 := by unfold y0 ebar PM; norm_num
    have h7 : (y0 - kap * N) * (10 ^ 7 * PM) = y0 * (10 ^ 7 * PM) - 10 ^ 7 * (kap * (N * PM)) := by ring
    rw [h7, h6]; norm_num at h5 ⊢; linarith
  have hR : 0 < cD m ^ 2 + 4 * N ^ 2 := by positivity
  unfold Fm psi
  rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.2 hR)]
  refine (pow_le_pow_iff_left₀ (mul_nonneg hyb0 hD.le) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow (G / PM), Real.sq_sqrt hR.le]
  have hsc : (0 : ℝ) < (10 ^ 7 * PM * PM) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hsc
  calc ((y0 - kap * N) * cD m) ^ 2 * (10 ^ 7 * PM * PM) ^ 2
      = ((y0 - kap * N) * (10 ^ 7 * PM)) ^ 2 * (cD m * PM) ^ 2 := by ring
    _ ≤ Y ^ 2 * (D : ℝ) ^ 2 := by
        rw [hDr]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hyb0 (by positivity)) hyb 2) (sq_nonneg _)
    _ ≤ G ^ 2 * 10 ^ 14 * ((D : ℝ) ^ 2 + 4 * (a : ℝ) ^ 2) := hq'
    _ ≤ G ^ 2 * 10 ^ 14 * ((cD m * PM) ^ 2 + 4 * (N * PM) ^ 2) := by
        rw [hDr]
        have := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) haN 2
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (G / PM) ^ 2 * (cD m ^ 2 + 4 * N ^ 2) * (10 ^ 7 * PM * PM) ^ 2 := by
        have := hP.ne'; field_simp; ring

lemma run_covG (m : Fin 4) : ∀ (f a c : ℕ), runM m f a = c → 0 < c → Cov m a c
  | 0, a, c, h, _ => by
    intro N h1 h2 _
    have : a = c := h
    rw [this] at h1; exact absurd h2 (not_lt.2 h1)
  | f + 1, a, c, h, hc => by
    unfold runM at h
    rw [runG] at h
    split_ifs at h with h1
    · exact (cell_ok h1).trans (run_covG m f _ c h hc)
    · omega
lemma run_cov {m : Fin 4} {f a c : ℕ} (h : runM m f a = c) (hc : 0 < c) : Cov m a c :=
  run_covG m f a c h hc

lemma r0_0 : runM 0 300 0 = 9125129248 := by decide +kernel
lemma r0_1 : runM 0 300 9125129248 = 25510650617 := by decide +kernel
lemma r0_2 : runM 0 300 25510650617 = 54933281643 := by decide +kernel
lemma r0_3 : runM 0 300 54933281643 = 107765974407 := by decide +kernel
lemma r0_4 : runM 0 300 107765974407 = 202634901080 := by decide +kernel
lemma r0_5 : runM 0 300 202634901080 = 372986113117 := by decide +kernel
lemma r0_6 : runM 0 300 372986113117 = 678876950718 := by decide +kernel
lemma r0_7 : runM 0 300 678876950718 = 1228149265305 := by decide +kernel
lemma r0_8 : runM 0 249 1228149265305 = 2003607645559 := by decide +kernel
lemma cov0 : Cov 0 0 2003607645559 :=
  ((((((((run_cov r0_0 (by norm_num)).trans
    (run_cov r0_1 (by norm_num))).trans
    (run_cov r0_2 (by norm_num))).trans
    (run_cov r0_3 (by norm_num))).trans
    (run_cov r0_4 (by norm_num))).trans
    (run_cov r0_5 (by norm_num))).trans
    (run_cov r0_6 (by norm_num))).trans
    (run_cov r0_7 (by norm_num))).trans
    (run_cov r0_8 (by norm_num))

lemma r1_0 : runM 1 300 0 = 826964644 := by decide +kernel
lemma r1_1 : runM 1 300 826964644 = 2311902182 := by decide +kernel
lemma r1_2 : runM 1 300 2311902182 = 4978327509 := by decide +kernel
lemma r1_3 : runM 1 300 4978327509 = 9766289202 := by decide +kernel
lemma r1_4 : runM 1 300 9766289202 = 18363783725 := by decide +kernel
lemma r1_5 : runM 1 300 18363783725 = 33801858792 := by decide +kernel
lemma r1_6 : runM 1 300 33801858792 = 61523209637 := by decide +kernel
lemma r1_7 : runM 1 300 61523209637 = 111301001797 := by decide +kernel
lemma r1_8 : runM 1 300 111301001797 = 200684401878 := by decide +kernel
lemma r1_9 : runM 1 300 200684401878 = 361185538267 := by decide +kernel
lemma r1_10 : runM 1 300 361185538267 = 649389105825 := by decide +kernel
lemma r1_11 : runM 1 300 649389105825 = 1166901306792 := by decide +kernel
lemma r1_12 : runM 1 276 1166901306792 = 2000224358504 := by decide +kernel
lemma cov1 : Cov 1 0 2000224358504 :=
  ((((((((((((run_cov r1_0 (by norm_num)).trans
    (run_cov r1_1 (by norm_num))).trans
    (run_cov r1_2 (by norm_num))).trans
    (run_cov r1_3 (by norm_num))).trans
    (run_cov r1_4 (by norm_num))).trans
    (run_cov r1_5 (by norm_num))).trans
    (run_cov r1_6 (by norm_num))).trans
    (run_cov r1_7 (by norm_num))).trans
    (run_cov r1_8 (by norm_num))).trans
    (run_cov r1_9 (by norm_num))).trans
    (run_cov r1_10 (by norm_num))).trans
    (run_cov r1_11 (by norm_num))).trans
    (run_cov r1_12 (by norm_num))

lemma r2_0 : runM 2 300 0 = 2077596231 := by decide +kernel
lemma r2_1 : runM 2 300 2077596231 = 5808228054 := by decide +kernel
lemma r2_2 : runM 2 300 5808228054 = 12507130145 := by decide +kernel
lemma r2_3 : runM 2 300 12507130145 = 24536001255 := by decide +kernel
lemma r2_4 : runM 2 300 24536001255 = 46135621318 := by decide +kernel
lemma r2_5 : runM 2 300 46135621318 = 84920938987 := by decide +kernel
lemma r2_6 : runM 2 300 84920938987 = 154565722646 := by decide +kernel
lemma r2_7 : runM 2 300 154565722646 = 279623249117 := by decide +kernel
lemma r2_8 : runM 2 300 279623249117 = 504182564320 := by decide +kernel
lemma r2_9 : runM 2 300 504182564320 = 907412081735 := by decide +kernel
lemma r2_10 : runM 2 300 907412081735 = 1631470415986 := by decide +kernel
lemma r2_11 : runM 2 105 1631470415986 = 2003020468001 := by decide +kernel
lemma cov2 : Cov 2 0 2003020468001 :=
  (((((((((((run_cov r2_0 (by norm_num)).trans
    (run_cov r2_1 (by norm_num))).trans
    (run_cov r2_2 (by norm_num))).trans
    (run_cov r2_3 (by norm_num))).trans
    (run_cov r2_4 (by norm_num))).trans
    (run_cov r2_5 (by norm_num))).trans
    (run_cov r2_6 (by norm_num))).trans
    (run_cov r2_7 (by norm_num))).trans
    (run_cov r2_8 (by norm_num))).trans
    (run_cov r2_9 (by norm_num))).trans
    (run_cov r2_10 (by norm_num))).trans
    (run_cov r2_11 (by norm_num))

lemma r3_0 : runM 3 300 0 = 18250258647 := by decide +kernel
lemma r3_1 : runM 3 300 18250258647 = 51021301714 := by decide +kernel
lemma r3_2 : runM 3 300 51021301714 = 109866564328 := by decide +kernel
lemma r3_3 : runM 3 300 109866564328 = 215531950884 := by decide +kernel
lemma r3_4 : runM 3 300 215531950884 = 405269806071 := by decide +kernel
lemma r3_5 : runM 3 300 405269806071 = 745972233444 := by decide +kernel
lemma r3_6 : runM 3 300 745972233444 = 1357753914581 := by decide +kernel
lemma r3_7 : runM 3 196 1357753914581 = 2000956882381 := by decide +kernel
lemma cov3 : Cov 3 0 2000956882381 :=
  (((((((run_cov r3_0 (by norm_num)).trans
    (run_cov r3_1 (by norm_num))).trans
    (run_cov r3_2 (by norm_num))).trans
    (run_cov r3_3 (by norm_num))).trans
    (run_cov r3_4 (by norm_num))).trans
    (run_cov r3_5 (by norm_num))).trans
    (run_cov r3_6 (by norm_num))).trans
    (run_cov r3_7 (by norm_num))

lemma ends : 2 * PM < 2003607645559 ∧ 2 * PM < 2000224358504 ∧ 2 * PM < 2003020468001 ∧ 2 * PM < 2000956882381 := by decide

theorem numMaj : NumMaj := by
  intro m N hN
  have hP := PM_pos
  obtain ⟨e0, e1, e2, e3⟩ := ends
  have key : ∀ c : ℕ, 2 * PM < c → N < (c : ℝ) / PM := fun c hc => by
    rw [lt_div_iff₀ hP]
    have h1 : (2 : ℝ) * PM < c := by exact_mod_cast hc
    have h2 := mul_le_mul_of_nonneg_right hN.2 hP.le
    linarith
  have h0 : ((0 : ℕ) : ℝ) / PM ≤ N := by rw [Nat.cast_zero, zero_div]; exact hN.1
  fin_cases m
  · exact cov0 N h0 (key _ e0) hN.2
  · exact cov1 N h0 (key _ e1) hN.2
  · exact cov2 N h0 (key _ e2) hN.2
  · exact cov3 N h0 (key _ e3) hN.2

end Hub

#print axioms Hub.numMaj
