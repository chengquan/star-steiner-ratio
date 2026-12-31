/-
VNum.lean: integer evaluation of the bound `V_int` for `6 ≤ k ≤ 60`; the table `vL` holds `20 V_k` rounded up.
-/
import VLow

open Finset MeasureTheory Real
set_option linter.unusedVariables false

namespace Hub

/-! ### evaluation with integers, `T = 10 t` -/
def gN (T : ℕ) : ℕ := T * T + 100
def MN : ℕ → ℕ → ℕ
  | 0, T => gN T * gN T * gN (T + 20)
  | m + 1, T => gN T * gN T * MN m (T + 20)
def MD : ℕ → ℕ → ℕ
  | 0, _ => 1000000
  | m + 1, T => gN (T + 30) * gN (T + 30) * MD m (T + 20)
def SD : ℕ → ℕ → ℕ
  | 0, T => gN T * gN (T + 20)
  | m + 1, T => gN T * gN (T + 30) * SD m (T + 20)
def SN : ℕ → ℕ → ℕ
  | 0, T => 200 * gN (T + 20) + 100 * gN T
  | m + 1, T => 200 * (gN (T + 30) - gN T) * SD m (T + 20) + SN m (T + 20) * (gN T * gN (T + 30))
def akQ (x : ℚ) : ℚ :=
  3 / 2 / (x * (x + 3 / 2)) + 3 / 2 / ((x + 1) * (x + 1 + 3 / 2)) + 3 / 2 / ((x + 2) * (x + 2 + 3 / 2))
lemma gN_pos (T : ℕ) : 0 < gN T := by unfold gN; positivity
lemma gN_cast (T : ℕ) : ((gN T : ℕ) : ℝ) = 100 * gR ((T : ℝ) / 10) 1 := by unfold gN gR; push_cast; ring
lemma gR_N (T j : ℕ) : gR ((T : ℝ) / 10 + j) 1 = ((gN (T + 10 * j) : ℕ) : ℝ) / 100 := by
  unfold gN gR; push_cast; ring
lemma gR_N0 (T : ℕ) : gR ((T : ℝ) / 10) 1 = ((gN T : ℕ) : ℝ) / 100 := by unfold gN gR; push_cast; ring
lemma gR_N2 (T : ℕ) : gR ((T : ℝ) / 10 + 2) 1 = ((gN (T + 20) : ℕ) : ℝ) / 100 := gR_N T 2
lemma gR_N3 (T : ℕ) : gR ((T : ℝ) / 10 + 3) 1 = ((gN (T + 30) : ℕ) : ℝ) / 100 := gR_N T 3
lemma T20 (T : ℕ) : (T : ℝ) / 10 + 2 = ((T + 20 : ℕ) : ℝ) / 10 := by push_cast; ring
lemma MN_z (T : ℕ) : MN 0 T = gN T * gN T * gN (T + 20) := rfl
lemma MN_s (m T : ℕ) : MN (m + 1) T = gN T * gN T * MN m (T + 20) := rfl
lemma MD_z (T : ℕ) : MD 0 T = 1000000 := rfl
lemma MD_s (m T : ℕ) : MD (m + 1) T = gN (T + 30) * gN (T + 30) * MD m (T + 20) := rfl
lemma SD_z (T : ℕ) : SD 0 T = gN T * gN (T + 20) := rfl
lemma SD_s (m T : ℕ) : SD (m + 1) T = gN T * gN (T + 30) * SD m (T + 20) := rfl
lemma SN_z (T : ℕ) : SN 0 T = 200 * gN (T + 20) + 100 * gN T := rfl
lemma SN_s (m T : ℕ) : SN (m + 1) T
    = 200 * (gN (T + 30) - gN T) * SD m (T + 20) + SN m (T + 20) * (gN T * gN (T + 30)) := rfl
lemma MR_z (t u : ℝ) : MR 0 t u = gR t u ^ 2 * gR (t + 2) u := rfl
lemma SR_z (t : ℝ) : SR 0 t = 2 / gR t 1 + 1 / gR (t + 2) 1 := rfl
lemma MD_pos : ∀ m T, 0 < MD m T
  | 0, T => by rw [MD_z]; norm_num
  | m + 1, T => by
    rw [MD_s]; exact Nat.mul_pos (Nat.mul_pos (gN_pos _) (gN_pos _)) (MD_pos m (T + 20))
lemma SD_pos : ∀ m T, 0 < SD m T
  | 0, T => by rw [SD_z]; exact Nat.mul_pos (gN_pos _) (gN_pos _)
  | m + 1, T => by
    rw [SD_s]; exact Nat.mul_pos (Nat.mul_pos (gN_pos _) (gN_pos _)) (SD_pos m (T + 20))
lemma al1 (u v A B : ℝ) (hv : v ≠ 0) (hB : B ≠ 0) :
    (u / 100 / (v / 100)) ^ 2 * (A / B) = u * u * A / (v * v * B) := by field_simp; ring
lemma al2 (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    2 / (u / 100) + 1 / (v / 100) = (200 * v + 100 * u) / (u * v) := by 
    rw [div_div_eq_mul_div, div_div_eq_mul_div, div_add_div _ _ hu hv]; ring
lemma al3 (u v A B : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (hB : B ≠ 0) :
    2 / (u / 100) - 2 / (v / 100) + A / B = (200 * (v - u) * B + A * (u * v)) / (u * v * B) := by 
    rw [div_div_eq_mul_div, div_div_eq_mul_div, div_sub_div _ _ hu hv, div_add_div _ _ (mul_ne_zero hu hv) hB]; ring
lemma M_eq : ∀ (m T : ℕ), MR m ((T : ℝ) / 10) 1 = (MN m T : ℝ) / MD m T
  | 0, T => by
    rw [MR_z, gR_N0, gR_N2, MN_z, MD_z, Nat.cast_mul, Nat.cast_mul]
    generalize (gN T : ℝ) = a; generalize (gN (T + 20) : ℝ) = b
    push_cast; ring
  | m + 1, T => by
    have h1 : (MD m (T + 20) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (MD_pos m (T + 20)).ne'
    have h2 : (gN (T + 30) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (gN_pos (T + 30)).ne'
    rw [MR_succ, gR_N0, gR_N3, T20, M_eq m (T + 20), MN_s, MD_s, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    exact al1 _ _ _ _ h2 h1
lemma S_eq : ∀ (m T : ℕ), SR m ((T : ℝ) / 10) = (SN m T : ℝ) / SD m T
  | 0, T => by
    have h1 : (gN T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (gN_pos T).ne'
    have h2 : (gN (T + 20) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (gN_pos (T + 20)).ne'
    rw [SR_z, gR_N0, gR_N2, SN_z, SD_z, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    exact al2 _ _ h1 h2
  | m + 1, T => by
    have h0 : (SD m (T + 20) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (SD_pos m (T + 20)).ne'
    have h1 : (gN T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (gN_pos T).ne'
    have h2 : (gN (T + 30) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (gN_pos (T + 30)).ne'
    have h3 : gN T ≤ gN (T + 30) := by unfold gN; gcongr <;> omega
    rw [SR_succ, gR_N0, gR_N3, T20, S_eq m (T + 20), SN_s, SD_s, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h3]
    exact al3 _ _ _ _ h1 h2 h0

/-- `20 V_k` rounded up, `k = 6, …, 60` -/
def vL : List ℕ := [2336, 3790, 5797, 8418, 11726, 15791, 20693, 26502, 33298, 41150, 50143, 60340, 71833, 84677, 98972, 114765, 132164, 151208, 172016, 194613, 219131, 245584, 274116, 304726, 337576, 372645, 410115, 449945, 492340, 537233, 584854, 635112, 688265, 744189, 803176, 865069, 930193, 998356, 1069922, 1144657, 1222967, 1304576, 1389935, 1478718, 1571429, 1667689, 1768057, 1872095, 1980422, 2092539, 2209130, 2329629, 2454787, 2583968, 2717998]
/-- rounded values: `M ≤ mu`, `sl/10^12 ≤ S ≤ (sl+2)/10^12` -/
def muN (k : ℕ) : ℕ := MN (40 - k / 2) (10 * k - 29) * MN (40 - k / 2) (10 * k + 19)
    / (MD (40 - k / 2) (10 * k - 29) * MD (40 - k / 2) (10 * k + 19)) + 1
def slN (k : ℕ) : ℕ := SN (40 - k / 2) (10 * k - 29) * 10 ^ 12 / SD (40 - k / 2) (10 * k - 29)
    + SN (40 - k / 2) (10 * k + 19) * 10 ^ 12 / SD (40 - k / 2) (10 * k + 19)
def chkV (k v mu sl : ℕ) : Bool :=
  let s : ℚ := (sl : ℚ) / 10 ^ 12
  let a : ℚ := akQ (((k : ℚ) - 29 / 10) / 2)
  let d : ℚ := 1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4
  let w : ℚ := (v : ℚ) / 20
  decide (0 < d) &&
    decide ((mu : ℚ) / 256 * (3.141593 * 3.141593) ≤ w * w * (w * w) * (d * d * (1 + s + s * s / 2 + s * s * s / 6)))
/-- `(mu, sl)` for `k = 6, …, 60` -/
def msL : List (ℕ × ℕ) := [(930410888, 274933071353), (7455280857, 176579457100), (43079308268, 123926307320), (196369622308, 92275646770), (749036691074, 71651917464), (2482383928818, 57401862265), (7353860278047, 47108516742), (19840740300665, 39411296244), (49546968422384, 33492609230), (115718047586836, 28836893776), (255385570822014, 25103762000), (535890813815835, 22062069195), (1076874271373150, 19548657415), (2080184662759569, 17447021621), (3883393817703110, 15670550968), (7022707885190395, 14155269637), (12353917203361293, 12851482190), (21169856331534090, 11721703192), (35459856782166668, 10735601437), (58102568856449687, 9870081881), (93402505818243690, 9105666799), (147356490218771902, 8427557030), (228734527580323496, 7822693068), (349342259676129360, 7281296393), (526155062594802605, 6794274754), (781309618326859145, 6355013737), (1146245140955358608, 5956966333), (1660747058225649423, 5595581823), (2380849696428106731, 5265998796), (3375441085133404551, 4965052747), (4741085211862092941, 4689029569), (6593179730340617694, 4435720012), (9093255655845674861, 4202209785), (12428985763564316690, 3986962831), (16863520829496224943, 3787634291), (22694048319219523250, 3603172023), (30339238627482953406, 3431644224), (40258461705854134630, 3272352799), (53103787304270313594, 3123670614), (69569785549515155578, 2985162738), (90652692088970012569, 2855430158), (117381655835613241166, 2734236368), (151252396073135770292, 2620355503), (193761584762993588624, 2513702611), (247119431078321690119, 2413184877), (313465111714287490885, 2318834483), (396017504287977134755, 2229662013), (497785073397622666929, 2145791157), (623393608126490034148, 2066313689), (777010457869521378762, 1991425505), (965202216754402550839, 1920282740), (1193659650484288187163, 1853138779), (1471599532443525538062, 1789201228), (1806688473852392189450, 1728769645), (2211728218083187669719, 1671093128)]
lemma ms_ok : ∀ i : Fin 55, muN (i.1 + 6) = (msL.getD i.1 (0, 0)).1 ∧ slN (i.1 + 6) = (msL.getD i.1 (0, 0)).2 := by decide +kernel
lemma chkV_all : ∀ i : Fin 55, chkV (i.1 + 6) (vL.getD i.1 0) (msL.getD i.1 (0, 0)).1 (msL.getD i.1 (0, 0)).2 = true := by
  decide +kernel

lemma ndiv_lo (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
lemma ndiv_hi (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast (Nat.lt_div_mul_add (a := a) hb).le.trans (le_of_eq (by ring))
lemma ndiv_q (a b : ℕ) (hb : 0 < b) : ((a * 10 ^ 12 / b : ℕ) : ℝ) / 10 ^ 12 ≤ (a : ℝ) / b ∧
    (a : ℝ) / b ≤ (((a * 10 ^ 12 / b : ℕ) : ℝ) + 1) / 10 ^ 12 := by
  have hp : (0 : ℝ) < 10 ^ 12 := by norm_num
  have e : (a : ℝ) / b = ((a * 10 ^ 12 : ℕ) : ℝ) / b / 10 ^ 12 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_right_comm, mul_div_assoc, div_self hp.ne', mul_one]
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (ndiv_lo _ _) hp.le, div_le_div_of_nonneg_right (ndiv_hi _ _ hb) hp.le⟩
lemma akQ_cast (x : ℚ) : ((akQ x : ℚ) : ℝ) = akR x := by unfold akQ akR; push_cast; rfl
lemma chkV_real {k v mu sl : ℕ} (h : chkV k v mu sl = true) {s a : ℝ} (hs : s = (sl : ℝ) / 10 ^ 12)
    (ha : a = akR (((k : ℝ) - 29 / 10) / 2)) : 0 < 1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4 ∧
    (mu : ℝ) / 256 * (3.141593 * 3.141593) ≤ (v : ℝ) / 20 * ((v : ℝ) / 20) * ((v : ℝ) / 20 * ((v : ℝ) / 20)) *
      ((1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4) * (1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4)
        * (1 + s + s * s / 2 + s * s * s / 6)) := by
  unfold chkV at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have r2 := (Rat.cast_lt (K := ℝ)).2 h.1
  have r3 := (Rat.cast_le (K := ℝ)).2 h.2
  push_cast [akQ_cast] at r2 r3
  rw [← ha, ← hs] at r2 r3
  exact ⟨r2, r3⟩
lemma V_fin {P M s S τ a v : ℝ} (hP : P ≤ M) (s0 : 0 ≤ s) (sl : s ≤ S) (su : S ≤ s + 2 / 10 ^ 12)
    (hτ : τ = (S + 65 / 100 * a ^ 2) / 4) (r2 : 0 < 1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4)
    (r3 : M / 256 * (3.141593 * 3.141593) ≤ v * v * (v * v) * ((1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4)
      * (1 / 2 - ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4) * (1 + s + s * s / 2 + s * s * s / 6))) :
    τ < 1 / 2 ∧ P / 256 * 3.141593 ^ 2 ≤ v ^ 4 * ((1 / 2 - τ) ^ 2 * (1 + S + S ^ 2 / 2 + S ^ 3 / 6)) := by
  have h0 : ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4 ≥ τ := by
    rw [hτ, sq]; exact div_le_div_of_nonneg_right (add_le_add_right su _) (by norm_num)
  generalize ((s + 2 / 10 ^ 12) + 65 / 100 * (a * a)) / 4 = y at *
  have hd : 0 < 1 / 2 - τ := lt_of_lt_of_le r2 (sub_le_sub_left h0 _)
  refine ⟨sub_pos.1 hd, ?_⟩
  have f1 : (1 / 2 - y) ^ 2 ≤ (1 / 2 - τ) ^ 2 := pow_le_pow_left₀ r2.le (sub_le_sub_left h0 _) 2
  have f2 : 1 + s + s ^ 2 / 2 + s ^ 3 / 6 ≤ 1 + S + S ^ 2 / 2 + S ^ 3 / 6 := by gcongr
  have g0 : 0 ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by positivity
  calc P / 256 * 3.141593 ^ 2 ≤ M / 256 * 3.141593 ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP (by norm_num)) (by norm_num)
    _ = M / 256 * (3.141593 * 3.141593) := by rw [sq (3.141593 : ℝ)]
    _ ≤ _ := r3
    _ = v ^ 4 * ((1 / 2 - y) ^ 2 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul f1 f2 g0 (sq_nonneg _)) (by positivity)

theorem V_mid {k : ℕ} (hk : 6 ≤ k) (hk1 : k ≤ 60) (w : Fin 4) : Vk w k ≤ (vL.getD (k - 6) 0 : ℝ) / 20 := by
  have h := chkV_all ⟨k - 6, by omega⟩
  have hm := ms_ok ⟨k - 6, by omega⟩
  simp only [Nat.sub_add_cancel hk] at h hm
  rw [← hm.1, ← hm.2] at h
  clear hm
  generalize vL.getD (k - 6) 0 = v at *
  obtain ⟨r2, r3⟩ := chkV_real h rfl rfl
  clear h
  have t1 : (k : ℝ) - 29 / 10 = ((10 * k - 29 : ℕ) : ℝ) / 10 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have t2 : (k : ℝ) + 19 / 10 = ((10 * k + 19 : ℕ) : ℝ) / 10 := by push_cast; ring
  have hP : Pi1 k (40 - k / 2) ≤ (muN k : ℝ) := by
    unfold Pi1 muN; rw [t1, t2, M_eq, M_eq, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact ndiv_hi _ _ (Nat.mul_pos (MD_pos _ _) (MD_pos _ _))
  have q1 := ndiv_q (SN (40 - k / 2) (10 * k - 29)) _ (SD_pos (40 - k / 2) (10 * k - 29))
  have q2 := ndiv_q (SN (40 - k / 2) (10 * k + 19)) _ (SD_pos (40 - k / 2) (10 * k + 19))
  have hSe : Sg k (40 - k / 2) = (SN (40 - k / 2) (10 * k - 29) : ℝ) / SD (40 - k / 2) (10 * k - 29)
      + (SN (40 - k / 2) (10 * k + 19) : ℝ) / SD (40 - k / 2) (10 * k + 19) := by
    unfold Sg; rw [t1, t2, S_eq, S_eq]
  have s0 : (0 : ℝ) ≤ (slN k : ℝ) / 10 ^ 12 := by positivity
  have sl : (slN k : ℝ) / 10 ^ 12 ≤ Sg k (40 - k / 2) := by
    rw [hSe]; unfold slN; rw [Nat.cast_add, add_div]; exact add_le_add q1.1 q2.1
  have su : Sg k (40 - k / 2) ≤ (slN k : ℝ) / 10 ^ 12 + 2 / 10 ^ 12 := by
    rw [hSe]; unfold slN; rw [Nat.cast_add, ← add_div]
    refine (add_le_add q1.2 q2.2).trans (le_of_eq ?_); rw [← add_div]; congr 1; ring
  obtain ⟨f1, f2⟩ := V_fin (τ := tauR k (40 - k / 2)) hP s0 sl su rfl r2 r3
  unfold Vk; rw [if_neg (by omega), if_pos hk1]
  exact V_int hk _ (by positivity) (s0.trans sl) f1 f2

end Hub

#print axioms Hub.V_mid
