/-
VC5.lean: cell certificate for `k = 5` (data `dt5`) and the bound for `V_5`.
-/
import VCell

open Finset MeasureTheory Real

namespace Hub

def dt5 : CD := ⟨5, 54687500000000, 21, 69, 8448205465, 200, 25000000000, 40514690, 9167282, 20001, 0, 0, 0,
  [20507812500000, 4028320312500, 1636505126954, 852346420289, 507146120072, 328492373229, 225838506595, 162321426615, 120774870994, 92392776310, 72313096232, 57690962802, 46781453811, 38471590305, 32027598929, 26951796420, 22898217413, 19621117458, 16942576752, 14731570486, 12890124175, 11343960291, 10036058037, 8922142112, 7967472906, 7144529830, 6431317217, 5810110440, 5266517451, 4788769082]⟩
lemma dt5_ok : okD dt5 = true := by decide +kernel
lemma s5_0 : runC dt5 250 (0, 1000000000000, 1000000000000) = (12397443848690, 4160083, 2877396) := by decide +kernel
lemma s5_1 : runC dt5 250 (12397443848690, 4160083, 2877396) = (55534210494192, 3, 0) := by decide +kernel
lemma s5_2 : runC dt5 250 (55534210494192, 3, 0) = (205628105601919, 2, 0) := by decide +kernel
lemma s5_3 : runC dt5 212 (205628105601919, 2, 0) = (601347252593533, 2, 0) := by decide +kernel
lemma covV5 : CovC dt5 0 601347252593533 :=
  let h0 := runC_cov dt5_ok (st0 dt5) s5_0 (by norm_num)
  let h1 := runC_cov dt5_ok h0.2 s5_1 (by norm_num)
  let h2 := runC_cov dt5_ok h1.2 s5_2 (by norm_num)
  let h3 := runC_cov dt5_ok h2.2 s5_3 (by norm_num)
  (((h0.1).trans h1.1).trans h2.1).trans h3.1

theorem V5_le (w : Fin 4) : Vk w 5 ≤ 62.35 := by
  unfold Vk; rw [if_neg (by norm_num), if_pos (by norm_num)]
  have h := V_of_cov dt5 (by norm_num [dt5]) (glue (U := 600) (by norm_num [CM]) covV5
    (cov_large dt5 (by norm_num [dt5]) (H2 := 79.21) (by norm_num) (by norm_num [dt5]) (by norm_num [dt5])
      (by norm_num [dt5]) (by norm_num [dt5]))) (by norm_num [dt5])
  refine h.trans ?_
  norm_num [dt5]

end Hub

#print axioms Hub.V5_le
