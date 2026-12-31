/-
VC3.lean: cell certificate for `k = 3` (data `dt3`) and the bound for `V_3`.
-/
import VCell

open Finset MeasureTheory Real

namespace Hub

def dt3 : CD := ⟨3, 125000000000000, 1, 49, 9506869665, 150, 33333333, 125975663, 4312146, 50001, 125110308, 49474192, 38064899,
  [39062500000000, 6835937500000, 2563476562500, 1258850097657, 715970993042, 447481870652, 298853963614, 209707184695, 152911488840, 114977677186, 88659734843, 69819541189, 55973117756, 45566351115, 37592239670, 31378390843, 26463981101, 22525888675, 19332924790, 16716675729, 14552463246, 12746634852, 11227909546, 9941378244, 8844276145, 7902958956, 7090710397, 6386132319, 5771948796, 5234108112]⟩
lemma dt3_ok : okD dt3 = true := by decide +kernel
lemma s3_0 : runC dt3 250 (0, 1000000000000, 1000000000000) = (21326435108, 978899365575, 978898278724) := by decide +kernel
lemma s3_1 : runC dt3 250 (21326435108, 978899365575, 978898278724) = (133616239427, 874925768351, 874897861688) := by decide +kernel
lemma s3_2 : runC dt3 250 (133616239427, 874925768351, 874897861688) = (724854300911, 484395603308, 483965800523) := by decide +kernel
lemma s3_3 : runC dt3 250 (724854300911, 484395603308, 483965800523) = (3837892456655, 21541989624, 21011063620) := by decide +kernel
lemma s3_4 : runC dt3 250 (3837892456655, 21541989624, 21011063620) = (20228932192595, 1680, 791) := by decide +kernel
lemma s3_5 : runC dt3 250 (20228932192595, 1680, 791) = (106532462757719, 2, 0) := by decide +kernel
lemma s3_6 : runC dt3 200 (106532462757719, 2, 0) = (402378345501993, 2, 0) := by decide +kernel
lemma covV3 : CovC dt3 0 402378345501993 :=
  let h0 := runC_cov dt3_ok (st0 dt3) s3_0 (by norm_num)
  let h1 := runC_cov dt3_ok h0.2 s3_1 (by norm_num)
  let h2 := runC_cov dt3_ok h1.2 s3_2 (by norm_num)
  let h3 := runC_cov dt3_ok h2.2 s3_3 (by norm_num)
  let h4 := runC_cov dt3_ok h3.2 s3_4 (by norm_num)
  let h5 := runC_cov dt3_ok h4.2 s3_5 (by norm_num)
  let h6 := runC_cov dt3_ok h5.2 s3_6 (by norm_num)
  ((((((h0.1).trans h1.1).trans h2.1).trans h3.1).trans h4.1).trans h5.1).trans h6.1

theorem V3_le (w : Fin 4) : Vk w 3 ≤ 70.21 := by
  unfold Vk; rw [if_neg (by norm_num), if_pos (by norm_num)]
  have h := V_of_cov dt3 (by norm_num [dt3]) (glue (U := 400) (by norm_num [CM]) covV3
    (cov_large dt3 (by norm_num [dt3]) (H2 := 47.61) (by norm_num) (by norm_num [dt3]) (by norm_num [dt3])
      (by norm_num [dt3]) (by norm_num [dt3]))) (by norm_num [dt3])
  refine h.trans ?_
  norm_num [dt3]

end Hub

#print axioms Hub.V3_le
