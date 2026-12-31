/-
VC4.lean: cell certificate for `k = 4` (data `dt4`) and the bound for `V_4`.
-/
import VCell

open Finset MeasureTheory Real

namespace Hub

def dt4 : CD := ⟨4, 78125000000000, 11, 59, 8955225858, 200, 10000000000, 14639014, 11913279, 20001, 0, 0, 0,
  [27343750000000, 5126953125000, 2014160156250, 1022815704346, 596642494202, 380359590054, 258101150394, 183493786608, 135267855513, 102658640345, 79793761359, 63273959203, 51034313248, 41769155188, 34624431275, 29025011530, 24573696736, 20990032629, 18072081869, 15671883496, 13679315451, 12011252072, 10604136794, 9408804409, 8386813586, 7507811008, 6747611506, 6086782366, 5509587487, 5003191578]⟩
lemma dt4_ok : okD dt4 = true := by decide +kernel
lemma s4_0 : runC dt4 250 (0, 1000000000000, 1000000000000) = (4958977539314, 7023358676, 6635633841) := by decide +kernel
lemma s4_1 : runC dt4 250 (4958977539314, 7023358676, 6635633841) = (22213684196970, 235, 102) := by decide +kernel
lemma s4_2 : runC dt4 250 (22213684196970, 235, 102) = (82251242238163, 3, 0) := by decide +kernel
lemma s4_3 : runC dt4 250 (82251242238163, 3, 0) = (291151251207649, 2, 0) := by decide +kernel
lemma s4_4 : runC dt4 145 (291151251207649, 2, 0) = (602186068334104, 2, 0) := by decide +kernel
lemma covV4 : CovC dt4 0 602186068334104 :=
  let h0 := runC_cov dt4_ok (st0 dt4) s4_0 (by norm_num)
  let h1 := runC_cov dt4_ok h0.2 s4_1 (by norm_num)
  let h2 := runC_cov dt4_ok h1.2 s4_2 (by norm_num)
  let h3 := runC_cov dt4_ok h2.2 s4_3 (by norm_num)
  let h4 := runC_cov dt4_ok h3.2 s4_4 (by norm_num)
  ((((h0.1).trans h1.1).trans h2.1).trans h3.1).trans h4.1

theorem V4_le (w : Fin 4) : Vk w 4 ≤ 33.37 := by
  unfold Vk; rw [if_neg (by norm_num), if_pos (by norm_num)]
  have h := V_of_cov dt4 (by norm_num [dt4]) (glue (U := 600) (by norm_num [CM]) covV4
    (cov_large dt4 (by norm_num [dt4]) (H2 := 62.41) (by norm_num) (by norm_num [dt4]) (by norm_num [dt4])
      (by norm_num [dt4]) (by norm_num [dt4]))) (by norm_num [dt4])
  refine h.trans ?_
  norm_num [dt4]

end Hub

#print axioms Hub.V4_le
