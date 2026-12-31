/-
Sums.lean: err₁ and err₂ of the four majorants (coefficients `mc m k`), from the runs over k ≤ 5000 in SumR0 to SumR3.
-/
import SumR0
import SumR1
import SumR2
import SumR3

open Finset Real
set_option linter.unusedVariables false

namespace Hub

theorem e1_0 : err1 (mc 0) ≤ 0.00385 := by
  rw [mc_FF]
  refine e1_of (K := 2500) (R := 0.0036834) i0_10 rfl (by norm_num) (by norm_num) win0 (by norm_num) ?_ ?_ <;> rw [t0]
  · rw [f0]; norm_num [g0_10]
  · norm_num [g0_10]
theorem e1_1 : err1 (mc 1) ≤ 0.006009 := by
  rw [mc_FF]
  refine e1_of (K := 5000) (R := 0.004902) i1_20 rfl (by norm_num) (by norm_num) win3 (by norm_num) ?_ ?_ <;> rw [t1]
  · rw [f1]; norm_num [g1_20]
  · norm_num [g1_20]
theorem e1_2 : err1 (mc 2) ≤ 0.005461 := by
  rw [mc_FF]
  refine e1_of (K := 4500) (R := 0.0044912) i2_18 rfl (by norm_num) (by norm_num) win3 (by norm_num) ?_ ?_ <;> rw [t2]
  · rw [f2]; norm_num [g2_18]
  · norm_num [g2_18]
theorem e2_1 : err2 (mc 1) ≤ 4.342e-5 := by
  rw [mc_FF]
  refine e2_of (K := 5000) (M := 1373.63) i1_20 rfl (by norm_num) (by norm_num) win3 ?_ ?_ ?_
  · norm_num [g1_20]
  · rw [f1]; norm_num
  · rw [t1]; norm_num [g1_20]
theorem e2_3 : err2 (mc 3) ≤ 4.4e-5 := by
  rw [mc_FF]
  refine e2_of (K := 3000) (M := 1456.4) i3_12 rfl (by norm_num) (by norm_num) win3 ?_ ?_ ?_
  · norm_num [g3_12]
  · rw [f3]; norm_num
  · rw [t3]; norm_num [g3_12]

end Hub

#print axioms Hub.e1_0
#print axioms Hub.e1_1
#print axioms Hub.e1_2
#print axioms Hub.e2_1
#print axioms Hub.e2_3
