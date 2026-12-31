/-
Main5.lean: the state of the reduction.  `TkPos` is proved in GamMoments.lean and `Section5` in Sec5.lean,
so the main theorem follows from closed numerical statements only.
-/
import Final
import Sec5

namespace Hub

/-- **Main theorem from closed numerical statements.**  No configuration of points occurs in the hypotheses. -/
theorem mainTheorem_of_numbers (c3 : NumC3) (c5 : NumC5) (rN : NumRN) (r0 : NumR0) (maj : NumMaj)
    (eps : NumEps) (em : NumEm) (l7 : NumL7) (lam : NumLam) : MainTheorem :=
  mainTheorem_of_section5 (section5_of_num c3 c5) ⟨tkPos, rN, r0, maj, eps, em, l7, lam⟩

end Hub

#print axioms Hub.mainTheorem_of_numbers
