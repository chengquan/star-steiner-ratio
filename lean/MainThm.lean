/-
MainThm.lean: the main theorem without any open hypothesis.
`Section5` is proved in Sec5Final.lean; the closed numerical statements in Maj, Tails, NumLast and NumLamP.
-/
import Sec5Final
import Tails
import NumLast
import NumLamP

namespace Hub

/-- **Theorem thm:main of the paper**, no hypothesis left. -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_section5 section5 ⟨tkPos, numRN, numR0, numMaj, numEps, numEm, numL7, numLam⟩

end Hub

#print axioms Hub.mainTheorem
