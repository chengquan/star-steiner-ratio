/-
Sec5Final.lean: Section 5 of the paper with no hypothesis left.
-/
import Sec5
import NumC5Main
import NumC3Main

namespace Hub

/-- Section 5 (eq:spread and eq:moments), without any hypothesis -/
theorem section5 : Section5 := section5_of_num C3.numC3 C5.numC5

end Hub

#print axioms Hub.section5
