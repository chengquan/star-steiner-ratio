# Lean 4 formalisation (in progress)

**The main theorem is not yet fully proved in Lean.** The files here are complete in themselves: they contain no `sorry`, and their main results use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They cover the parts of the proof listed below.

| file | content | part of the paper |
|---|---|---|
| `Statement.lean` | the main theorem as a proposition, `Hub.MainTheorem`; a best hub exists; its balance condition; reduction to a best hub at the origin that is not a site | Section 2 |
| `Inversion.lean` | the inversion; `Hub.mainTheorem_of_mirror`: the statement for the mirror points, `Hub.MirrorMain`, implies the main theorem | Section 2 |
| `Weights.lean` | the inequalities for one pair of points near the circle | Sections 6 and 7 |

Not yet formalised: the sum over the ring and the conclusion (Sections 6 to 8), the Gamma function and Fourier transforms (Sections 3 to 5), and the numerical inequalities (Section 10). So `Hub.MirrorMain` is still a hypothesis in Lean. The proof of these parts is in the paper, and the numerical inequalities are checked by the programs in [`../verification`](../verification).

Versions: Lean 4.15.0 and Mathlib v4.15.0. To check the files:

```
cd lean
lake exe cache get
lake build
```
