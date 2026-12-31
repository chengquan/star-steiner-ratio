# Lean 4 formalisation (in progress)

**The main theorem is not yet fully proved in Lean.** It is proved from seven numerical inequalities, which are still hypotheses. They contain no point configuration: each one is a statement about explicit functions and sums. The programs in [`../verification`](../verification) check these inequalities; their proofs in Lean are under way.

The present last step is, in `Main5.lean`,

```lean
theorem Hub.mainTheorem_of_numbers (rN : NumRN) (r0 : NumR0) (maj : NumMaj)
    (eps : NumEps) (em : NumEm) (l7 : NumL7) (lam : NumLam) : MainTheorem
```

The files contain no `sorry` and no `native_decide`. The main results use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Files

| file | content | part of the paper |
|---|---|---|
| `Statement` | the main theorem as a proposition, `Hub.MainTheorem`; a best hub exists; its balance condition; reduction to a best hub at the origin that is not a site | Section 2 |
| `Inversion` | the inversion and the statement for the mirror points | Section 2 |
| `Fourier`, `Series` | the cosine series of the chord length and of the distance to a point inside the disk | Section 2 |
| `GamCauchy`, `GamSize`, `GamPhase`, `GamLower` | the transforms as Gamma quotients, and their lower bounds | Section 3 |
| `GamPSD`, `GamTrans`, `GamMoments` | positive definite kernels, positivity of the transforms, the bounds of the moments | Sections 3 to 5 |
| `Sec5Def`, `Sec5` | the thin ring, from the first two inequalities | Sections 4 and 5 |
| `NumE`, `NumExp`, `NumCell`, `NumC5*`, `NumC3*`, `Sec5Final` | Lean proofs of the inequalities (13) and (15); the data files hold the cells, and the kernel checks all of them | Sections 4, 5 and 10 |
| `Averages`, `Split`, `Const`, `Config` | averages over the ring, sites inside and outside the ring, normalisation | Sections 5 and 6 |
| `Weights`, `Ring`, `Inside`, `Outside`, `Lambda` | the inequalities for pairs of points | Section 7 |
| `Y0`, `Bounds`, `YSer`, `YPsi` | the bounds of the errors | Section 8.1 |
| `Conclusion`, `Final`, `Main5` | the contradiction and the assembly | Section 8 |

## What is still a hypothesis

| name | defined in | statement | in the paper |
|---|---|---|---|
| `NumRN`, `NumR0` | `Config`, `YSer` | two error sums | end of Section 5 |
| `NumMaj` | `Bounds` | the four majorants | Section 8.1 |
| `NumEps`, `NumEm`, `NumL7` | `Final` | three entries of the table of numbers | Section 8.1, table of numbers |
| `NumLam` | `Lambda` | the bound for a 23 x 23 matrix | Section 7.2 |

## Check the files

Versions: Lean 4.15.0 and Mathlib v4.15.0. The files were checked one by one with these versions, which takes about one and a half hours on a desktop computer.

```
cd lean
lake exe cache get
lake build
```
