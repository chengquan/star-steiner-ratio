# Lean 4 formalisation (in progress)

**The main theorem is not yet fully proved in Lean.** It is reduced to one hypothesis, `Hub.RingReduction`. The files contain no `sorry`, and their main results use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The last step so far is, in `Fourier.lean`,

```lean
theorem Hub.mainTheorem_of_ringReduction' (hR : RingReduction) : MainTheorem
```

| file | content | part of the paper |
|---|---|---|
| `Statement.lean` | the main theorem as a proposition, `Hub.MainTheorem`; a best hub exists; its balance condition; reduction to a best hub at the origin that is not a site | Section 2 |
| `Inversion.lean` | the inversion and the statement for the mirror points | Section 2 |
| `Weights.lean` | the inequalities for one pair of points | Section 7 |
| `Ring.lean`, `Inside.lean`, `Outside.lean` | the weights, the terms inside the ring and the terms with sites outside it | Section 7 |
| `Conclusion.lean` | the contradiction, from the numbers of Table 3 | Section 8 |
| `Fourier.lean` | the cosine series of the chord length | Section 2 |

**What is still a hypothesis.** `Hub.RingReduction` (in `Conclusion.lean`) says: if no site is as cheap as claimed, then after scaling the mirror points form a thin ring and some points inside it, with the numbers of Table 3. The paper proves this in Sections 3, 5, 6 and 8.1, together with the numerical inequalities of Section 10, which are checked by the programs in [`../verification`](../verification). The formalisation of these parts is under way.

Versions: Lean 4.15.0 and Mathlib v4.15.0. To check the files:

```
cd lean
lake exe cache get
lake build
```
