# Lean 4 proof that the star Steiner ratio of the plane is 4/π

`MainThm.lean` proves the main theorem of the paper without any hypothesis:

```lean
theorem Hub.mainTheorem : Hub.MainTheorem
```

The statement is in `Statement.lean`:

```lean
noncomputable def cost {ι : Type} [Fintype ι] (p : ι → ℂ) (m : ι → ℝ) (y : ℂ) : ℝ :=
  ∑ i, m i * ‖p i - y‖

def MainTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℂ) (m : Fin n → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    ∀ o : ℂ, ∃ i, cost p m (p i) < 4 / Real.pi * cost p m o
```

In words: for at least two distinct sites in the plane with positive weights and for every point `o`, some site costs less than 4/π times the cost of `o`. With a best hub as `o` this is Theorem 1.

`Sharp.lean` adds the other half, with regular polygons: 4/π cannot be lowered. Both halves together are

```lean
def ValidBound (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : Fin n → ℂ) (m : Fin n → ℝ), Function.Injective p → (∀ i, 0 < m i) →
    ∀ o : ℂ, ∃ i, cost p m (p i) ≤ c * cost p m o

theorem Hub.starSteinerRatio : IsLeast {c : ℝ | ValidBound c} (4 / Real.pi)
```

The proof contains all numerical inequalities that it needs; it does not use the Python programs. There is no `sorry` and no `native_decide`. `#print axioms` gives, for both theorems, `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

**Not formalised:** Theorem 2 (the rule with the cube), Theorem 3 (no fixed rule reaches 4/π) and Corollary 4 (matchings).

## Files

| file | content | part of the paper |
|---|---|---|
| `Statement` | the main theorem as a proposition; a best hub exists; its balance condition; reduction to a best hub at the origin that is not a site | Section 2 |
| `Inversion` | the inversion and the statement for the mirror points | Section 2 |
| `Fourier`, `Series` | the cosine series of the chord length and of the distance to a point inside the disk | Section 2 |
| `GamCauchy`, `GamSize`, `GamPhase`, `GamLower` | the transforms as Gamma quotients, and their lower bounds | Section 3 |
| `GamPSD`, `GamTrans`, `GamMoments` | positive definite kernels, positivity of the transforms, the bounds of the moments | Sections 3 to 5 |
| `Sec5Def`, `Sec5` | the thin ring, from the inequalities (13) and (15) | Sections 4 and 5 |
| `NumE`, `NumExp`, `NumCell`, `NumC5*`, `NumC3*`, `Sec5Final` | proofs of the inequalities (13) and (15) | Sections 4, 5 and 10 |
| `Averages`, `Split`, `Const`, `Config` | averages over the ring, sites inside and outside the ring, normalisation | Sections 5 and 6 |
| `Weights`, `Ring`, `Inside`, `Outside`, `Lambda` | the inequalities for pairs of points | Section 7 |
| `Y0`, `Bounds`, `YSer`, `YPsi` | the bounds of the errors | Section 8.1 |
| `VLowA`, `VLow`, `VNum`, `VCell*`, `VC3` to `VC5`, `VTab` | upper bounds for the numbers V_1 to V_60 | Section 5.3 |
| `TailA`, `Tails`, `SumA` to `SumD`, `SumR0` to `SumR3`, `Sums` | the error sums, with closed bounds for their tails | Sections 5.3 and 8.1 |
| `Maj`, `NumLamP`, `NumLast` | the four majorants, the bound for the 23 x 23 matrix, the table of numbers | Sections 7.2 and 8 |
| `Conclusion`, `Final`, `MainThm` | the contradiction and the assembly | Section 8 |
| `Sharp` | regular polygons: 4/π cannot be lowered; the ratio is 4/π | Section 1.1 |

`Main5` is an intermediate step (the theorem with the numerical inequalities as hypotheses) and is not needed for `MainThm`.

## Check the proof

Versions: Lean 4.15.0 and Mathlib v4.15.0.

```
cd lean
lake exe cache get
lake build
```

`MainThm` and `Sharp` print the axioms. The files were checked in the order of their imports, one at a time, from an empty output folder with these two versions; this takes about two hours on a desktop computer. `lake build` checks several files at once and needs correspondingly more memory (a single file needs up to about 6 GB).
