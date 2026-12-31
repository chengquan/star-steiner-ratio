# The star Steiner ratio of the plane is 4/π

Paper and verification programs by Quan Cheng.

**[Read the paper (PDF)](paper/star-steiner-ratio.pdf)**

## The result

Finitely many sites $p_1,\dots,p_n$ in the plane, at least two of them distinct, have weights $m_i \gt 0$. Joining all of them to a hub $x$ costs

```math
C(x)=\sum_i m_i\,|x-p_i| .
```

The hub may be any point of the plane, with least cost $R=\min_x C(x)$, or it may have to be one of the sites.

**Theorem 1.** There is always a site $p_i$ with

```math
C(p_i)<\frac{4}{\pi}\,R .
```

The constant $4/\pi=1.2732\ldots$ cannot be lowered: sites spread evenly on a circle come arbitrarily close to it. This is the conjecture of S. P. Fekete and H. Meijer ([*On minimum stars and maximum matchings*, 2000](https://doi.org/10.1007/PL00009508)), who proved the bound $\sqrt{2}$.

This is a statement about stars. It is not the Gilbert–Pollak conjecture, which is about shortest trees and the number $\sqrt{3}/2$.

## How the proof is checked

The proof is computer-assisted. The paper reduces the theorem to finitely many explicit numerical inequalities, listed in Section 10. The programs in [`verification/`](verification) prove them:

| program | what it proves | method | time |
|---|---|---|---|
| `prove.py` | all numerical statements | interval arithmetic with outward rounding | about 1 minute |
| `second_check.py` | the same statements | written separately, other grids | about 1 minute |
| `integer_check.py` | the two inequalities with the smallest margin, (12) and (15) | integers only, no derivatives | a few seconds |

```
cd verification
python -m pip install numpy mpmath
python -I -B prove.py
python -I -B second_check.py
python -I -B integer_check.py
```

They must end with `ALL REQUESTED PARTS PROVED`, `SECOND CHECK PASSED` and `INTEGER CHECK PASSED`. A comparison that fails stops the program with an error. The outputs of a complete run are in [`verification/logs/`](verification/logs), and [`verification/README.txt`](verification/README.txt) says what each program assumes about the arithmetic.

The paper has not been peer reviewed yet. Please report errors as an issue.

## Lean proof

**That the star Steiner ratio of the plane is 4/π is proved completely in Lean 4**, with all numerical inequalities it needs and without the Python programs: see Theorem 1, `Hub.mainTheorem`, in [`lean/MainThm.lean`](lean/MainThm.lean), `Hub.starSteinerRatio` in [`lean/Sharp.lean`](lean/Sharp.lean), and the statement in [`lean/Statement.lean`](lean/Statement.lean). The proof has no `sorry`, no `native_decide`, and uses only the standard axioms of Lean. [`lean/README.md`](lean/README.md) describes the files and says how to check them. [`lean/Audit.lean`](lean/Audit.lean) states the result in the Euclidean plane of Mathlib.

Theorems 2 and 3 of the paper are also proved in Lean, and Corollary 4 is proved from Theorem 1 and the inequality of Fekete and Meijer, which is an explicit hypothesis there.

## Building the paper

```
cd paper
latexmk -pdf main.tex
```

## Use of AI tools

AI tools (Claude, Anthropic) were used to find the results, to develop the proofs, to write and run the programs, to write the formal proof in Lean, and to draft the text. The author takes full responsibility for the content.

## Licence

Programs, data and Lean files: MIT. Paper: CC BY 4.0. See [`LICENSE`](LICENSE).

## Citation

See [`CITATION.cff`](CITATION.cff), or use the button "Cite this repository" on GitHub.
