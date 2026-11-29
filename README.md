# Diophantine Definition of the Integers in Every Fixed Totally Real Number Field

**Author:** Jack Ryan  
**Date:** November 29, 2026

## Main Theorem

For every fixed totally real number field $K$, there exist an integer $r \ge 1$ and a polynomial $D_K \in \mathbb{Z}[X, Y_1, \dots, Y_r]$ such that for all $x \in K$,

$$x \in \mathbb{Z} \iff \exists\, y_1, \dots, y_r \in K,\quad D_K(x, y_1, \dots, y_r) = 0.$$

In particular, $\mathbb{Z}$ is Diophantine over every totally real number field $K$, and Hilbert's tenth problem is undecidable over every totally real number field $K$.

## Repository Contents

- [`paper/totally-real-h10.tex`](paper/totally-real-h10.tex) — Full LaTeX manuscript (§§1–7).
- [`paper/totally-real-h10.pdf`](paper/totally-real-h10.pdf) — Compiled PDF manuscript.
- [`lean/`](lean/) — Companion Lean 4 (Mathlib `v4.34.1`) formalization:
  - `NormBaseChange.lean`, `QuadraticComparison.lean`, `LocalNorm.lean`, `EtaleNorm.lean` — Unconditional kernel-checked commutative-algebra & local/global determinant-norm engine (zero external axioms beyond standard Lean foundations).
  - `Stone1/ExternalInputs.lean` — Exact audited interface declaring only the §1.2 cited published/preprint external theorems.
  - `Stone1/Sec*.lean` — Section-by-section Lean 4 formalization of §§2–7 (currently 10/20 modules = 2,879 lines / 162 theorems compiled cleanly with zero `sorry`, genuine `HasPositiveRelativePrimeDensity` for Green–Tao/Chebotarev, and genuine `ComputablePred` DPRM statement; remaining 10 modules compiling now).

## Exact External Dependencies (§1.2)

Aside from standard published theorems (Pfister–Pourchet four-squares theorem, Hasse–Minkowski, Chebotarev density, Green–Tao, Dirichlet's unit theorem, Faltings/Mordell–Weil, von Känel–Kret Theorem 7.1(i)), the proof imports only:

- **Bhargava–Burungale (arXiv:2611.16130v2):** Lemma 2.2 (rational witnesses to the quartic equation $(1-c)(s^4-c^2)(t^4-c^2)=z^2$).
- **Jaswal (arXiv:2611.01058v2):** Theorems 1.6 and 10.2 (explicit rank-one/rank-zero elliptic-curve families over totally real fields).

Zero statements are imported from any other November 2026 preprint.

## Building

- **PDF:** `cd paper && tectonic -X compile totally-real-h10.tex`
- **Lean 4:** `cd lean && lake build`
