# Diophantine Definition of the Integers in Every Fixed Totally Real Number Field

**Author:** Jack Ryan  
**Date:** November 29, 2026

## Main Theorem

For every fixed totally real number field $K$, there exist an integer $r \ge 1$ and a polynomial $D_K \in \mathbb{Z}[X, Y_1, \dots, Y_r]$ such that for all $x \in K$,

$$x \in \mathbb{Z} \iff \exists\, y_1, \dots, y_r \in K,\quad D_K(x, y_1, \dots, y_r) = 0.$$

In particular, $\mathbb{Z}$ is Diophantine over every totally real number field $K$, and Hilbert's tenth problem (with integer input coefficients) is undecidable over every totally real number field $K$.

## Repository Contents

- [`paper/totally-real-h10.tex`](paper/totally-real-h10.tex) — Full self-contained LaTeX manuscript (§§1–7).
- [`paper/totally-real-h10.pdf`](paper/totally-real-h10.pdf) — Compiled PDF manuscript (29 pages).
- [`lean/`](lean/) — Companion Lean 4 (`v4.34.1` / Mathlib) formalization (27 files, 8,079 lines, 394 theorems/lemmas, zero `sorry`, zero compiler warnings):
  - **Unconditional axiom-free engine (`EtaleNorm`):** `NormBaseChange.lean`, `QuadraticComparison.lean`, `LocalNorm.lean`, `EtaleNorm.lean` (4 files, 446 lines, 31 theorems/lemmas) — complete kernel-checked commutative-algebra and nonarchimedean local-field determinant-norm formalization depending **only** on standard Lean foundations (`[propext, Classical.choice, Quot.sound]`).
  - **Audited external-input interface (`Stone1/ExternalInputs.lean`):** Declares the §1.2 cited published/preprint external theorems (gated on `GenuineTotallyReal K` and `GenuineMarkedCarrier K E`, typed with genuine `HasPositiveRelativePrimeDensity`, ring-native `EisensteinInt` / `IsRingDiophantine`, degree-8 `HeightTube.contactPoly`, and `ComputablePred` DPRM undecidability), while proving Lagrange's four-square theorem and prime-density closure lemmas directly from Mathlib.
  - **All 20 section modules (`Stone1/Sec2_*` through `Stone1/Sec7_*`) + `Stone1/MainTheorem.lean`:** 20 section modules (6,888 lines, 355 theorems/lemmas, zero `sorry`, zero additional `axiom`s) formalizing the algebraic, valuation, Kummer/Selmer, height-tube, Mahler-lift, gated-norm soundness, common-shift completeness, truncated formal-logarithm, squaring, Hasse unit-index/Pell, numerator-norm, $p_0$-recognition, and primitive-element parameter-elimination arguments of §§2–7. `Stone1/MainTheorem.lean` assembles the verified section-level infrastructure, proves a soundness regression (`toyFakeField_not_genuine`), and exports `hilbert_tenth_undecidable_of_diophantine_Z` given a Diophantine definition of $\mathbb{Z} \hookrightarrow K$; the end-to-end gluing of all 20 section steps into the concrete polynomial $D_K$ is proved on paper in §§2–7 of `paper/totally-real-h10.tex`.

## Exact External Dependencies (§1.2)

Aside from published and classical results — Alpöge–Bhargava–Ho–Shnidman (Prop. 3.1, *Invent. Math.* 2026 / `arXiv:2501.18774`), Daans (Thm. 5.1 & Lemma 5.2, *Doc. Math.* 2021 / `arXiv:1812.04372v5`), Denef (1975) & Denef–Lipshitz (1978), Green–Tao (Thm. 1.2, *Ann. of Math.* 2008), Davis–Putnam–Robinson–Matiyasevich (DPRM), Schaefer (1996) & Fisher (2003), class field theory / Chebotarev's density theorem, Mordell–Weil / formal groups / canonical heights (Silverman), Lagrange's four-square theorem, and Albert–Brauer–Hasse–Noether — the proof imports only two November 2026 preprint results:

- **Bhargava–Burungale (`arXiv:2611.16130v2`):** Lemma 2.2 (rational sufficiency for the pole-free witness equation $(1-c)(\mathsf{s}^4-c^2)(\mathsf{t}^4-c^2)=\mathsf{z}^2$).
- **Jaswal (`Hexagon 2611.01058v2`):** Theorems 1.6 and 10.2 (one-/two-prime odd-contact height estimates, Hexagon 2611.01058v2).

Zero statements are imported from any other November 2026 preprint.

## Building

- **PDF:** `cd paper && tectonic -X compile totally-real-h10.tex`
- **Lean 4:** `cd lean && lake build`
