# A Diophantine definition of the integers in every fixed totally real number field

Jack Ryan · November 29, 2026

This repository contains a manuscript and a partial Lean 4 formalization. The manuscript gives an argument for Theorem 1.1 assuming the odd-contact height estimates of Manvir Jaswal and the rational sufficiency direction of Bhargava–Burungale’s Lemma 2.2. The construction of the defining polynomial for an arbitrary totally real field is proved on paper. [Manuscript PDF](paper/totally-real-h10.pdf) · [LaTeX source](paper/totally-real-h10.tex)

## The theorem in the manuscript

For each fixed totally real number field $K$, the stated inputs imply that there are an integer $r\ge1$ and a polynomial $D_K\in\mathbb Z[X,Y_1,\ldots,Y_r]$ such that for every $x\in K$,

$$
x\in\mathbb Z \quad\Longleftrightarrow\quad
\exists\,\mathbf y\in K^r,\quad D_K(x,\mathbf y)=0.
$$

The witnesses range over the field $K$. The theorem implies undecidability of Hilbert’s tenth problem over $K$ for input polynomials with integer coefficients.

## What Lean checks

- **Determinant norms.** The norm library proves base change and local product identities, including divisibility from one component of an everywhere integral tuple. These results use standard Lean foundations. [Norm theorems](lean/EtaleNorm.lean)
- **Marked curve and detecting primes (§§2–3).** The formal certification relates the reported rank and torsion to Mathlib’s group of points on $y^2+By=x^3$, specifies a basis for $[3]E(F)$ with the coordinate action $(x,y)\mapsto(\zeta_3 x,y)$, and tests the cubic obstruction in every completion above a prime. The assembly takes the existence of a carrier and a positive-density detecting set as an explicit hypothesis. The manuscript derives them using Selmer comparison, a prime triple, and Chebotarev. ABHS Proposition 3.1 supplies the prime triple. [Arithmetic interfaces](lean/Stone1/ExternalInputs.lean) · [ABHS, Proposition 3.1](https://arxiv.org/pdf/2501.18774)
- **Heights, shifts, and squaring (§§4–6).** The section files check individual height inequalities, valuation arguments, and identities for the squaring construction. The Lean height assumptions include the §4 pullback to the chosen polynomial tube. The passage from these results to an existential squaring predicate for the actual marked curve is part of the manuscript. [Height pullback](lean/Stone1/Sec4_ContactPullback.lean) · [Squaring soundness](lean/Stone1/Sec6_SquaringSoundness.lean)
- **Native integers (§7).** Lean proves the local recognition argument under its height and witness hypotheses. A certified rational-field instance uses Mathlib’s logarithmic height, prime ideals, and the 2-adic valuation. It accepts $0$ and $1$ and rejects $1/2$. Constructing the witnesses for every $K$ and expressing the predicate by field equations are further steps in the manuscript. [Recognition lemma](lean/Stone1/Sec7_NativeIntegerP0.lean) · [Rational instance](lean/Stone1/Sec7_NativeIntegerExample.lean)
- **Undecidability reduction (§7).** Given a fixed defining polynomial over $\mathbb{Z}$, a compiler translates each integer-polynomial problem into one polynomial over $K$. Lean checks the compiler’s semantics, primitive recursiveness, and the transfer of undecidability from the integer problem. The final theorem takes $D_K$ and classical integer undecidability as hypotheses. [Polynomial compiler](lean/Stone1/Sec7_IntegerReduction.lean) · [Computability proof](lean/Stone1/Sec7_IntegerReductionComputable.lean)

The aggregate declarations and their hypotheses can be inspected in [MainTheorem.lean](lean/Stone1/MainTheorem.lean).

## Inputs and related work

- Jaswal’s Theorem 1.6 supplies the height estimate for $\sqrt 3\notin K$. Theorem 10.2 gives the two-prime version for $\sqrt 3\in K$. [Jaswal, Hexagon 2611.01058v2](https://hexagonmath.org/pdf/2611.01058v2)
- Bhargava and Burungale’s Lemma 2.2 supplies rational witnesses for the completeness direction in §5.4. [Bhargava–Burungale, arXiv:2611.16130v2](https://arxiv.org/html/2611.16130v2#S2)
- Jaswal’s separate November 28 preprint gives the conclusion for every real quadratic field and a family of biquadratic fields. The present manuscript treats totally real fields of arbitrary degree, including non-Galois fields. [Jaswal, *ℤ is Diophantine in every real quadratic field*](https://doi.org/10.5281/zenodo.24619052)

## Build

From the repository root, run `cd lean && lake build` to check the Lean project using its pinned Lean and Mathlib revisions. Run `cd paper && tectonic -X compile totally-real-h10.tex` to rebuild the PDF.
