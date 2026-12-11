# A Diophantine definition of the integers in every fixed totally real number field

Jack Ryan (`therealjackryan14@gmail.com`) · December 1, 2026  
**DOI:** [10.5281/zenodo.24714354](https://doi.org/10.5281/zenodo.24714354) ([Zenodo record](https://zenodo.org/records/24714354))  
**MSC 2020:** Primary 11U05; Secondary 11G05, 11R80, 03D35

This repository contains a manuscript, reproducible computational examples, and a partial Lean 4 formalization. Building on the odd-contact height estimates of Manvir Jaswal (Hexagon 2611.01058v2, Thms. 1.6 & 10.2) and the rational sufficiency direction of Bhargava–Burungale’s Lemma 2.2 (arXiv:2611.16130v2), the manuscript proves Theorem 1.1 with no unproven conjectures. For an arbitrary totally real field, the manuscript supplies the full construction. The final Lean theorem, `Wave4_FinalAssembly.theorem_1_1_full_master` (combining `theorem_1_1_master` and `theorem_1_1_degree_four_subrings_master`), derives the Lean statement of Theorem 1.1 and its degree-four, all-unital-subrings form for every totally real number field from two explicit hypotheses: the frozen interface `External.ExternalInputs` (the cited theorems and classical theorems absent from Mathlib) and `ResidualClassicalGlue K` (three arithmetic steps of §§2–7 not yet derived in Lean). It is therefore not by itself a machine-checked proof of Theorem 1.1; see [What Lean checks](#what-lean-checks). [Manuscript PDF](paper/totally-real-h10.pdf) · [LaTeX source](paper/totally-real-h10.tex)

## The theorem in the manuscript

For each fixed totally real number field $K$, there exist an integer $r\ge1$ and a polynomial $D_K\in\mathbb Z[X,Y_1,\ldots,Y_r]$ such that for every $x\in K$,

$$
x\in\mathbb Z \quad\Longleftrightarrow\quad
\exists\,\mathbf y\in K^r,\quad D_K(x,\mathbf y)=0.
$$

The witnesses range over the field $K$. The theorem implies undecidability of Hilbert’s tenth problem over $K$ for input polynomials with integer coefficients.

## For a first reading

**The global rank step is Theorem 2.3.** Proposition 2.2 constructs a coefficient $\rho$ with a one-dimensional isogeny Selmer group while preserving its mark at $p_*$. In §2.4 the prime triple changes the local conditions at three fresh primes. Lemma 2.1 gives the upper bound of two, and the marked torsion point and the explicit point $P_*$ give two independent classes. This is the shortest part of the manuscript on which feedback from a descent specialist would bear directly on the all-fields claim.

For the base field $K=\mathbb Q$, an explicit example checks the rank over the entire quartic auxiliary field. Four cubic residue characters bound the Selmer dimension by two, and two point classes attain the bound. The PARI/GP calculation also checks the mark at 241, the exact torsion, and the squaring congruence for a true and a false pair of indices at all four places over 601. [Calculation and proof](examples/marked_rank_one.md)

**The transfer to squaring is Theorem 6.2.** Proposition 5.2 supplies a passing group at each local component. The proof in §6.2 uses the two truncated-logarithm ratios to recover the CM indices modulo a prime power, then uses the height bound to force equality. Remark 3.2 gives a local computation over a non-Galois cubic field. Running `python3 examples/marked_cubic.py` checks the single-place mark and compares the predicted twist with independent point counts at all twelve places above 1249. The global Selmer calculation is a separate argument. [Reproducible computation](examples/marked_cubic.py)

## What Lean checks

- **Final assembly.** [`Wave4_FinalAssembly.lean`](lean/TotallyRealH10/Wave4_FinalAssembly.lean) proves `theorem_1_1_master : ExternalInputs → ResidualClassicalGlue K → Theorem1_1_Statement K` and `theorem_1_1_degree_four_subrings_master` (combined in `theorem_1_1_full_master`: one $D_4$ of total degree $\le 4$ defining $\mathbb Z$ in $K$ and in every unital subring of $K$, with integer witnesses) for every totally real `K` in Mathlib's sense. It also proves Proposition 4.1 on the Daans tube from `ExternalInputs` alone (`prop_4_1_tube_unconditional`): the local symbol $(-1,b)_w=-1$ is proved in [`Sec4_QuaternionRamification.lean`](lean/TotallyRealH10/Sec4_QuaternionRamification.lean) from Mathlib.
  - `External.ExternalInputs` ([`External.lean`](lean/TotallyRealH10/External.lean), frozen): DPRM, Green–Tao, Bhargava–Burungale Lemma 2.2 (converse), Daans Thm. 5.1 and Lemma 5.2, ABHS Prop. 3.1, Jaswal Thms. 1.6, 10.2 and Lemmas 3.1, 10.3; Chebotarev, primes in ray classes, Mordell–Weil, Néron–Tate heights, the 3-isogeny Kummer map, local duality, cubic reciprocity, formal-logarithm integrality.
  - `ResidualClassicalGlue K`: for one marked carrier $E_B/F$, (i) the explicit $\mathbb Z[\zeta_3]$-rank-one basis of $[3]E_B(F)$ (Theorem 2.3; Lean derives $\operatorname{rank}_{\mathbb Z}E_B(F)=2$ from the Selmer bound taken as a hypothesis), (ii) the premises of Theorem 6.2 (Diophantine presentation, soundness and common-shift completeness of the squaring test), (iii) the premises of Theorem 7.1 (the local part of $\mathrm{Nat}_K$ and its completeness at integers).
- **Pure-Mathlib modules (no hypotheses from either structure).** `Sec2_FieldSetupGenuine` (§2.1 field setup and CRT mark), `Sec2_SelmerLinearAlgebra`, `Sec4_QuaternionRamification`, `Sec4_TubeArithmetic` (Prop. 4.1 with Jaswal's estimate as an explicit hypothesis), `Sec5_BBGateCertificate`, `Sec5_MahlerLiftGenuine`, `Sec6_ZinEisenstein` (Prop. 6.3), `Sec6_EllipticDiophantine`, `Sec7_NumeratorIdealNorm`, `Sec7_DegreeFourAndSubrings` (BB Prop. 4.3).
- **Derivations from `ExternalInputs`.** `Wave3_TubeAndGate` (Prop. 4.1 tube, Prop. 5.4 common shift), `Wave3_CarrierAndFrobenius` (Theorem 2.3 Step 1; rank two from the Selmer bound; Prop. 3.1 from a split-fibre input and a Kummer–Chebotarev datum), `Wave3_FormalLogAndHeight` (CM Néron–Tate scaling, Theorem 6.2 height contradiction, formal-group depth for Theorem 7.1), `Wave3_SquaringAndRecognition` (Pell plug-in, DPRM pullback, Theorems 6.2/7.1 bridges).
- **Determinant norms.** The norm library proves base change and local product identities, including divisibility from one component of an everywhere integral tuple. These results use standard Lean foundations. [Norm theorems](lean/EtaleNorm.lean)
- **Marked curve and rank (§2).** On the actual group of points of $y^2+By=x^3$, Lean builds the Eisenstein-integer action from the CM rotation and counts the three points in the kernel of $1-\zeta_3$. It derives additive rank two from a Selmer upper bound and the two terminal valuation vectors. `Wave3_CarrierAndFrobenius` builds the descent map from the imported Kummer map and computes the terminal vectors on the genuine carrier over $K(\sqrt s,\zeta_3)$; the Selmer upper bound remains a hypothesis. [Isogeny and rank proof](lean/TotallyRealH10/Sec2_CyclotomicDescent.lean)
- **Detecting primes and heights (§§3–4).** Lean derives cubic-class independence from separated marked valuations. At a place where the required rational differences are units, it proves that every positive odd contact in Jaswal’s source coordinate gives positive odd valuation of the pullback polynomial. Jaswal’s height estimates are imported through `ExternalInputs`; the positive-density detecting-prime set is derived from Chebotarev under a residual Kummer–Chebotarev datum. [Cubic classes](lean/TotallyRealH10/Sec3_MarkedDetection.lean) · [Contact pullback](lean/TotallyRealH10/Sec4_NumberFieldPullback.lean)
- **Determinant gate and squaring (§§5–6).** Given a local tensor decomposition and compatible valuations, the square equation forces a passing group in each factor. The development defines the squaring test on curve points with its actual tensor norm, and proves how to expand finite-extension equations in base-field coordinates. The equivalence between this test and squaring of the CM indices remains a paper argument. [Local gate](lean/TotallyRealH10/Sec5_GateNormAssembly.lean) · [Curve predicate](lean/TotallyRealH10/Sec6_MarkedSquaring.lean) · [Coordinate equations](lean/TotallyRealH10/Sec6_FieldRestriction.lean)
- **Native integers (§7.1–2).** Lean proves the split-prime height squeeze over number fields and constructs nonzero simultaneous witnesses in a finite family of finite-index subgroups of a supplied marked curve. A rational instance of the abstract recognition test accepts $0$ and $1$ and rejects $1/2$. Producing all elliptic and Diophantine certificates for arbitrary $K$ remains open in Lean. [Height squeeze](lean/TotallyRealH10/Sec7_NumberFieldRecognition.lean) · [Simultaneous multiples](lean/TotallyRealH10/Sec7_MarkedWitnesses.lean) · [Rational instance](lean/TotallyRealH10/Sec7_NativeIntegerExample.lean)
- **The defining polynomial and undecidability (§7.3).** Given a finite field-coefficient system defining the native integers, Lean produces a single integer-coefficient polynomial $D_K$ with at least one witness variable. A primitive element removes the field parameters even when $K$ is non-Galois. Sums of squares and denominator clearing give the final equation. The verified polynomial compiler then transfers classical integer undecidability to $K$. In `Wave4_FinalAssembly` the initial field-coefficient system is produced from `ExternalInputs` and `ResidualClassicalGlue K`. [Parameter elimination](lean/TotallyRealH10/Sec7_NumberFieldParameters.lean) · [Integer coefficients](lean/TotallyRealH10/Sec7_IntegerCoefficients.lean) · [Computable reduction](lean/TotallyRealH10/Sec7_IntegerReductionComputable.lean)

The final integer-coefficient polynomial reduction and undecidability transfer can be inspected in [MainTheorem.lean](lean/TotallyRealH10/MainTheorem.lean). Every module in the repository uses zero `sorry`, zero `native_decide` and zero custom axioms (standard Lean foundations `[propext, Classical.choice, Quot.sound]` only). The sweep [`lean/Check/AxiomsSweep.lean`](lean/Check/AxiomsSweep.lean) checks this for all 3,114 declarations of the project modules, and `lake env leanchecker TotallyRealH10` re-checks the compiled library with Lean's independent kernel checker.

## Inputs and related work

- Jaswal’s Theorem 1.6 supplies the height estimate for $\sqrt 3\notin K$. Theorem 10.2 gives the two-prime version for $\sqrt 3\in K$. [Jaswal, Hexagon 2611.01058v2](https://hexagonmath.org/pdf/2611.01058v2)
- Bhargava and Burungale’s Lemma 2.2 supplies rational witnesses for the completeness direction in §5.4. [Bhargava–Burungale, arXiv:2611.16130v2](https://arxiv.org/html/2611.16130v2#S2)
- Jaswal’s separate November 28 preprint gives the conclusion for every real quadratic field and a family of biquadratic fields. The present manuscript treats totally real fields of arbitrary degree, including non-Galois fields. [Jaswal, *ℤ is Diophantine in every real quadratic field*](https://doi.org/10.5281/zenodo.24619052)

## Build & Verify

From the repository root:

- **Rebuild the manuscript PDF:**
  ```bash
  cd paper && tectonic -X compile totally-real-h10.tex
  ```
- **Run the reproducible computational examples:**
  ```bash
  python3 examples/marked_cubic.py
  gp -fq examples/marked_rank_one.gp
  ```
- **Build the Lean 4 formalization** (51 modules: 47 in `TotallyRealH10`, 4 in `EtaleNorm`; 19,545 lines; 991 theorems/lemmas; 3,114 kernel declarations; zero `sorry`, zero `native_decide`, zero custom axioms; 8,976 build jobs, using the pinned Lean `v4.34.1` and Mathlib revisions):
  ```bash
  cd lean && lake build
  ```
- **Full axiom sweep** (calls `Lean.collectAxioms` on every declaration of the project modules and fails on any axiom outside `[propext, Classical.choice, Quot.sound]`; about 2.5 minutes):
  ```bash
  cd lean && lake env lean Check/AxiomsSweep.lean
  ```
- **Independent kernel re-check** (`leanchecker`, shipped with the Lean toolchain):
  ```bash
  cd lean && lake env leanchecker TotallyRealH10
  ```
- **Spot axiom audit of the headline theorems:**
  ```bash
  cd lean && lake env lean --stdin <<'EOF'
  import EtaleNorm
  import TotallyRealH10
  #print axioms EtaleNorm.norm_at_place_congr_one
  #print axioms TotallyRealH10.Wave4_FinalAssembly.theorem_1_1_master
  #print axioms TotallyRealH10.Wave4_FinalAssembly.theorem_1_1_degree_four_subrings_master
  #print axioms TotallyRealH10.Wave4_FinalAssembly.prop_4_1_tube_unconditional
  #print axioms TotallyRealH10.MainTheorem.polynomial_and_undecidability_of_native_definition
  #print axioms TotallyRealH10.MainTheorem.hilbert_tenth_undecidable_of_diophantine_Z
  #print axioms TotallyRealH10.MainTheorem.toyFakeField_not_genuine
  #print axioms TotallyRealH10.Sec7_NumberFieldRecognition.eq_integer_of_split_fibre
  EOF
  ```

## License

- Lean 4 formalization (`lean/`) and computational examples (`examples/`): **MIT License** (see [`LICENSE`](LICENSE)).
- Manuscript (`paper/`): **CC BY 4.0** (see [`LICENSE`](LICENSE)).
