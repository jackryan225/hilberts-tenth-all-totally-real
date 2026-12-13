# A Diophantine definition of the integers in every fixed totally real number field

Jack Ryan (`therealjackryan14@gmail.com`) · December 1, 2026  
**DOI:** [10.5281/zenodo.24714354](https://doi.org/10.5281/zenodo.24714354) ([Zenodo record](https://zenodo.org/records/24714354))  
**MSC 2020:** Primary 11U05; Secondary 11G05, 11R80, 03D35

This repository contains a manuscript, reproducible computational examples, and a partial Lean 4 formalization. Building on the odd-contact height estimates of Manvir Jaswal (Hexagon 2611.01058v2, Thms. 1.6 & 10.2) and the rational sufficiency direction of Bhargava–Burungale’s Lemma 2.2 (arXiv:2611.16130v2), the manuscript proves Theorem 1.1 with no unproven conjectures. For an arbitrary totally real field, the manuscript supplies the full construction. The final Lean theorem, `Wave4_FinalAssembly.theorem_1_1_full_master` (combining `theorem_1_1_master` and `theorem_1_1_degree_four_subrings_master`), derives the Lean statement of Theorem 1.1 and its degree-four, all-unital-subrings form for every totally real number field from two explicit hypotheses: the frozen interface `External.ExternalInputs` (the cited theorems and classical theorems absent from Mathlib) and `ResidualClassicalGlue K` (three arithmetic steps of §§2–7 not yet derived in Lean). It is therefore not by itself a machine-checked proof of Theorem 1.1; see [What Lean checks](#what-lean-checks). On the branch `eliminate-glue-dec2026`, `Wave6_FinalIntegration.theorem_1_1_wave6_reduced_full` replaces `ResidualClassicalGlue K` by the narrower hypothesis `ReducedResidualGlue K s X`; it is still conditional. See [Glue-elimination wave (December 2026)](#glue-elimination-wave-december-2026). [Manuscript PDF](paper/totally-real-h10.pdf) · [LaTeX source](paper/totally-real-h10.tex)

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

The final integer-coefficient polynomial reduction and undecidability transfer can be inspected in [MainTheorem.lean](lean/TotallyRealH10/MainTheorem.lean). Every module in the repository uses zero `sorry`, zero `native_decide` and zero custom axioms (standard Lean foundations `[propext, Classical.choice, Quot.sound]` only). The sweep [`lean/Check/AxiomsSweep.lean`](lean/Check/AxiomsSweep.lean) checks this for all 4,329 declarations of the project modules (3,114 on `main`), and `lake env leanchecker TotallyRealH10` re-checks the compiled library with Lean's independent kernel checker.

## Glue-elimination wave (December 2026)

Branch `eliminate-glue-dec2026` adds 11 Lean modules (11,649 lines, 410 theorems/lemmas, 1,215 kernel declarations) on top of `main`. `main` at `0b72390` is the Stone 1 baseline and is untouched: no pre-existing Lean module and no file under `paper/` differs from it (`git diff main -- paper/ lean/TotallyRealH10/Wave4_FinalAssembly.lean` is empty; the only modified tracked files are `README.md`, `lean/TotallyRealH10.lean` and `lean/Check/AxiomsSweep.lean`).

**The result is still conditional.** [`Wave6_FinalIntegration.lean`](lean/TotallyRealH10/Wave6_FinalIntegration.lean) proves

```
theorem_1_1_wave6_reduced_full :
  ExternalInputs → ReducedResidualGlue K s X →
    Theorem1_1_Statement K ∧ (one F_K ∈ ℤ[X, W] defining ℤ in every unital subring R ⊆ K)
                           ∧ (one D₄ of total degree ≤ 4 with the same property)
```

for every totally real number field `K` and every `s` with `¬ IsSquare (s : K)` (one exists by `Sec2_FieldSetupGenuine.exists_fieldSetup`). The uniform polynomial `F_K` comes from `AllFields_UniformSubrings.uniform_subring_polynomial_of_isDiophantine_all_fields`, which holds for every number field. `ReducedResidualGlue K s X` is a hypothesis. Lean does not prove that it holds for any `K`, so this is not a machine-checked proof of Theorem 1.1.

### Before and after

`main` assumes `ResidualClassicalGlue K` (three bridge fields on a carrier supplied as data). This branch assumes `ReducedResidualGlue K s X` (four fields on the Proposition 2.2 carrier, which Lean builds).

| `ResidualClassicalGlue` on `main` | Proved on this branch from Mathlib and `ExternalInputs` | Still assumed (`ReducedResidualGlue`) |
|---|---|---|
| `carrier`, `ιb`, `basis` (data) | The carrier `carrierProp22` over $F=K(\sqrt s,\zeta_3)$ with $B=\rho m_1n_1l_1$, built by `step1_prop22` from ABHS on the paper's two-factor CRT residues modulo $C=54p_*\lvert N\rho\rvert$ (this corrects the Wave 3 Step 1, which did not split $p_*$); the basis `fieldBasisProp22` | `datum : Prop22Datum` (Proposition 2.2): a prime $p_*\equiv1 \pmod{24}$, an unramified degree-one place $\mathfrak a\mid p_*$, and $\rho$ with single-place mark at $\mathfrak a$, $S(\rho)$ finite-dimensional and $\dim S(\rho)\le1$ |
| `cmRankOne` (Theorem 2.3) | `PrimeToThreeTorsionFree` and `PrimeToSixTorsionFree` from `FormalLogIntegrality` (`primeToThreeTorsionFree_prop22`: no point of prime order $p\ne3$, by the ramified cubic extension $F(B^{1/3})$ at the two places $(m_1),(n_1)$); $r_0\ge1$ from two-place cubic reciprocity (`not_localCube_rho_at_m1`); `selmerUpperBound_prop22`; rank two (`step2_rank_two_prop22`); the passage to the $\mathbb Z[\zeta_3]$-basis of $[3]E_B(F)$ (`cmRankOne_prop22`) | `selmerBridge : SelmerReciprocityBridge` (Lemma 2.1): for each Step 1 output, a `LocalLineSelmerSetup` at the three terminal places with `L.S = S(ρ)`, `L.S' = S(B)`, $S(B)$ finite-dimensional, coordinate 0 detecting local cubes at $(m_1)$, and the reciprocity relation $\langle \mathrm{ev}\,g,\nu\,g'\rangle=0$ |
| `tubeGate` (Theorem 6.2 premises: `dioph`, `sound`, `shift`) | `dioph`: `sq_diophK`, for every tube, every `e`, `M₀` and every base point; the tube itself: `genuineHeightTube : HeightTube (ofNumberField K)` with every field proved; `sound`: `sq_sound_of_normDescent`, given `NormDescent`; the premise is needed on CM-compatible bases only (`theorem_6_2_bridge_cm`) | `tubeGate`: `NormDescent` (odd-contact norm bounded by $C(N(z)+N(w))$ for $w\ne z^2$) and `CommonShiftComplete` (Proposition 5.4 common-shift completeness at every scale `M₀`) |
| `recognition` (Theorem 7.1 premises: a whole `RecognitionPremise`) | `RecognitionPremise` is constructed (`loc_dioph`, `loc_sound`, `loc_complete`) from the 27 fields of `RecognitionInputs`. Of those: 12 (`p0`, `two_le_p0`, `S`, `S_card`, `S_norm`, `SF`, `SF_above`, `SF_good`, `SF_all` by Chebotarev for the Galois closure of $K/\mathbb Q$; `c0`, `c0_ne`, `c0_ker` by pigeonhole on the residue ring); the test `OneTest` with `oneTest_dioph`; `CH`, `κ`, `CH_nonneg`, `κ_nonneg` and `test_sound` (`oneTest_sound`), given `LocalNormGate` | `recognition`: `LocalNormGate` (determinant-norm decomposition on $K_w\otimes_{\mathbb Q}F$), `OneTestComplete` (the field `test_complete`), the quaternion data `qa`, `qb`, `q_ne`, `q_nonreal`, `q_ram` (an algebra ramified exactly above the split prime $p_0$), and `rel_re` (the index relation of §7.2(1) is recursively enumerable) |

Three further points about scope:

- `Wave5_MahlerDegreeFour` proves the full Lemma 5.1 bound $[F:K]\,h(x)\le h(1:c_1:\dots:c_m)+\tfrac12\log(m+1)$, in particular $4\,h(x)$ for $[F:K]=4$. The capstone does not use it: `sq_sound_of_normDescent` needs only the coefficient-one bound of `Sec5_MahlerLiftGenuine`. Likewise `Wave5_SelmerAndFrobenius` and `Wave5_CMRankOneElimination` are audited but not on the capstone's dependency path, because `Wave6_CarrierProp22Fix` proves its own Selmer and torsion statements.
- `AllFields_Sec3_ABCOddContact` (§3 over every number field, from `SharpHigherABC` and truncated Vojta as explicit hypotheses) is imported in `TotallyRealH10.lean` and audited. It is independent of the capstone.
- The fields `tubeGate` and `recognition` are quantified over every Step 1 output $(t_*,m_1,n_1,l_1)$, because ABHS produces the terminal triple existentially.

### Modules added

| Module | Lines | Theorems/lemmas |
|---|---:|---:|
| [`Wave5_MahlerDegreeFour`](lean/TotallyRealH10/Wave5_MahlerDegreeFour.lean) | 787 | 38 |
| [`Wave5_CMRankOneElimination`](lean/TotallyRealH10/Wave5_CMRankOneElimination.lean) | 686 | 25 |
| [`Wave5_SelmerAndFrobenius`](lean/TotallyRealH10/Wave5_SelmerAndFrobenius.lean) | 909 | 39 |
| [`Wave5_TubeGateElimination`](lean/TotallyRealH10/Wave5_TubeGateElimination.lean) | 1,031 | 77 |
| [`Wave5_RecognitionElimination`](lean/TotallyRealH10/Wave5_RecognitionElimination.lean) | 791 | 25 |
| [`Wave6_CarrierProp22Fix`](lean/TotallyRealH10/Wave6_CarrierProp22Fix.lean) | 3,042 | 55 |
| [`Wave6_GenuineHeightTubeAndTest`](lean/TotallyRealH10/Wave6_GenuineHeightTubeAndTest.lean) | 1,200 | 36 |
| [`Wave6_RecognitionDischarge`](lean/TotallyRealH10/Wave6_RecognitionDischarge.lean) | 647 | 23 |
| [`Wave6_FinalIntegration`](lean/TotallyRealH10/Wave6_FinalIntegration.lean) | 415 | 9 |
| [`AllFields_UniformSubrings`](lean/TotallyRealH10/AllFields_UniformSubrings.lean) | 1,134 | 31 |
| [`AllFields_Sec3_ABCOddContact`](lean/TotallyRealH10/AllFields_Sec3_ABCOddContact.lean) | 1,007 | 52 |
| **Total** | **11,649** | **410** |

Whole library on this branch: 62 modules (58 in `TotallyRealH10`, 4 in `EtaleNorm`), 31,205 lines, 1,401 theorems/lemmas, 4,329 kernel declarations. On `main`: 51 modules, 19,545 lines, 991 theorems/lemmas, 3,114 kernel declarations.

### Verification on this branch

```bash
cd lean
lake build TotallyRealH10                     # 8,986 jobs, no errors, no warnings
lake env lean Check/AxiomsSweep.lean          # 4,329 declarations, violations: 0
lake env leanchecker TotallyRealH10           # independent kernel re-check, exit 0
grep -rnE '\b(sorry|admit|native_decide|axiom)\b' TotallyRealH10 Check   # comments and the sweep's own messages only
git diff main -- ../paper/                    # empty
```

The sweep fails if any of the 11 modules above is missing from the environment, and reports `axioms used: [Quot.sound, Classical.choice, propext]; violations: 0`.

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
- **Build the Lean 4 formalization** (62 modules: 58 in `TotallyRealH10`, 4 in `EtaleNorm`; 31,205 lines; 1,401 theorems/lemmas; 4,329 kernel declarations; zero `sorry`, zero `native_decide`, zero custom axioms; 8,986 build jobs, using the pinned Lean `v4.34.1` and Mathlib revisions):
  ```bash
  cd lean && lake build
  ```
- **Full axiom sweep** (calls `Lean.collectAxioms` on every declaration of the project modules and fails on any axiom outside `[propext, Classical.choice, Quot.sound]`, or if a Wave 5 / Wave 6 / `AllFields_*` module is not imported):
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
  #print axioms TotallyRealH10.Wave6_FinalIntegration.theorem_1_1_wave6_reduced_full
  #print axioms TotallyRealH10.Wave6_FinalIntegration.uniform_subring_polynomial_wave6_reduced
  #print axioms TotallyRealH10.Wave6_CarrierProp22Fix.cmRankOne_prop22
  #print axioms TotallyRealH10.Wave6_GenuineHeightTubeAndTest.genuineHeightTube
  #print axioms TotallyRealH10.MainTheorem.polynomial_and_undecidability_of_native_definition
  #print axioms TotallyRealH10.MainTheorem.hilbert_tenth_undecidable_of_diophantine_Z
  #print axioms TotallyRealH10.MainTheorem.toyFakeField_not_genuine
  #print axioms TotallyRealH10.Sec7_NumberFieldRecognition.eq_integer_of_split_fibre
  EOF
  ```

## License

- Lean 4 formalization (`lean/`) and computational examples (`examples/`): **MIT License** (see [`LICENSE`](LICENSE)).
- Manuscript (`paper/`): **CC BY 4.0** (see [`LICENSE`](LICENSE)).
