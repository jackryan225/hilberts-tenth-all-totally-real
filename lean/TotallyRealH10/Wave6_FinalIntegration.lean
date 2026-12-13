import TotallyRealH10.Wave5_MahlerDegreeFour
import TotallyRealH10.Wave5_CMRankOneElimination
import TotallyRealH10.Wave5_SelmerAndFrobenius
import TotallyRealH10.Wave5_TubeGateElimination
import TotallyRealH10.Wave5_RecognitionElimination
import TotallyRealH10.Wave6_CarrierProp22Fix
import TotallyRealH10.Wave6_GenuineHeightTubeAndTest
import TotallyRealH10.Wave6_RecognitionDischarge
import TotallyRealH10.AllFields_UniformSubrings

/-!
# Wave 6: final integration of the glue-elimination wave

`Wave4_FinalAssembly.ResidualClassicalGlue K` has three bridge fields (`cmRankOne`, `tubeGate`,
`recognition`). The Wave 5 and Wave 6 modules prove parts of each from Mathlib and
`External.ExternalInputs`. This module plugs those results together and states Theorem 1.1
from `External.ExternalInputs` and one explicit record of what is still assumed,
`ReducedResidualGlue K s X`.

## What is assembled

1. **Recognition** (`ReducedRecognitionInputs`, `recognitionPremise_of_reduced`).
   `Wave5_RecognitionElimination.RecognitionInputs` has 27 fields. Here
   * `p0, two_le_p0, S, S_card, S_norm, SF, SF_above, SF_good, SF_all` come from
     `Wave6_RecognitionDischarge.p0_fields` (Chebotarev for the Galois closure of `K / ℚ`);
   * `c0, c0_ne, c0_ker` come from `Wave6_RecognitionDischarge.c0_fields` (pigeonhole on the
     residue ring and the formal group);
   * `Test, test_dioph, CH, κ, CH_nonneg, κ_nonneg, test_sound` come from
     `Wave6_GenuineHeightTubeAndTest.recognition_test_fields` with `Test := OneTest T`, under
     the hypothesis `LocalNormGate`;
   * `test_complete` is the hypothesis `OneTestComplete T P`;
   * `qa, qb, q_ne, q_nonreal, q_ram` and `rel_re` stay hypotheses, now quantified over the
     split prime `p₀` that Chebotarev produces.
   `Wave5_RecognitionElimination.recognitionPremise_of_inputs` (`loc_dioph`, `loc_sound`,
   `loc_complete`) then gives `RecognitionPremise`.

2. **Tube/gate** (`ReducedTubeGateInputs`, `tubeGateArithmetic_of_reduced`). The Diophantine
   field of `TubeGateSquaringPremise` is `Wave5_TubeGateElimination.sq_diophK`. Its soundness
   field is `Wave6_GenuineHeightTubeAndTest.sq_sound_of_normDescent`, under the hypothesis
   `NormDescent`. Its shift field is the hypothesis `CommonShiftComplete`. The tube is
   `Wave6_GenuineHeightTubeAndTest.genuineHeightTube X`, every field of which is proved.

3. **CM rank one** (`SelmerReciprocityBridge`). On the Proposition 2.2 carrier
   `Wave6_CarrierProp22Fix.carrierProp22`, `cmRankOne_prop22` proves `ConcreteCMRankOne` with
   no torsion hypothesis and with `r₀ ≥ 1` proved. Its hypotheses are a `Prop22Datum` and a
   `LocalLineSelmerSetup` with the reciprocity relation `⟨ev g, ν g'⟩ = 0`.

4. **Capstone** (`natIntegers_isDiophantine_wave6_reduced`, `theorem_1_1_wave6_reduced`,
   `uniform_subring_polynomial_wave6_reduced`, `theorem_1_1_wave6_reduced_full`). The assembly
   uses `Wave5_TubeGateElimination.natIntegers_isDiophantine_of_squaringOnLambda`, which asks for
   the tube/gate and recognition premises on CM-compatible bases only, and
   `AllFields_UniformSubrings.uniform_subring_polynomial_of_isDiophantine_all_fields`, which
   gives one `F_K ∈ ℤ[X, W]` defining `ℤ` in every unital subring of `K`.

## What is still assumed (`ReducedResidualGlue K s X`)

* `datum : Prop22Datum K s X.classical.kummerMap` — Proposition 2.2: a prime
  `p_* ≡ 1 (mod 24)`, an unramified degree-one place `a ∣ p_*`, and `ρ` with single-place mark
  at `a`, `S(ρ)` finite-dimensional and `dim S(ρ) ≤ 1`;
* `selmerBridge : SelmerReciprocityBridge X datum` — the local-line Selmer setup for
  `S(ρ), S(B)` at the three terminal places, finiteness of `S(B)`, and the reciprocity relation;
* `tubeGate` — `NormDescent` and `CommonShiftComplete` on CM-compatible bases;
* `recognition` — `LocalNormGate`, `OneTestComplete`, the quaternion data `qa, qb, q_ram` and
  `rel_re` on CM-compatible bases.

The modules `Wave5_MahlerDegreeFour` (the `[F:K] · h(x)` Mahler bound),
`Wave5_SelmerAndFrobenius` and `Wave5_CMRankOneElimination` are imported and audited, but the
capstone does not depend on them: `Wave6_GenuineHeightTubeAndTest.sq_sound_of_normDescent` uses
the coefficient-one bound of `Sec5_MahlerLiftGenuine`, and `Wave6_CarrierProp22Fix` proves its
own Selmer and torsion statements.

No `sorry`, no `admit`, no `native_decide`, no custom `axiom`.
-/

set_option autoImplicit false

namespace TotallyRealH10.Wave6_FinalIntegration

open NumberField IsDedekindDomain
open TotallyRealH10 TotallyRealH10.External
open TotallyRealH10.Sec2_FieldSetupGenuine
open TotallyRealH10.Sec2_MarkedCurvePoints
open TotallyRealH10.Sec2_SelmerLinearAlgebra
open TotallyRealH10.Sec3_MarkedDetection
open TotallyRealH10.Sec6_EllipticDiophantine TotallyRealH10.Sec6_MarkedSquaring
open TotallyRealH10.Wave3_CarrierAndFrobenius
open TotallyRealH10.Wave3_SquaringAndRecognition
open TotallyRealH10.Wave5_RecognitionElimination (RecognitionInputs NatRel rhoE xE
  recognitionPremise_of_inputs)
open TotallyRealH10.Wave5_TubeGateElimination (TubeGateArithmetic SquaringOnLambda
  squaringOnLambda_of_arithmetic natIntegers_isDiophantine_of_squaringOnLambda)
open TotallyRealH10.Wave6_GenuineHeightTubeAndTest (genuineHeightTube OneTest OneTestComplete
  LocalNormGate NormDescent recognition_test_fields tubeGateArithmetic_of_normDescent)
open TotallyRealH10.Wave6_CarrierProp22Fix (Prop22Datum Prop22TerminalTripleSpec carrierProp22
  selmerSubmodule step1_prop22 cmRankOne_prop22 fieldBasisProp22)
open TotallyRealH10.AllFields_UniformSubrings (DefinesIntegersInRing
  uniform_subring_polynomial_of_isDiophantine_all_fields)

/-! ## 1. Recognition: the undischarged fields of `RecognitionInputs` -/

section Recognition

variable {K : Type} [Field K] [NumberField K]

/-- `ρ_E` of `Wave5_RecognitionElimination` is `rho` of `Sec6_MarkedSquaring`. -/
theorem rhoE_eq_rho (E : MarkedCarrier (ofNumberField K)) (W : E.points) :
    rhoE E W = rho W := by
  cases W <;> rfl

/-- **The fields of `Wave5_RecognitionElimination.RecognitionInputs` that are still assumed**,
for the test `OneTest T` on a height tube `T`.

* `quat`: for every large prime `p₀` that splits completely in `K` and at whose fibre `S_F` in
  `F` the curve has good reduction (`v(B) = v(3) = 1`), there is a quaternion algebra
  `[qa, qb)_F`, nonreal, ramified exactly at `S_F` (Albert–Brauer–Hasse–Noether). These are
  the fields `qa, qb, q_ne, q_nonreal, q_ram`.
* `rel_re`: the index relation `NatRel` of §7.2(1) is recursively enumerable, for the fibre of
  any prime.
* `localNormGate`: the determinant-norm decomposition on `K_w ⊗_ℚ F` outside a finite set of
  places (used for `test_sound`).
* `oneTestComplete`: Proposition 5.4 on a finite-index subgroup (the field `test_complete`).

The 12 fields `p0, two_le_p0, S, S_card, S_norm, SF, SF_above, SF_good, SF_all, c0, c0_ne,
c0_ker` and the 7 fields `Test, test_dioph, CH, κ, CH_nonneg, κ_nonneg, test_sound` do not
appear: they are proved in `nonempty_recognitionInputs`. -/
structure ReducedRecognitionInputs (T : HeightTube (ofNumberField K))
    (E : MarkedCarrier (ofNumberField K)) [NumberField E.F] (P : E.points) : Prop where
  quat : ∃ N : ℕ, ∀ (p0 : ℕ) (SF : Finset (External.Place E.F)), p0.Prime → N < p0 →
    (∃ S : Finset (External.Place K), S.card = Module.finrank ℚ K ∧
      ∀ w ∈ S, w.asIdeal.absNorm = p0) →
    (∀ l : External.Place E.F, l ∈ SF ↔ (p0 : 𝓞 E.F) ∈ l.asIdeal) →
    (∀ l ∈ SF, l.valuation E.F E.B = 1 ∧ l.valuation E.F (3 : E.F) = 1) →
    ∃ qa qb : E.F, (1 + 4 * qa) * qb ≠ 0 ∧ DaansNonreal qa qb ∧
      ∀ l : External.Place E.F, DaansRamified qa qb l ↔ l ∈ SF
  rel_re : ∀ (p0 : ℕ) (SF : Finset (External.Place E.F)), p0.Prime →
    (∀ l : External.Place E.F, l ∈ SF ↔ (p0 : 𝓞 E.F) ∈ l.asIdeal) →
    ∀ D d1min : ℕ, IntREPred (NatRel E P SF D d1min)
  localNormGate : ∃ S : Finset (External.Place K), LocalNormGate E S
  oneTestComplete : OneTestComplete T P

variable {E : MarkedCarrier (ofNumberField K)} [NumberField E.F]
  {ιb : Type*} [Fintype ιb]

/-- **`RecognitionInputs` from the reduced inputs.** The prime `p₀`, its split places `S` and
the fibre `S_F` come from `Wave6_RecognitionDischarge.p0_fields`; the multiple `c₀` from
`Wave6_RecognitionDischarge.c0_fields`; the test, its Diophantine presentation, the constants
and the soundness from `Wave6_GenuineHeightTubeAndTest.recognition_test_fields`. -/
theorem nonempty_recognitionInputs (X : ExternalInputs) (T : HeightTube (ofNumberField K))
    (b : Module.Basis ιb (ofNumberField K).carrier E.F) (P : E.points)
    (R : ReducedRecognitionInputs T E P) : Nonempty (RecognitionInputs E b P) := by
  obtain ⟨N, hquat⟩ := R.quat
  obtain ⟨p0, hp0, hN, h2, ⟨S, hS, hSn⟩, SF, hSFa, hSFg, hSFall⟩ :=
    Wave6_RecognitionDischarge.p0_fields X E N
  have hiff : ∀ l : External.Place E.F, l ∈ SF ↔ (p0 : 𝓞 E.F) ∈ l.asIdeal :=
    fun l => ⟨hSFa l, hSFall l⟩
  obtain ⟨qa, qb, hne, hnr, hram⟩ := hquat p0 SF hp0 hN ⟨S, hS, hSn⟩ hiff hSFg
  obtain ⟨c0, hc0, hker⟩ := Wave6_RecognitionDischarge.c0_fields X E SF hSFg P
  obtain ⟨S', hS'⟩ := R.localNormGate
  obtain ⟨Test, CH, κ, hdio, hCH, hκ, hsound, hcomplete⟩ :=
    recognition_test_fields b T S' hS' P R.oneTestComplete
  exact ⟨{
    p0 := p0
    two_le_p0 := h2
    S := S
    S_card := hS
    S_norm := hSn
    SF := SF
    SF_above := hSFa
    SF_good := hSFg
    SF_all := hSFall
    qa := qa
    qb := qb
    q_ne := hne
    q_nonreal := hnr
    q_ram := hram
    Test := Test
    test_dioph := hdio
    CH := CH
    κ := κ
    CH_nonneg := hCH
    κ_nonneg := hκ
    test_sound := fun ξ P' hP' hT => by
      obtain ⟨Tw, L, h1, h2, h3, h4⟩ := hsound ξ P' hP' hT
      exact ⟨Tw, L, h1, h2, fun p hp => by simpa only [rhoE_eq_rho] using h3 p hp, h4⟩
    test_complete := hcomplete
    c0 := c0
    c0_ne := hc0
    c0_ker := hker
    rel_re := R.rel_re p0 SF hp0 hiff }⟩

/-- **`RecognitionPremise` (Theorem 7.1 premises) from the reduced inputs.** -/
noncomputable def recognitionPremise_of_reduced (X : ExternalInputs)
    {T : HeightTube (ofNumberField K)} (b : Module.Basis ιb (ofNumberField K).carrier E.F)
    {P Q : E.points} (hB : CMBasis E P Q) (R : ReducedRecognitionInputs T E P) :
    RecognitionPremise E b P :=
  recognitionPremise_of_inputs X hB (Classical.choice (nonempty_recognitionInputs X T b P R))

end Recognition

/-! ## 2. Tube/gate: the undischarged arithmetic of `TubeGateSquaringPremise` -/

section TubeGate

variable {K : Type} [Field K] [NumberField K] {E : MarkedCarrier (ofNumberField K)}
  [NumberField E.F]

/-- **§5 common-shift completeness at every scale** (Proposition 5.4 with the
Frobenius-detecting primes of Proposition 3.1): for every `M₀ > 0` and `z ≠ 0` there is a
rational shift `ξ` such that every `ξ + a`, `a` a common-shift offset of `([z]P, [z²]P)`,
passes the single-shift test. -/
def CommonShiftComplete (T : HeightTube (ofNumberField K)) (e : ℕ) (P Q : E.points) : Prop :=
  ∀ M0 : ℕ, 0 < M0 → ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
    ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
      SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T (algebraMap ℚ K (ξ + a))

/-- **The parts of `TubeGateSquaringPremise` that are still assumed**, on a height tube `T`:
for some truncation order `e`, the norm descent `NormDescent T e P Q` and the common-shift
completeness `CommonShiftComplete T e P Q`. -/
def ReducedTubeGateInputs (T : HeightTube (ofNumberField K)) (P Q : E.points) : Prop :=
  ∃ e : ℕ, NormDescent T e P Q ∧ CommonShiftComplete T e P Q

/-- **`TubeGateArithmetic` from the reduced inputs**, on a CM-compatible basis.
Soundness of `Sq` is `Wave6_GenuineHeightTubeAndTest.sq_sound_of_normDescent`. -/
theorem tubeGateArithmetic_of_reduced (X : ExternalInputs) (T : HeightTube (ofNumberField K))
    {P Q : E.points} (hζ : E.zeta ^ 2 + E.zeta + 1 = 0) (hB : CMBasis E P Q)
    (hCM : Wave5_TubeGateElimination.CMCompatible E P Q)
    (h : ReducedTubeGateInputs T P Q) : TubeGateArithmetic E P Q := by
  obtain ⟨e, hD, hs⟩ := h
  exact tubeGateArithmetic_of_normDescent X T e P Q hζ hB.2.1 hCM hD hs

/-- **`SquaringOnLambda` (the semantic content of Theorem 6.2) from the reduced inputs.** -/
theorem squaringOnLambda_of_reduced (X : ExternalInputs) (T : HeightTube (ofNumberField K))
    {P Q : E.points} (hζ : E.zeta ^ 2 + E.zeta + 1 = 0) (hB : CMBasis E P Q)
    (hCM : Wave5_TubeGateElimination.CMCompatible E P Q)
    (h : ReducedTubeGateInputs T P Q) : SquaringOnLambda E P Q :=
  squaringOnLambda_of_arithmetic E hB (tubeGateArithmetic_of_reduced X T hζ hB hCM h)

end TubeGate

/-! ## 3. The reduced residual glue on the Proposition 2.2 carrier -/

section Glue

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ)
  [Fact (¬ IsSquare (s : K))]

/-- **The local-line Selmer reciprocity bridge** (Lemma 2.1 for `ρ ⟶ B = ρ m₁ n₁ l₁`). For
every Step 1 output `(t_*, m₁, n₁, l₁)` (a `Prop22TerminalTripleSpec` with modulus
`C = 54 p_* |N ρ|`) there is a local-line Selmer setup `L` on
`F^× / F^{×3}` over the three terminal places with
* `L.S = S(ρ)` and `L.S' = S(B)`, the genuine `φ`-Selmer groups;
* `S(B)` finite-dimensional over `𝔽₃`;
* coordinate `0` of `L` detecting local cubes at `(m₁)`;
* the reciprocity relation `⟨ev g, ν g'⟩ = 0` for `g ∈ S(ρ)`, `g' ∈ S(B)`.

`Wave6_CarrierProp22Fix.selmerUpperBound_prop22` derives `dim S(B) ≤ 2` from it, proving
`r₀ ≥ 1` by two-place cubic reciprocity. -/
def SelmerReciprocityBridge (X : ExternalInputs) (D : Prop22Datum K s X.classical.kummerMap) :
    Prop :=
  ∀ (tStar : ℕ) (m₁ n₁ l₁ : 𝓞 (FF K s))
    (hT : Prop22TerminalTripleSpec D.pStar (54 * D.pStar * (Algebra.norm ℤ D.ρ).natAbs) tStar
      D.a D.ρ m₁ n₁ l₁)
    (hB : ((D.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0),
    ∃ L : LocalLineSelmerSetup (Fin 3) (CubeClass (FF K s)),
      L.S = selmerSubmodule X.classical.kummerMap (zeta_eq K s) (D.ρ : FF K s)
        (by exact_mod_cast D.hρ_ne) ∧
      L.S' = selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB ∧
      FiniteDimensional F3 L.S' ∧
      (∀ u : (FF K s)ˣ, L.localCube 0 (cubeClass u) →
        ∃ t : (placeOf m₁ hT.prime_m).adicCompletion (FF K s),
          algebraMap (FF K s) ((placeOf m₁ hT.prime_m).adicCompletion (FF K s)) (u : FF K s) =
            t ^ 3) ∧
      ∀ x : L.S, ∀ y : L.S', Sec2_SelmerComparison.dotProduct (L.ev x) (L.nu y) = 0

/-- **The reduced residual glue of Theorem 1.1.** Everything that
`theorem_1_1_wave6_reduced` assumes beyond `External.ExternalInputs`, for
`F = K(√s, ζ₃)` and the Proposition 2.2 carrier `E_B / F`, `B = ρ m₁ n₁ l₁`.

It replaces `Wave4_FinalAssembly.ResidualClassicalGlue K`:
* `cmRankOne` is replaced by `datum` and `selmerBridge`;
* `tubeGate` by `tubeGate` below (`NormDescent` and `CommonShiftComplete` on the genuine height
  tube, on CM-compatible bases);
* `recognition` by `recognition` below (`ReducedRecognitionInputs` on the genuine height tube,
  on CM-compatible bases).

The fields `tubeGate` and `recognition` are stated for every Step 1 output
`(t_*, m₁, n₁, l₁)`, because `Wave6_CarrierProp22Fix.step1_prop22` produces the terminal
triple existentially (ABHS). -/
structure ReducedResidualGlue (X : ExternalInputs) : Type where
  /-- Proposition 2.2: `p_*`, the place `a`, and `ρ` with `dim S(ρ) ≤ 1`. -/
  datum : Prop22Datum K s X.classical.kummerMap
  /-- Lemma 2.1: the local-line Selmer setup with its reciprocity relation. -/
  selmerBridge : SelmerReciprocityBridge K s X datum
  /-- Theorem 6.2: norm descent and common-shift completeness. -/
  tubeGate : ∀ (tStar : ℕ) (m₁ n₁ l₁ : 𝓞 (FF K s))
    (_ : Prop22TerminalTripleSpec datum.pStar
      (54 * datum.pStar * (Algebra.norm ℤ datum.ρ).natAbs) tStar datum.a datum.ρ m₁ n₁ l₁)
    (hB : ((datum.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (P Q : (carrierProp22 K s datum m₁ n₁ l₁ hB).points),
    CMBasis (carrierProp22 K s datum m₁ n₁ l₁ hB) P Q →
    Wave5_TubeGateElimination.CMCompatible (carrierProp22 K s datum m₁ n₁ l₁ hB) P Q →
    ReducedTubeGateInputs (genuineHeightTube (K := K) X) P Q
  /-- Theorem 7.1: local norm gate, one-input test completeness, quaternion data, `rel_re`. -/
  recognition : ∀ (tStar : ℕ) (m₁ n₁ l₁ : 𝓞 (FF K s))
    (_ : Prop22TerminalTripleSpec datum.pStar
      (54 * datum.pStar * (Algebra.norm ℤ datum.ρ).natAbs) tStar datum.a datum.ρ m₁ n₁ l₁)
    (hB : ((datum.ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (P Q : (carrierProp22 K s datum m₁ n₁ l₁ hB).points),
    CMBasis (carrierProp22 K s datum m₁ n₁ l₁ hB) P Q →
    Wave5_TubeGateElimination.CMCompatible (carrierProp22 K s datum m₁ n₁ l₁ hB) P Q →
    ReducedRecognitionInputs (genuineHeightTube (K := K) X)
      (carrierProp22 K s datum m₁ n₁ l₁ hB) P

variable {K s}

/-! ## 4. The capstone -/

/-- **`ℤ` is Diophantine in `K`**, from `External.ExternalInputs` and the reduced residual
glue. Step 1 is `step1_prop22` (ABHS); `ConcreteCMRankOne` is `cmRankOne_prop22`; Theorem 6.2
and Theorem 7.1 are assembled on a CM-compatible basis by
`natIntegers_isDiophantine_of_squaringOnLambda`. -/
theorem natIntegers_isDiophantine_wave6_reduced (X : ExternalInputs)
    (G : ReducedResidualGlue K s X) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K)) := by
  obtain ⟨tStar, m₁, n₁, l₁, hB, hT, -, -, T, -, hρ, hm, hn, -, -⟩ :=
    step1_prop22 K s X.published.abhs G.datum
  obtain ⟨L, hLS, hLS', hfd, hCube0, hRec⟩ := G.selmerBridge tStar m₁ n₁ l₁ hT hB
  have hE : ConcreteCMRankOne (carrierProp22 K s G.datum m₁ n₁ l₁ hB) :=
    cmRankOne_prop22 K s X G.datum hT hB T hρ hm hn L hLS hLS' hCube0 hRec
  exact natIntegers_isDiophantine_of_squaringOnLambda
    (carrierProp22 K s G.datum m₁ n₁ l₁ hB) (fieldBasisProp22 K s) X.published.dprm hE
    (fun P Q hPQ hCM =>
      squaringOnLambda_of_reduced X (genuineHeightTube (K := K) X) (zeta_eq K s) hPQ hCM
        (G.tubeGate tStar m₁ n₁ l₁ hT hB P Q hPQ hCM))
    (fun P Q hPQ hCM =>
      recognitionPremise_of_reduced X (fieldBasisProp22 K s) hPQ
        (G.recognition tStar m₁ n₁ l₁ hT hB P Q hPQ hCM))

/-- **Theorem 1.1** for a totally real number field `K`, from `External.ExternalInputs` and
`ReducedResidualGlue K s X`: there are `r ≥ 1` and `D_K ∈ ℤ[X, Y₁, …, Y_r]` with
`x ∈ ℤ ↔ ∃ y ∈ K^r, D_K(x, y) = 0` for every `x ∈ K`, and Hilbert's tenth problem over `K`
is undecidable. -/
theorem theorem_1_1_wave6_reduced (X : ExternalInputs) (G : ReducedResidualGlue K s X) :
    Theorem1_1_Statement K :=
  theorem1_1_of_isDiophantine X K (natIntegers_isDiophantine_wave6_reduced X G)

/-- **One uniform integer polynomial for every unital subring.** Under the hypotheses of
`theorem_1_1_wave6_reduced` there are `r > 0` and one `F_K ∈ ℤ[X, W₁, …, W_r]` such that
1. every `n ∈ ℤ` has integer witnesses `w ∈ ℤ^r` with `F_K(n, w) = 0`;
2. `F_K` defines `ℤ` in `K`;
3. `F_K` defines `ℤ` in **every** unital subring `R ⊆ K`. -/
theorem uniform_subring_polynomial_wave6_reduced (X : ExternalInputs)
    (G : ReducedResidualGlue K s X) :
    ∃ (r : ℕ), 0 < r ∧ ∃ F_K : MvPolynomial (Fin (r + 1)) ℤ,
      (∀ n : ℤ, ∃ w : Fin r → ℤ, F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K ∧
      (∀ R : Subring K, DefinesIntegersInRing R F_K) :=
  uniform_subring_polynomial_of_isDiophantine_all_fields
    (natIntegers_isDiophantine_wave6_reduced X G)

/-- **The degree-four all-unital-subrings form** (Bhargava–Burungale, Proposition 4.3), under
the hypotheses of `theorem_1_1_wave6_reduced`. -/
theorem theorem_1_1_degree_four_subrings_wave6_reduced (X : ExternalInputs)
    (G : ReducedResidualGlue K s X) :
    ∃ (r : ℕ), 0 < r ∧ ∃ (D4 : MvPolynomial (Fin (r + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 ∧
      (∀ n : ℤ, ∃ w : Fin r → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin r → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  let f := NumberField.InfinitePlace.embedding_of_isReal
    (NumberField.IsTotallyReal.isReal (K := K) v)
  obtain ⟨r, hr, D4, hdeg, hInt, hSub⟩ :=
    Sec7_DegreeFourAndSubrings.exists_degree_le_four_all_unital_subrings f
      (natIntegers_isDiophantine_wave6_reduced X G)
  exact ⟨r, hr, D4, hdeg, Wave4_FinalAssembly.definesNativeIntegers_of_top (hSub ⊤), hInt,
    hSub⟩

/-- **All forms of Theorem 1.1 at once**, from `External.ExternalInputs` and
`ReducedResidualGlue K s X`: the statement of Theorem 1.1, the uniform polynomial `F_K` for
every unital subring, and the degree-four polynomial `D₄`. -/
theorem theorem_1_1_wave6_reduced_full (X : ExternalInputs) (G : ReducedResidualGlue K s X) :
    Theorem1_1_Statement K ∧
      (∃ (r : ℕ), 0 < r ∧ ∃ F_K : MvPolynomial (Fin (r + 1)) ℤ,
        (∀ n : ℤ, ∃ w : Fin r → ℤ, F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
        Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K ∧
        (∀ R : Subring K, DefinesIntegersInRing R F_K)) ∧
      ∃ (r : ℕ), 0 < r ∧ ∃ (D4 : MvPolynomial (Fin (r + 1)) ℤ),
        D4.totalDegree ≤ 4 ∧
        Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 ∧
        (∀ n : ℤ, ∃ w : Fin r → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
        (∀ (R : Subring K) (x : R),
          (∃ n : ℤ, x = (n : R)) ↔
            ∃ w : Fin r → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) :=
  ⟨theorem_1_1_wave6_reduced X G, uniform_subring_polynomial_wave6_reduced X G,
    theorem_1_1_degree_four_subrings_wave6_reduced X G⟩

end Glue

/-! ## 5. Axiom audit -/

#print axioms rhoE_eq_rho
#print axioms nonempty_recognitionInputs
#print axioms recognitionPremise_of_reduced
#print axioms tubeGateArithmetic_of_reduced
#print axioms squaringOnLambda_of_reduced
#print axioms natIntegers_isDiophantine_wave6_reduced
#print axioms theorem_1_1_wave6_reduced
#print axioms uniform_subring_polynomial_wave6_reduced
#print axioms theorem_1_1_degree_four_subrings_wave6_reduced
#print axioms theorem_1_1_wave6_reduced_full

end TotallyRealH10.Wave6_FinalIntegration
