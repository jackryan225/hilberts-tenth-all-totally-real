import TotallyRealH10.External
import TotallyRealH10.Sec4_QuaternionRamification
import TotallyRealH10.Sec7_DegreeFourAndSubrings
import TotallyRealH10.Wave3_TubeAndGate
import TotallyRealH10.Wave3_CarrierAndFrobenius
import TotallyRealH10.Wave3_FormalLogAndHeight
import TotallyRealH10.Wave3_SquaringAndRecognition

/-!
# Wave 4: final assembly of Theorem 1.1

This module states exactly what the Lean development proves about Theorem 1.1 of the
manuscript, for an arbitrary totally real number field `K` (`[NumberField K]
[NumberField.IsTotallyReal K]`, Mathlib's genuine notion).

1. **Proposition 4.1 on the Daans tube, from `External.ExternalInputs` alone**
   (`prop_4_1_tube_unconditional`). The local hypothesis `NegOneQuaternionRamified` of
   `Wave3_TubeAndGate.prop_4_1_tube` is discharged by the pure-Mathlib proof
   `Sec4_QuaternionRamification.negOneQuaternionRamified_proved`.

2. **The residual classical glue** (`ResidualClassicalGlue K`). The Wave 3 modules reduce the
   §2–§7 arithmetic to three explicit bridge statements about one marked carrier
   `E_B / F` over `K`:
   * `cmRankOne` — Theorem 2.3 (marked rank-one CM carrier, exact basis of `[3]E_B(F)`);
   * `tubeGate` — Theorem 6.2 premises (Diophantine presentation of the gated squaring
     relation, its soundness off the identity, and the §5 common-shift single tests);
   * `recognition` — Theorem 7.1 premises (the Diophantine local part of `Nat_K`, its
     numerator-norm certificate and its completeness at integers).
   The structure records them, and nothing else.

3. **Master theorems.** From `External.ExternalInputs` and `ResidualClassicalGlue K`:
   * `natIntegers_isDiophantine_master`: `ℤ` is Diophantine in `K`;
   * `theorem_1_1_master`: `External.Theorem1_1_Statement K` (a polynomial `D_K ∈ ℤ[X, Y]`
     defining `ℤ` in `K`, and undecidability of Hilbert's tenth problem over `K`);
   * `theorem_1_1_degree_four_subrings_master`: one `D₄ ∈ ℤ[X, W₁, …, Wₛ]` of total degree
     `≤ 4` defining `ℤ` in `K` and, uniformly, in every unital subring `R ⊆ K`, with integer
     witnesses at every `n ∈ ℤ`.

No `sorry`, no `admit`, no `native_decide`, no custom `axiom`. The frozen interface
`External.lean` is used as is. `Check/AxiomsSweep.lean` audits every declaration of the
library.
-/

set_option autoImplicit false

namespace TotallyRealH10.Wave4_FinalAssembly

open TotallyRealH10.External
open TotallyRealH10.Wave3_CarrierAndFrobenius (ofNumberField)
open TotallyRealH10.Wave3_SquaringAndRecognition

/-! ## 1. Proposition 4.1 with the quaternion hypothesis discharged -/

section Prop41

open Sec4_TubeArithmetic Sec4_NumberFieldPullback Wave3_TubeAndGate

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The Wave 3 local hypothesis is a theorem of Mathlib. -/
theorem negOneQuaternionRamified_holds : Wave3_TubeAndGate.NegOneQuaternionRamified :=
  Sec4_QuaternionRamification.negOneQuaternionRamified_proved

/-- **Proposition 4.1 on the Diophantine Daans tube, from `ExternalInputs` only.** There are
Jaswal's prime `q ≥ 7`, the modulus `Q`, quaternion parameters `b, b' > 0`, a finite set `S` of
places and constants `C_H, κ > 0` such that the tube
`ξ ≠ 0 ∧ FourSquareCondition Q ξ ∧ ξ⁻¹ ∈ T((-1, b)_K, (-1, b')_K)` is Diophantine over `K`,
and every point `ξ` of it satisfies `G(ξ) ≠ 0` and `h(ξ) ≤ C_H M_S(G(ξ))^κ`. -/
theorem prop_4_1_tube_unconditional (X : ExternalInputs) :
    ∃ (q Q : ℕ) (b b' : ℚ) (S : Finset (External.Place K)) (CH κ : ℝ),
      7 ≤ q ∧ 1 ≤ Q ∧ 0 < b ∧ 0 < b' ∧ 0 < CH ∧ 0 < κ ∧
      IsDiophantine (DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K)) ∧
      ∀ ξ : K, DaansTube (Q : ℚ) (-1 / 2 : K) (b : K) (-1 / 2) (b' : K) ξ →
        Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset) ≠ 0 ∧
        genuineWeilHeight K ξ ≤
          CH * genuineOddContactNorm K S
            (Polynomial.aeval ξ (pullbackPoly Q (jaswalContacts q).toFinset)) ^ κ :=
  prop_4_1_tube X negOneQuaternionRamified_holds

end Prop41

/-! ## 2. The residual classical glue -/

/-- The genuine record of a number field carries Mathlib's `NumberField` instance. -/
noncomputable instance numberField_ofNumberField (K : Type) [Field K] [NumberField K] :
    NumberField (ofNumberField K).carrier :=
  inferInstanceAs (NumberField K)

/-- **The residual classical glue of Theorem 1.1.** These are the arithmetic statements that
the Lean development reduces to but does not yet derive from `External.ExternalInputs` and
Mathlib. Each is stated for one marked carrier `E_B : y² + By = x³` over
`F ⊇ K` (in the manuscript `F = K(√s, ζ₃)` and `B = ρ m₁ n₁ l₁` from Theorem 2.3, Step 1,
which `Wave3_CarrierAndFrobenius.carrier_and_frobenius` constructs from ABHS), with a
`K`-basis `b` of `F`, so that points of `E_B(F)` have coordinates in `K^{3[F:K]}`
(`Sec6_EllipticDiophantine.pointCodingK`).

The structure is `Type`-valued because the recognition premise carries the local Diophantine
predicate of `Nat_K` as data. -/
structure ResidualClassicalGlue (K : Type) [Field K] [NumberField K] : Type 1 where
  /-- The marked carrier `E_B / F` over the genuine record of `K` (Theorem 2.3, Step 1). -/
  carrier : MarkedCarrier (ofNumberField K)
  [charZeroF : CharZero carrier.F]
  [finiteF : Module.Finite ℚ carrier.F]
  /-- Index type of a `K`-basis of `F`. -/
  ιb : Type
  [fintypeιb : Fintype ιb]
  /-- A `K`-basis of `F`, giving the coordinates `pointCodingK` of curve points over `K`. -/
  basis : Module.Basis ιb (ofNumberField K).carrier carrier.F
  /-- **Theorem 2.3 (marked rank-one carrier), Step 2 and its consequence.**
  `[3]E_B(F)` is free of rank one over `ℤ[ζ₃]`, with a basis `P, Q = [ζ]P` on which `[ζ]` acts
  by `(a, b) ↦ (-b, a - b)`. In Lean, `Wave3_CarrierAndFrobenius.step2_rank_two` proves
  `finrank ℤ E_B(F) = 2` from the residual Selmer bound `SelmerUpperBound`
  (Lemma 2.1 / Proposition 2.2: local-tame Kummer lines, local duality, cubic reciprocity);
  the passage to the explicit `ℤ[ζ₃]`-basis of `[3]E_B(F)` is part of this field. -/
  cmRankOne : ConcreteCMRankOne carrier
  /-- **Theorem 6.2 (Diophantine squaring on `Λ = [3]E_B(F)`), premises.** For every CM basis
  `P, Q`, `Wave3_SquaringAndRecognition.TubeGateSquaringPremise`: there are a height tube and
  parameters `e, M₀` such that the manuscript's relation `Sq T e M₀ P` is Diophantine over `K`
  (Proposition 4.1 tube, Propositions 5.2–5.4 gated norms and Mahler lifts, §6 truncated
  logarithms), only relates `[z]P` to `[z²]P` off the identity (Proposition 6.4 local
  congruence with the Néron–Tate height descent), and passes the §5 common-shift single tests
  for `z ≠ 0` (Proposition 5.4 with the Frobenius-detecting primes of Proposition 3.1). -/
  tubeGate : ∀ P Q : carrier.points, CMBasis carrier P Q →
    TubeGateSquaringPremise carrier basis P Q
  /-- **Theorem 7.1 (recognition of native integers), premises.** For every CM basis `P, Q`,
  `Wave3_SquaringAndRecognition.RecognitionPremise`: a local predicate on finitely many curve
  points, Diophantine over `K`, whose solutions carry a numerator-ideal-norm certificate
  (§7.1–§7.2, closed by `Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm`), and
  which is satisfied at every `n ∈ ℤ` (in the manuscript via the formal group, Theorem 7.1 /
  `External.FormalLogIntegrality`). -/
  recognition : ∀ P Q : carrier.points, CMBasis carrier P Q →
    RecognitionPremise carrier basis P

attribute [instance] ResidualClassicalGlue.charZeroF ResidualClassicalGlue.finiteF
  ResidualClassicalGlue.fintypeιb

/-! ## 3. The master theorems -/

section Master

variable {K : Type} [Field K] [NumberField K]

/-- **`ℤ` is Diophantine in `K`** (Theorem 6.2 + Theorem 7.1 + DPRM), from the external
inputs and the residual glue. -/
theorem natIntegers_isDiophantine_master (X : ExternalInputs) (G : ResidualClassicalGlue K) :
    IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K)) := by
  obtain ⟨P, Q, hB, T, e, M0, hSq, -⟩ :=
    theorem_6_2_bridge G.carrier G.basis G.cmRankOne G.tubeGate
  exact theorem_7_1_natK G.carrier G.basis X.published.dprm P Q hB _ hSq (G.recognition P Q hB)

/-- **Theorem 1.1** for a totally real number field `K`: there are `r ≥ 1` and
`D_K ∈ ℤ[X, Y₁, …, Y_r]` with `x ∈ ℤ ↔ ∃ y ∈ K^r, D_K(x, y) = 0` for every `x ∈ K`, and
Hilbert's tenth problem over `K` is undecidable. Hypotheses: `External.ExternalInputs` (the
cited published theorems and the classical theorems absent from Mathlib) and
`ResidualClassicalGlue K`. -/
theorem theorem_1_1_master [NumberField.IsTotallyReal K] (X : ExternalInputs)
    (G : ResidualClassicalGlue K) : Theorem1_1_Statement K :=
  theorem1_1_of_isDiophantine X K (natIntegers_isDiophantine_master X G)

/-- Transport of an integer polynomial evaluation along a ring hom. -/
theorem map_eval₂_intCast {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial σ ℤ) (v : σ → R) :
    φ (p.eval₂ (Int.castRingHom R) v) = p.eval₂ (Int.castRingHom S) (fun i => φ (v i)) := by
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  simpa [hcomp] using MvPolynomial.hom_eval₂ p (Int.castRingHom R) φ v

omit [NumberField K] in
/-- A polynomial that defines `ℤ` in the unital subring `⊤` defines `ℤ` in `K`. -/
theorem definesNativeIntegers_of_top {s : ℕ} {D : MvPolynomial (Fin (s + 1)) ℤ}
    (h : ∀ x : (⊤ : Subring K), (∃ n : ℤ, x = (n : (⊤ : Subring K))) ↔
      ∃ w : Fin s → (⊤ : Subring K),
        D.eval₂ (Int.castRingHom (⊤ : Subring K)) (Fin.cons x w) = 0) :
    Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D := by
  intro x
  have hcons (y : (⊤ : Subring K)) (w : Fin s → (⊤ : Subring K)) :
      (fun j => (⊤ : Subring K).subtype ((Fin.cons y w : Fin (s + 1) → (⊤ : Subring K)) j)) =
        Fin.cons (y : K) (fun i => (w i : K)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨w, hw⟩ := (h ⟨(n : K), trivial⟩).1 ⟨n, Subtype.ext (by simp)⟩
    refine ⟨fun i => (w i : K), ?_⟩
    have := congrArg (⊤ : Subring K).subtype hw
    rw [map_eval₂_intCast, map_zero, hcons] at this
    exact this
  · rintro ⟨w, hw⟩
    have hT : D.eval₂ (Int.castRingHom (⊤ : Subring K))
        (Fin.cons ⟨x, trivial⟩ (fun i => ⟨w i, trivial⟩)) = 0 := by
      apply Subtype.ext
      change (⊤ : Subring K).subtype _ = 0
      rw [map_eval₂_intCast, hcons]
      exact hw
    obtain ⟨n, hn⟩ := (h ⟨x, trivial⟩).2 ⟨_, hT⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩

/-- **Theorem 1.1, degree-four and all-unital-subrings form** (Bhargava–Burungale,
Proposition 4.3, formalized in `Sec7_DegreeFourAndSubrings`). Under the same hypotheses as
`theorem_1_1_master`, there are `s > 0` and one polynomial `D₄ ∈ ℤ[X, W₁, …, Wₛ]` with
`totalDegree D₄ ≤ 4` such that
1. `D₄` defines `ℤ` in `K`;
2. every `n ∈ ℤ` has integer witnesses `w ∈ ℤ^s` with `D₄(n, w) = 0`;
3. for **every** unital subring `R ⊆ K` and `x ∈ R`, `x ∈ ℤ ↔ ∃ w ∈ R^s, D₄(x, w) = 0`. -/
theorem theorem_1_1_degree_four_subrings_master [NumberField.IsTotallyReal K]
    (X : ExternalInputs) (G : ResidualClassicalGlue K) :
    ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 ∧
      (∀ n : ℤ, ∃ w : Fin s → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  let f := NumberField.InfinitePlace.embedding_of_isReal
    (NumberField.IsTotallyReal.isReal (K := K) v)
  obtain ⟨s, hs, D4, hdeg, hInt, hSub⟩ :=
    Sec7_DegreeFourAndSubrings.exists_degree_le_four_all_unital_subrings f
      (natIntegers_isDiophantine_master X G)
  exact ⟨s, hs, D4, hdeg, definesNativeIntegers_of_top (hSub ⊤), hInt, hSub⟩

/-- **Both forms of Theorem 1.1 at once.** -/
theorem theorem_1_1_full_master [NumberField.IsTotallyReal K] (X : ExternalInputs)
    (G : ResidualClassicalGlue K) :
    Theorem1_1_Statement K ∧
      ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
        D4.totalDegree ≤ 4 ∧
        Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 ∧
        (∀ n : ℤ, ∃ w : Fin s → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
        (∀ (R : Subring K) (x : R),
          (∃ n : ℤ, x = (n : R)) ↔
            ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) :=
  ⟨theorem_1_1_master X G, theorem_1_1_degree_four_subrings_master X G⟩

end Master

/-! ## 4. Axiom audit of the assembled theorems -/

#print axioms negOneQuaternionRamified_holds
#print axioms prop_4_1_tube_unconditional
#print axioms natIntegers_isDiophantine_master
#print axioms theorem_1_1_master
#print axioms definesNativeIntegers_of_top
#print axioms theorem_1_1_degree_four_subrings_master
#print axioms theorem_1_1_full_master

end TotallyRealH10.Wave4_FinalAssembly
