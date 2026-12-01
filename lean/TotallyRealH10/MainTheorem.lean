import TotallyRealH10.Sec7_IntegerCoefficients
import EtaleNorm
import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec2_FieldSetup
import TotallyRealH10.Sec2_KummerLocal
import TotallyRealH10.Sec2_SelmerComparison
import TotallyRealH10.Sec2_TerminalCarrier
import TotallyRealH10.Sec3_FrobeniusPrimes
import TotallyRealH10.Sec4_TubeCase1
import TotallyRealH10.Sec4_TubeCase2
import TotallyRealH10.Sec4_ContactPullback
import TotallyRealH10.Sec5_EtaleAlgebra
import TotallyRealH10.Sec5_MahlerLift
import TotallyRealH10.Sec5_GatedNormSoundness
import TotallyRealH10.Sec5_CommonShiftCompleteness
import TotallyRealH10.Sec6_TruncatedLog
import TotallyRealH10.Sec6_SquaringSoundness
import TotallyRealH10.Sec6_SquaringCompleteness
import TotallyRealH10.Sec6_HasseUnitPell
import TotallyRealH10.Sec6_MultiplicationZ
import TotallyRealH10.Sec7_NumeratorNorm
import TotallyRealH10.Sec7_NativeIntegerP0
import TotallyRealH10.Sec7_ParamElimination
import TotallyRealH10.Sec7_NativePolynomial
import TotallyRealH10.Sec7_IntegerReductionComputable

set_option autoImplicit false

/-!
# Formalized infrastructure and final undecidability reduction for Theorem 1.1

The section imports expose individual algebraic and local arguments. The
infrastructure theorem takes the marked carrier and its detecting-prime set
as a hypothesis. The final implication constructs the integer-coefficient
polynomial and derives undecidability from a field-coefficient system defining
the native integers. Producing that system for arbitrary K is a paper step.
-/

namespace TotallyRealH10.MainTheorem

open TotallyRealH10

/-- Combine a supplied marked carrier with the height, prime-progression, and
Eisenstein-integer inputs. -/
theorem totally_real_infrastructure
    (K : TotallyRealField) (hGen : GenuineTotallyReal K) (hCarrier : CarrierExistence K) (L : ℕ) :
    (∃ (E : MarkedCarrier K) (P : Set ℕ),
      GenuineMarkedCarrier K E ∧
      E.B ≠ 0 ∧ Nat.Prime E.pStar ∧ E.hasSinglePlaceMark ∧
      E.rRank = 1 ∧ E.torsOrder = 3 ∧
      HasPositiveRelativePrimeDensity P ∧
      (∀ p ∈ P, E.isDetectingPrime p) ∧
      (∃ a d : ℕ, 0 < d ∧ ∀ j : Fin L, a + j.val * d ∈ P)) ∧
    Nonempty (HeightTube K) ∧
    IsRingDiophantine (fun x : EisensteinInt => ∃ n : ℤ, x = (n : EisensteinInt)) := by
  obtain ⟨E, P, hGenE, hRank, hTors, hMark, hDens, hDet⟩ :=
    hCarrier
  obtain ⟨a, d, hd, hAP⟩ := TotallyRealH10.green_tao_ap P hDens L
  have hTube : Nonempty (HeightTube K) :=
    TotallyRealH10.Sec4_TubeCase2.uniform_heightTube_nonempty K hGen
  have hDL :
      IsRingDiophantine (fun x : EisensteinInt => ∃ n : ℤ, x = (n : EisensteinInt)) :=
    TotallyRealH10.Sec6_MultiplicationZ.denef_lipshitz_standard_Z
  exact ⟨⟨E, P, hGenE, E.B_ne_zero, E.pStar_prime, hMark, hRank, hTors,
    hDens, hDet, a, d, hd, hAP⟩, hTube, hDL⟩

/-- Theorem 1.1's polynomial implies undecidability via an effective reduction
from integer polynomials. The two hypotheses are the native-integer definition
for this field and the classical negative solution of H10 over the integers. -/
theorem hilbert_tenth_undecidable_of_diophantine_Z
    (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    {r : ℕ} {D : MvPolynomial (Fin (r + 1)) ℤ}
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K.carrier) D)
    (hDPRM : ¬ ComputablePred Sec7_IntegerReduction.HasIntegerSolution) :
    ¬ ComputablePred (HasFieldSolution K) := by
  let _ := hGen.isNumberField
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K.carrier))
  let f := NumberField.InfinitePlace.embedding_of_isReal (hGen.totallyReal v)
  let _ : LinearOrder K.carrier := LinearOrder.lift' f f.injective
  let _ : IsStrictOrderedRing K.carrier := Function.Injective.isStrictOrderedRing
    f f.map_zero f.map_one f.map_add f.map_mul (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  let d := Sec7_IntegerReduction.polynomialCode D
  have hd : Sec7_IntegerReduction.DefinesIntegers K.carrier d :=
    Sec7_IntegerReduction.polynomialCode_defines_integers hD
  exact Sec7_IntegerReductionComputable.field_solvability_undecidable (K := K) d hd hDPRM

/-- The final coefficient elimination and undecidability transfer both follow
from a finite field-coefficient definition of the native integers. -/
theorem polynomial_and_undecidability_of_native_definition
    (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (hNat : IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = (n : K.carrier)))
    (hDPRM : ¬ ComputablePred Sec7_IntegerReduction.HasIntegerSolution) :
    (∃ r : ℕ, 0 < r ∧ ∃ D : MvPolynomial (Fin (r + 1)) ℤ,
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K.carrier) D) ∧
      ¬ ComputablePred (HasFieldSolution K) := by
  let _ := hGen.isNumberField
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K.carrier))
  obtain ⟨r, hr, D, hD⟩ := Sec7_IntegerCoefficients.exists_native_polynomial
    (NumberField.InfinitePlace.embedding_of_isReal (hGen.totallyReal v)) hNat
  exact ⟨⟨r, hr, D, hD⟩, hilbert_tenth_undecidable_of_diophantine_Z K hGen hD hDPRM⟩

/-- Consistency regression guard: a fabricated `TotallyRealField` record with
`Place := Empty` and linear surrogate height `|q|` cannot inhabit
`GenuineTotallyReal`, closing the interface inconsistency against fake data. -/
noncomputable def toyFakeField : TotallyRealField where
  carrier := ℚ
  deg := 1
  deg_pos := by decide
  hasSqrtThree := false
  height q := |(q : ℝ)|
  height_nonneg q := abs_nonneg _
  Place := Empty
  normPlace p := Empty.elim p
  normPlace_ge_two p := Empty.elim p
  val p := Empty.elim p
  ratPrime p := Empty.elim p
  ratPrime_prime p := Empty.elim p
  oddContactNorm _ _ := 1
  oddContactNorm_ge_one _ _ := le_rfl

theorem toyFakeField_not_genuine : ¬ GenuineTotallyReal toyFakeField := by
  intro hGen
  have hpe := hGen.placeEquiv
  let _instNF : NumberField ℚ := hGen.isNumberField
  rcases hpe with ⟨e, _⟩
  have h2_ne_top : Ideal.span ({(2 : NumberField.RingOfIntegers ℚ)} : Set _) ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    rcases htop with ⟨c, hc⟩
    have hq : (1 : ℚ) = 2 * (c : ℚ) := by
      have h1 := congrArg (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) hc
      simpa only [map_one, map_mul, map_ofNat] using h1
    have hint : IsIntegral ℤ (c : ℚ) := c.2
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hn' : (c : ℚ) = (n : ℚ) := by simpa using hn.symm
    rw [hn'] at hq
    have h2n : (2 : ℤ) * n = 1 := by exact_mod_cast hq.symm
    omega
  obtain ⟨M, hMmax, h2M⟩ := Ideal.exists_le_maximal _ h2_ne_top
  have hMne0 : M ≠ ⊥ := by
    intro hbot
    rw [hbot] at h2M
    have h2mem : (2 : NumberField.RingOfIntegers ℚ) ∈ (⊥ : Ideal (NumberField.RingOfIntegers ℚ)) :=
      h2M (Ideal.subset_span rfl)
    rw [Ideal.mem_bot] at h2mem
    have h2q : (2 : ℚ) = 0 := by
      have h1 := congrArg (algebraMap (NumberField.RingOfIntegers ℚ) ℚ) h2mem
      simpa only [map_ofNat, map_zero] using h1
    norm_num at h2q
  exact Empty.elim (e.symm ⟨M, hMmax.isPrime, hMne0⟩)

end TotallyRealH10.MainTheorem
