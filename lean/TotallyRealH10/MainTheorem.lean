import EtaleNorm
import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec7_IntegerCoefficients
import TotallyRealH10.Sec7_NativePolynomial
import TotallyRealH10.Sec7_IntegerReductionComputable

set_option autoImplicit false

/-!
# Final integer-coefficient reduction and undecidability transfer for Theorem 1.1

This module assembles the final step of the companion formalization with zero
custom axioms: from any positive-existential definition of `ℤ` over a genuine
totally real number field `K` (the output of the manuscript's §§2–7 construction),
it produces a single multivariate polynomial with `ℤ`-coefficients defining `ℤ`
in `K` (`Sec7_IntegerCoefficients`) and transfers the undecidability of Hilbert's
Tenth Problem from `ℤ` to `K` (`Sec7_IntegerReductionComputable`).
-/

namespace TotallyRealH10.MainTheorem

open TotallyRealH10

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
