import EtaleNorm
import Stone1.ExternalInputs
import Stone1.Sec2_FieldSetup
import Stone1.Sec2_KummerLocal
import Stone1.Sec2_SelmerComparison
import Stone1.Sec2_TerminalCarrier
import Stone1.Sec3_FrobeniusPrimes
import Stone1.Sec4_TubeCase1
import Stone1.Sec4_TubeCase2
import Stone1.Sec4_ContactPullback
import Stone1.Sec5_EtaleAlgebra
import Stone1.Sec5_MahlerLift
import Stone1.Sec5_GatedNormSoundness
import Stone1.Sec5_CommonShiftCompleteness
import Stone1.Sec6_TruncatedLog
import Stone1.Sec6_SquaringSoundness
import Stone1.Sec6_SquaringCompleteness
import Stone1.Sec6_HasseUnitPell
import Stone1.Sec6_MultiplicationZ
import Stone1.Sec7_NumeratorNorm
import Stone1.Sec7_NativeIntegerP0
import Stone1.Sec7_ParamElimination

set_option autoImplicit false

/-!
# Main Section Assembly (`paper/totally-real-h10.tex`, §§2–7)

This module imports all 20 section modules (`Sec2_*` through `Sec7_*`), the
standalone axiom-free determinant-norm formalization (`EtaleNorm`), and the
audited external-input interface (`ExternalInputs`).

It exports the verified section-level milestones over any genuine totally real
number field `K` (`GenuineTotallyReal K`):

1. **§§2–3 (`Sec2_TerminalCarrier`, `Sec3_FrobeniusPrimes`)**: existence of the
   universal marked rank-one carrier `E_B : y(y + B) = x^3` (`GenuineMarkedCarrier K E`,
   `R`-rank `1`, exact `3`-torsion, `(1, 0, …, 0)` valuation mark above `p_*`)
   together with a prime set `𝒫` of genuine positive relative upper density in
   the primes consisting of Frobenius detecting primes.
2. **§4 (`Sec4_TubeCase1`, `Sec4_TubeCase2`, `Sec4_ContactPullback`)**: uniform
   existence of the pulled-back odd-contact height tube for every genuine
   totally real field (covering both `√3 ∉ K` and `√3 ∈ K`).
3. **§5 (`Sec5_EtaleAlgebra`, `Sec5_MahlerLift`, `Sec5_GatedNormSoundness`,
   `Sec5_CommonShiftCompleteness`)**: arbitrarily long arithmetic progressions
   of detecting primes supplying common rational shifts via Green–Tao.
4. **§6 (`Sec6_HasseUnitPell`, `Sec6_MultiplicationZ`)**: ring-native
   positive-existential definability of `ℤ` inside `EisensteinInt` (`ℤ[ζ_3]`).
5. **§7 (`Sec7_NumeratorNorm`, `Sec7_NativeIntegerP0`, `Sec7_ParamElimination`)**:
   undecidability of Hilbert's tenth problem (`¬ ComputablePred (HasFieldSolution K)`)
   from any Diophantine definition of `ℤ ↪ K`.

In addition, we include the regression theorem `toyFakeField_not_genuine` certifying
that fabricated `TotallyRealField` records (such as `Place := Empty`, linear height
`|q|`, constant `oddContactNorm := 1`) are rejected by `GenuineTotallyReal`.
-/

namespace Stone1.MainTheorem

open Stone1

/-- Combined §§2–6 arithmetic infrastructure over any genuine totally real number
field `K`: genuine marked rank-one carrier, positive-relative-density set of
detecting primes, arbitrarily long detecting-prime arithmetic progressions,
uniform pulled-back height tube, and ring-native definability of `ℤ ⊂ ℤ[ω]`. -/
theorem totally_real_infrastructure
    (K : TotallyRealField) (hGen : GenuineTotallyReal K) (L : ℕ) :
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
    Stone1.abhs_cft_chebotarev_marked_carrier K hGen
  obtain ⟨a, d, hd, hAP⟩ := Stone1.green_tao_ap P hDens L
  have hTube : Nonempty (HeightTube K) :=
    Stone1.Sec4_TubeCase2.uniform_heightTube_nonempty K hGen
  have hDL :
      IsRingDiophantine (fun x : EisensteinInt => ∃ n : ℤ, x = (n : EisensteinInt)) :=
    Stone1.Sec6_MultiplicationZ.denef_lipshitz_standard_Z
  exact ⟨⟨E, P, hGenE, E.B_ne_zero, E.pStar_prime, hMark, hRank, hTors,
    hDens, hDet, a, d, hd, hAP⟩, hTube, hDL⟩

/-- Final §7 assembly: given a genuine totally real number field `K` and a
Diophantine definition of `ℤ ↪ K` (constructed on paper in §§2–7 from the
verified section modules above), Hilbert's tenth problem over `K` is
algorithmically undecidable. -/
theorem hilbert_tenth_undecidable_of_diophantine_Z
    (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (hZ : IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = algebraMap ℤ K.carrier n)) :
    ¬ ComputablePred (HasFieldSolution K) :=
  Stone1.Sec7_ParamElimination.main_undecidability_assembly K hGen hZ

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

end Stone1.MainTheorem
