import TotallyRealH10.ExternalInputs
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.SelmerGroup

set_option autoImplicit false

/-!
# §3: Marked valuations and cubic twist detection

The coordinate maps in this file are the actual adic valuations modulo cubes.
The mark is used on the curve coefficient and its conjugates in the common
normal overfield.
-/

namespace TotallyRealH10.Sec3_MarkedDetection

open IsDedekindDomain
open scoped WithZero Classical

/-- If the valuation matrix of `n` classes over `𝔽₃` is `-I_n`, those classes are
linearly independent over `𝔽₃`. -/
theorem linearIndependent_of_valuationMatrix
    (n : ℕ) (b : Fin n → (Fin n → ZMod 3))
    (h : ∀ i j : Fin n, b i j = if i = j then (-1 : ZMod 3) else 0) :
    LinearIndependent (ZMod 3) b := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  have hcoord : (∑ j : Fin n, g j • b j) i = 0 := by
    rw [hsum]
    rfl
  have hsingle : (∑ j : Fin n, g j • b j) i = g i * (-1 : ZMod 3) := by
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [h i i]
    · intro j _ hji
      simp [h j i, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsingle] at hcoord
  have hneg : -(g i) = 0 := by simpa using hcoord
  exact neg_eq_zero.mp hneg

/-- The additive cube-class group of a field. -/
abbrev CubeClass (F : Type) [Field F] :=
  Additive (Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range)

instance (F : Type) [Field F] : Module (ZMod 3) (CubeClass F) :=
  AddCommGroup.zmodModule (n := 3) (G := CubeClass F) (by
    intro x
    change Additive.toMul x ^ 3 = 1
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul x)
    rw [← hu, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩)

/-- The class of a nonzero field element, packaged as a unit. -/
def cubeClass {F : Type} [Field F] (u : Fˣ) : CubeClass F :=
  Additive.ofMul (QuotientGroup.mk' _ u)

@[simp]
theorem cubeClass_div {F : Type} [Field F] (u v : Fˣ) :
    cubeClass (u / v) = cubeClass u - cubeClass v :=
  map_div (QuotientGroup.mk' _) u v

/-- The valuation on cube classes, with positive order at a uniformizer. -/
noncomputable def cubeClassValuation {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    CubeClass F →ₗ[ZMod 3] ZMod 3 := by
  let valuation : CubeClass F →+ ZMod 3 :=
    MonoidHom.toAdditive (w.valuationOfNeZeroMod (K := F) 3)
  exact -(valuation.toZModLinearMap 3)

theorem cubeClassValuation_apply {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F)) (u : Fˣ) :
    cubeClassValuation w (cubeClass u) =
      -((Multiplicative.toAdd (w.valuationOfNeZero u) : ℤ) : ZMod 3) := by
  rfl

theorem cubeClassValuation_of_value {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F)) (u : Fˣ) (k : ℤ)
    (h : w.valuation F u = WithZero.coe (Multiplicative.ofAdd (-k))) :
    cubeClassValuation w (cubeClass u) = (k : ZMod 3) := by
  have h' : w.valuationOfNeZero u = Multiplicative.ofAdd (-k) := by
    apply WithZero.coe_inj.mp
    simpa only [HeightOneSpectrum.valuationOfNeZero_eq] using h
  simp [cubeClassValuation_apply, h']

/-- Above a rational prime, the restriction of a place of `T` along each
embedding is indexed by the embeddings. The valuation clause says the
restrictions are normalized without a ramification factor, as at a completely
split prime of the normal overfield. -/
structure SplitEmbeddingFibre (F T : Type) [Field F] [NumberField F]
    [Field T] [NumberField T] (p : ℕ) where
  place : HeightOneSpectrum (NumberField.RingOfIntegers T)
  place_above : ((p : ℤ) : NumberField.RingOfIntegers T) ∈ place.asIdeal
  restriction : (F →ₐ[ℚ] T) ≃
    {w : HeightOneSpectrum (NumberField.RingOfIntegers F) //
      ((p : ℤ) : NumberField.RingOfIntegers F) ∈ w.asIdeal}
  valuation_restrict : ∀ (τ : F →ₐ[ℚ] T) (x : F),
    place.valuation T (τ x) = (restriction τ).val.valuation F x

section Marked

variable {K : TotallyRealField} {E : MarkedCarrier K} [NumberField E.F]
variable {T : Type} [Field T] [NumberField T]

/-- Conjugate of the nonzero marked curve coefficient, as a unit of `T`. -/
def conjugateCoefficient (τ : E.F →ₐ[ℚ] T) : Tˣ :=
  Units.mk0 (τ E.B) (map_ne_zero τ |>.mpr E.B_ne_zero)

/-- The involution on rational embeddings, by precomposition with `σ`. -/
def conjugateEmbedding (τ : E.F →ₐ[ℚ] T) : E.F →ₐ[ℚ] T :=
  τ.comp (E.sigma.restrictScalars ℚ).toAlgHom

theorem conjugateEmbedding_involutive (hσ : Function.Involutive E.sigma) :
    Function.Involutive (conjugateEmbedding (E := E) (T := T)) := by
  intro τ
  ext x
  exact congrArg τ (hσ x)

theorem conjugateEmbedding_ne (hσ : E.sigma ≠ AlgEquiv.refl)
    (τ : E.F →ₐ[ℚ] T) : conjugateEmbedding τ ≠ τ := by
  intro h
  apply hσ
  ext x
  apply τ.injective
  exact DFunLike.congr_fun h x

/-- The cubic twist ratio at an embedding, built from the actual curve parameter. -/
def conjugateTwist (τ : E.F →ₐ[ℚ] T) : Tˣ :=
  conjugateCoefficient (conjugateEmbedding τ) / conjugateCoefficient τ

@[simp]
theorem conjugateTwist_coe (τ : E.F →ₐ[ℚ] T) :
    (conjugateTwist τ : T) = τ (E.sigma E.B / E.B) := by
  simp [conjugateTwist, conjugateCoefficient, conjugateEmbedding]

theorem conjugateTwist_partner (hσ : Function.Involutive E.sigma)
    (τ : E.F →ₐ[ℚ] T) :
    conjugateTwist (conjugateEmbedding τ) = (conjugateTwist τ)⁻¹ := by
  simp [conjugateTwist, conjugateEmbedding_involutive hσ τ, inv_div]

/-- An indexed collection of restrictions at one split place suffices for
the valuation calculation. Moving the embedding applied to the coefficient
allows the mark to be placed in any coordinate. -/
theorem markedCoefficient_valuation {w : HeightOneSpectrum (NumberField.RingOfIntegers E.F)}
    (D : SplitEmbeddingFibre E.F T E.pStar)
    (hw : w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (hOther : ∀ w' : HeightOneSpectrum (NumberField.RingOfIntegers E.F),
      ((E.pStar : ℤ) : NumberField.RingOfIntegers E.F) ∈ w'.asIdeal →
      w' ≠ w → w'.valuation E.F E.B = 1)
    (τ : E.F →ₐ[ℚ] T) :
    cubeClassValuation D.place (cubeClass (conjugateCoefficient τ)) =
      if (D.restriction τ).val = w then 1 else 0 := by
  classical
  by_cases h : (D.restriction τ).val = w
  · rw [ite_eq_left h]
    apply (cubeClassValuation_of_value D.place (conjugateCoefficient τ) 1 ?_).trans
    · norm_num
    · change D.place.valuation T (τ E.B) = _
      rw [D.valuation_restrict, h, hw]
  · rw [ite_eq_right h]
    apply (cubeClassValuation_of_value D.place (conjugateCoefficient τ) 0 ?_).trans
    · norm_num
    · change D.place.valuation T (τ E.B) = _
      rw [D.valuation_restrict, hOther _ (D.restriction τ).property h]
      rfl

/-- The family of all marked coefficient classes has the identity valuation
matrix, using the chosen place of `T` for each embedding. -/
theorem markedCoefficient_valuation_matrix
    (D : (E.F →ₐ[ℚ] T) → SplitEmbeddingFibre E.F T E.pStar)
    (hMark : SinglePlaceMark E)
    (hPlace : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers E.F),
      ((E.pStar : ℤ) : NumberField.RingOfIntegers E.F) ∈ w.asIdeal →
      w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
      ∀ τ, ((D τ).restriction τ).val = w)
    (τ η : E.F →ₐ[ℚ] T) :
    cubeClassValuation (D τ).place (cubeClass (conjugateCoefficient η)) =
      if η = τ then 1 else 0 := by
  classical
  obtain ⟨w, hwAbove, hw, hOther⟩ := hMark
  rw [markedCoefficient_valuation (D τ) hw hOther, ← hPlace w hwAbove hw τ]
  simp only [Subtype.coe_inj, Equiv.apply_eq_iff_eq]

/-- Applying the genuine valuation matrix to the representatives gives
`-I`, hence the classes are linearly independent in the cube-class module. -/
theorem markedTwists_linearIndependent (n : ℕ)
    (reps : Fin n ↪ (E.F →ₐ[ℚ] T))
    (hSeparated : ∀ i j, conjugateEmbedding (reps i) ≠ reps j)
    (D : (E.F →ₐ[ℚ] T) → SplitEmbeddingFibre E.F T E.pStar)
    (hMark : SinglePlaceMark E)
    (hPlace : ∀ w : HeightOneSpectrum (NumberField.RingOfIntegers E.F),
      ((E.pStar : ℤ) : NumberField.RingOfIntegers E.F) ∈ w.asIdeal →
      w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
      ∀ τ, ((D τ).restriction τ).val = w) :
    LinearIndependent (ZMod 3) (fun i => cubeClass (conjugateTwist (reps i))) := by
  classical
  let valuations := LinearMap.pi fun j : Fin n =>
    cubeClassValuation (D (reps j)).place
  apply LinearIndependent.of_comp valuations
  apply linearIndependent_of_valuationMatrix n
  intro i j
  change cubeClassValuation (D (reps j)).place (cubeClass (conjugateTwist (reps i))) = _
  rw [conjugateTwist, cubeClass_div, (cubeClassValuation (D (reps j)).place).map_sub,
    markedCoefficient_valuation_matrix D hMark hPlace,
    markedCoefficient_valuation_matrix D hMark hPlace]
  simp [hSeparated, reps.injective.eq_iff]
  split <;> simp_all

end Marked

end TotallyRealH10.Sec3_MarkedDetection
