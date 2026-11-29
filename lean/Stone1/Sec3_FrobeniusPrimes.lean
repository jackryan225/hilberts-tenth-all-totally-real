import Stone1.ExternalInputs
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# §3. Frobenius-detecting primes

This file formalises the abstract content of Proposition `prop:frob-primes`:

* the conjugate ratio `r_B = σ(B)/B`;
* the inverse relation for an involution `σ`;
* non-cubicity is invariant under passing to the inverse;
* the valuation-matrix argument giving linear independence over `𝔽₃`;
* the Kummer-theoretic count of non-trivial characters;
* the Chebotarev input producing a positive-density/infinite prime set;
* the finite-exception reduction used in §4.
-/

namespace Stone1.Sec3_FrobeniusPrimes

open Stone1

/-- Alias for genuine positive relative upper density in the rational primes
(note: primes have natural density `0` in `ℕ`; density here is always relative
to the rational primes `π(N)`). -/
abbrev HasPositiveNaturalDensity (P : Set ℕ) : Prop :=
  Stone1.HasPositiveRelativePrimeDensity P

/-- The abstract Chebotarev prime set together with the properties explicitly
recorded by the audited external input. -/
structure FrobeniusPrimeSet where
  primes : Set ℕ
  infinite_primes : Set.Infinite primes
  prime_of_mem : ∀ p : ℕ, p ∈ primes → Nat.Prime p

/-- The combined §§2–3 Chebotarev input gives a nonempty Frobenius prime set. -/
theorem exists_frobeniusPrimeSet
    (K : TotallyRealField) (hGen : GenuineTotallyReal K) :
    Nonempty (FrobeniusPrimeSet) := by
  obtain ⟨_, P, _, _, _, _, hDens, _⟩ := abhs_cft_chebotarev_marked_carrier K hGen
  exact ⟨{ primes := P, infinite_primes := hDens.infinite, prime_of_mem := hDens.1 }⟩

/-- Existence of a genuine marked carrier together with a positive-relative-density
set of rational detecting primes. -/
theorem exists_positiveDensity_frobeniusPrimeSet
    (K : TotallyRealField) (hGen : GenuineTotallyReal K) :
    ∃ (E : MarkedCarrier K) (P : Set ℕ),
      GenuineMarkedCarrier K E ∧
      E.hasSinglePlaceMark ∧
      HasPositiveNaturalDensity P ∧
        (∀ p : ℕ, p ∈ P → Nat.Prime p) ∧
        (∀ p : ℕ, p ∈ P → E.isDetectingPrime p) := by
  obtain ⟨E, P, hGenE, _, _, hMark, hDens, hDet⟩ :=
    abhs_cft_chebotarev_marked_carrier K hGen
  exact ⟨E, P, hGenE, hMark, hDens, hDens.1, hDet⟩

/-! ### The conjugate ratio `r_B = σ(B)/B` -/

/-- The conjugate ratio `r_B = σ(B)/B`. -/
def conjugateRatio
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F) : E.F :=
  σ E.B / E.B

/-- For an involution `σ`, the conjugate ratio satisfies `σ(r_B) = r_B⁻¹`. -/
theorem conjugateRatio_sigma_inv
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (hσ : ∀ x : E.F, σ (σ x) = x) :
    σ (conjugateRatio σ) = (conjugateRatio σ)⁻¹ := by
  unfold conjugateRatio
  rw [map_div₀, hσ E.B, inv_div]

/-- Since `r_B = σ(B)/B` with `B ≠ 0`, the conjugate ratio is nonzero. -/
theorem conjugateRatio_ne_zero
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F) (hB : E.B ≠ 0) :
    conjugateRatio σ ≠ 0 := by
  unfold conjugateRatio
  have hsB : σ E.B ≠ 0 := by
    intro h
    apply hB
    have h' := congrArg (fun x : E.F => σ.symm x) h
    simpa using h'
  exact div_ne_zero hsB hB

/-- The property that an element is a cube. -/
def IsCubeElement {F : Type} [Field F] (x : F) : Prop :=
  ∃ y : F, y ^ 3 = x

/-- In a field, being a cube is invariant under inversion. -/
theorem isCubeElement_inv_iff {F : Type} [Field F] (x : F) :
    IsCubeElement x⁻¹ ↔ IsCubeElement x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    rw [inv_pow, hy, inv_inv]
  · rintro ⟨y, hy⟩
    refine ⟨y⁻¹, ?_⟩
    rw [inv_pow, hy]

/-- If `σ(r_B) = r_B⁻¹`, then non-cubicity of `r_B` is equivalent to
non-cubicity of its conjugate. -/
theorem not_cubeElement_sigma_of_not_cube
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (x : E.F) (hinv : σ x = x⁻¹)
    (hx : ¬ IsCubeElement x) :
    ¬ IsCubeElement (σ x) := by
  intro h
  apply hx
  rw [hinv] at h
  exact (isCubeElement_inv_iff x).mp h

/-! ### The valuation-matrix argument over `𝔽₃` -/

/-- If the valuation matrix of the classes is `-I_n`, then those classes are
linearly independent over `𝔽₃`.  This is the abstract form of the argument
selecting one representative from each pair `{τ, τσ}`. -/
theorem linearIndependent_of_valuationMatrix
    (n : ℕ) (b : Fin n → (Fin n → ZMod 3))
    (h : ∀ i j : Fin n,
      b i j = if i = j then (-1 : ZMod 3) else 0) :
    LinearIndependent (ZMod 3) b := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  have hcoord : (∑ j : Fin n, g j • b j) i = 0 := by
    rw [hsum]
    rfl
  have hsingle :
      (∑ j : Fin n, g j • b j) i = g i * (-1 : ZMod 3) := by
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [h i i]
    · intro j _ hji
      simp [h j i, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsingle] at hcoord
  have hneg : -(g i) = 0 := by
    simpa using hcoord
  exact neg_eq_zero.mp hneg

/-! ### Kummer-theoretic counting -/

/-- The Kummer character group of order `3^n`. -/
abbrev KummerCharacter (n : ℕ) := Fin n → ZMod 3

/-- The subset of characters which are nontrivial in every coordinate. -/
def NontrivialEverywhere {n : ℕ} (χ : KummerCharacter n) : Prop :=
  ∀ i : Fin n, χ i ≠ 0

/-- The abstract Galois group has `3^n` elements. -/
theorem card_kummerGroup (n : ℕ) :
    Fintype.card (KummerCharacter n) = 3 ^ n := by
  simp [KummerCharacter, ZMod.card]

/-- There are `2^n` choices of nontrivial action on each of the `n` radicals. -/
theorem card_nontrivialChoices (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- The sign action `±1` on a Kummer character. -/
def signAction {n : ℕ} (ε : Fin n → Bool) (χ : KummerCharacter n) :
    KummerCharacter n :=
  fun i => if ε i then -χ i else χ i

/-- Multiplication by `±1` preserves non-vanishing in every coordinate. -/
theorem signAction_preserves_nonvanishing
    {n : ℕ} (ε : Fin n → Bool) (χ : KummerCharacter n)
    (hχ : ∀ i : Fin n, χ i ≠ 0) :
    ∀ i : Fin n, signAction ε χ i ≠ 0 := by
  intro i
  unfold signAction
  split_ifs with h
  · intro hzero
    exact hχ i (neg_eq_zero.mp hzero)
  · exact hχ i

/-! ### Density formula and the finite-exception reduction -/

/-- The degree `m = [F : ℚ] = 4d`. -/
def mOfDegree (d : ℕ) : ℕ := 4 * d

/-- Concretely, `m/2 = 2d`. -/
theorem mOfDegree_half (d : ℕ) : mOfDegree d / 2 = 2 * d := by
  unfold mOfDegree
  omega

/-- The Chebotarev density expression `(2/3)^{m/2} / [T : ℚ]`. -/
noncomputable def chebotarevDensity (m Tdeg : ℕ) : ℝ :=
  ((2 : ℝ) / 3) ^ (m / 2) / (Tdeg : ℝ)

/-- The density is positive whenever `[T : ℚ] > 0`. -/
theorem chebotarevDensity_pos {m Tdeg : ℕ} (hT : 0 < Tdeg) :
    0 < chebotarevDensity m Tdeg := by
  unfold chebotarevDensity
  have h23 : (0 : ℝ) < (2 : ℝ) / 3 := by norm_num
  have hT' : (0 : ℝ) < (Tdeg : ℝ) := Nat.cast_pos.mpr hT
  exact div_pos (pow_pos h23 (m / 2)) hT'

/-- Removing finitely many rational primes from an infinite set leaves an
infinite set. -/
theorem infinite_sdiff_finite
    {α : Type} {s t : Set α}
    (hs : Set.Infinite s) (ht : Set.Finite t) :
    Set.Infinite (s \ t) := by
  intro hfin
  apply hs
  have hunion : Set.Finite ((s \ t) ∪ t) := hfin.union ht
  exact hunion.subset (by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inr hxt
    · exact Or.inl ⟨hx, hxt⟩)

/-! ### The local failure of cubicity -/

/-- `x` is not a cube at every place `w` above `ℓ`. -/
def NotCubeAtEveryPlaceAbove
    {F : Type} [Field F]
    (PlaceF : Type) (placeAbove : PlaceF → ℕ → Prop)
    (isCubeAt : PlaceF → F → Prop) (x : F) (ℓ : ℕ) : Prop :=
  ∀ w : PlaceF, placeAbove w ℓ → ¬ isCubeAt w x

/-- The prime set detects every conjugate cubic twist. -/
def DetectsAllConjugateTwists
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (PlaceF : Type) (placeAbove : PlaceF → ℕ → Prop)
    (isCubeAt : PlaceF → E.F → Prop) (P : Set ℕ) : Prop :=
  ∀ ℓ : ℕ, ℓ ∈ P →
    NotCubeAtEveryPlaceAbove
      PlaceF placeAbove isCubeAt (conjugateRatio σ) ℓ

/-- A single Frobenius-detecting prime: it is prime, congruent to `1` modulo
`24`, splits completely in `T`, and detects the conjugate twist locally. -/
def IsFrobeniusDetectingPrime
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (PlaceF : Type) (placeAbove : PlaceF → ℕ → Prop)
    (isCubeAt : PlaceF → E.F → Prop)
    (splitsCompletely : ℕ → Prop) (ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ ℓ % 24 = 1 ∧ splitsCompletely ℓ ∧
    NotCubeAtEveryPlaceAbove
      PlaceF placeAbove isCubeAt (conjugateRatio σ) ℓ

/-- A prime set all of whose elements are Frobenius-detecting detects every
conjugate cubic twist. -/
theorem detectsAllConjugateTwists_of_forall
    {K : TotallyRealField} {E : MarkedCarrier K}
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (PlaceF : Type) (placeAbove : PlaceF → ℕ → Prop)
    (isCubeAt : PlaceF → E.F → Prop)
    (splitsCompletely : ℕ → Prop) (P : Set ℕ)
    (hP : ∀ p : ℕ, p ∈ P →
      IsFrobeniusDetectingPrime
        σ PlaceF placeAbove isCubeAt splitsCompletely p) :
    DetectsAllConjugateTwists σ PlaceF placeAbove isCubeAt P := by
  intro p hp
  obtain ⟨_, _, _, hnc⟩ := hP p hp
  exact hnc

/-- **Proposition (Frobenius-detecting primes).**

Chebotarev supplies a prime set of genuine positive relative upper density in
the primes.  Removing any finite set of exceptional primes preserves positive
relative upper density (`HasPositiveRelativePrimeDensity.sdiff_finite`). -/
theorem frobeniusDetecting_primes_positiveDensity
    (K : TotallyRealField) (E : MarkedCarrier K)
    (P₀ : Set ℕ) (hDens₀ : HasPositiveRelativePrimeDensity P₀)
    (hDet₀ : ∀ p ∈ P₀, E.isDetectingPrime p)
    (σ : E.F ≃ₐ[K.carrier] E.F)
    (PlaceF : Type) (placeAbove : PlaceF → ℕ → Prop)
    (isCubeAt : PlaceF → E.F → Prop)
    (splitsCompletely : ℕ → Prop)
    (bad : Set ℕ) (hBad : Set.Finite bad)
    (hGood : ∀ p : ℕ, E.isDetectingPrime p → p ∉ bad →
      IsFrobeniusDetectingPrime
        σ PlaceF placeAbove isCubeAt splitsCompletely p) :
    ∃ P : Set ℕ,
      HasPositiveNaturalDensity P ∧
        ∀ p : ℕ, p ∈ P →
          IsFrobeniusDetectingPrime
            σ PlaceF placeAbove isCubeAt splitsCompletely p := by
  let P : Set ℕ := P₀ \ bad
  have hDens : HasPositiveNaturalDensity P := hDens₀.sdiff_finite hBad
  refine ⟨P, hDens, ?_⟩
  intro p hp
  exact hGood p (hDet₀ p hp.1) hp.2

end Stone1.Sec3_FrobeniusPrimes
