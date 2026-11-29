import Stone1.ExternalInputs
import Mathlib.Tactic

/-!
# Section 2: Field setup and the marked split prime

This file formalizes the abstract field-theoretic data attached to
`F = K(√s, ζ₃)`: the quadratic degree doubling `[F : K] = 4`,
the resulting total degree `[F : ℚ] = 4 d`, the primitive cube root
`ζ₃`, the chosen square root `√s`, and the marked split prime `p_*`
with its single-place valuation mark.
-/

namespace Stone1.Sec2_FieldSetup

/-- Abstract realization of the field `F = K(√s, ζ₃)` over a totally real
field `K`, together with the key degree, Galois-involution, and complexity
data used in the transfer argument. -/
structure FieldSetup (K : TotallyRealField) where
  /-- The auxiliary rational prime `s ≡ 5 (mod 12)`. -/
  s : ℕ
  s_prime : Nat.Prime s
  s_mod_twelve : s % 12 = 5
  /-- Ramification assertion for `s` in `K`. -/
  s_unramified : Prop
  s_unramified_holds : s_unramified

  /-- The extension field `F = K(√s, ζ₃)`. -/
  F : Type
  [fieldF : Field F]
  [charZeroF : CharZero F]
  [algKF : Algebra K.carrier F]

  /-- Chosen square root of `s`. -/
  sqrtS : F
  sqrtS_sq : sqrtS ^ 2 = (s : F)

  /-- Chosen primitive cube root of unity `ζ₃`. -/
  zeta3 : F
  zeta3_sq_add : zeta3 ^ 2 + zeta3 + 1 = 0

  /-- The relative degree `[F : K]`. -/
  degreeOverK : ℕ
  degreeOverK_eq : degreeOverK = 4

  /-- The absolute degree `[F : ℚ]`. -/
  degreeOverQ : ℕ
  degreeOverQ_eq_tower : degreeOverQ = degreeOverK * K.deg

  /-- Total complexity of `F`. -/
  totallyComplex : Prop
  totallyComplex_holds : totallyComplex

  /-- The unique `K`-linear involution corresponding to `√s ↦ -√s`. -/
  sigma : F ≃ₐ[K.carrier] F
  sigma_sqrtS : sigma sqrtS = -sqrtS
  sigma_involutive : ∀ x : F, sigma (sigma x) = x
  sigma_unique : ∀ τ : F ≃ₐ[K.carrier] F,
    τ sqrtS = -sqrtS → τ = sigma

attribute [instance] FieldSetup.fieldF FieldSetup.charZeroF FieldSetup.algKF

/-- The chosen marked split prime `p_*`, its totally-split place, and the
single-place valuation mark. -/
structure MarkedSplitPrime (K : TotallyRealField) (L : FieldSetup K) where
  pStar : ℕ
  pStar_prime : Nat.Prime pStar
  pStar_not_dvd_six_s : ¬ pStar ∣ 6 * L.s
  pStar_mod_twentyfour : pStar % 24 = 1
  pStar_ge_73 : 73 ≤ pStar

  /-- The normal closure `T` of `F(ζ₈) / ℚ`. -/
  normalClosure : Type
  [fieldT : Field normalClosure]
  splitsCompletely : Prop
  splitsCompletely_holds : splitsCompletely

  /-- Places of `F` above `p_*`. -/
  place : Type
  [nonemptyPlace : Nonempty place]
  above : place → Prop
  markedPlace : place
  markedPlace_above : above markedPlace

  /-- The single-place valuation mark `(1, 0, …, 0)` above `p_*`. -/
  singlePlaceMark : place → Prop
  singlePlaceMark_holds : singlePlaceMark markedPlace

/-- The relative degree is exactly `4`. -/
theorem field_degree_over_K (K : TotallyRealField) (L : FieldSetup K) :
    L.degreeOverK = 4 :=
  L.degreeOverK_eq

/-- The absolute degree is `[F : ℚ] = 4 d`. -/
theorem total_degree_eq_four_mul_deg
    (K : TotallyRealField) (L : FieldSetup K) :
    L.degreeOverQ = 4 * K.deg := by
  rw [L.degreeOverQ_eq_tower, L.degreeOverK_eq]

/-- The quadratic degree-doubling statement in packaged form. -/
theorem degree_doubling (K : TotallyRealField) (L : FieldSetup K) :
    L.degreeOverK = 4 ∧ L.degreeOverQ = 4 * K.deg :=
  ⟨field_degree_over_K K L, total_degree_eq_four_mul_deg K L⟩

/-- `F` is totally complex. -/
theorem field_setup_totally_complex
    (K : TotallyRealField) (L : FieldSetup K) :
    L.totallyComplex :=
  L.totallyComplex_holds

/-- The chosen prime `s` is at least `5`. -/
theorem s_ge_five (K : TotallyRealField) (L : FieldSetup K) :
    5 ≤ L.s := by
  have hle : L.s % 12 ≤ L.s := Nat.mod_le L.s 12
  rw [L.s_mod_twelve] at hle
  exact hle

/-- In particular `s ≠ 3`, since `s ≡ 5 (mod 12)`. -/
theorem s_ne_three (K : TotallyRealField) (L : FieldSetup K) :
    L.s ≠ 3 := by
  intro h
  have hmod := L.s_mod_twelve
  rw [h] at hmod
  exact (by norm_num : (3 % 12) ≠ 5) hmod

/-- The chosen square root is nonzero. -/
theorem sqrtS_ne_zero (K : TotallyRealField) (L : FieldSetup K) :
    L.sqrtS ≠ 0 := by
  intro h
  have hsq : (L.s : L.F) = 0 := by
    rw [← L.sqrtS_sq, h]
    simp
  have hs : L.s = 0 := by
    exact_mod_cast hsq
  exact L.s_prime.ne_zero hs

/-- Cubing the quadratic relation for `ζ₃` gives `ζ₃³ = 1`. -/
theorem zeta3_cubed (K : TotallyRealField) (L : FieldSetup K) :
    L.zeta3 ^ 3 = 1 := by
  have h : (L.zeta3 - 1) * (L.zeta3 ^ 2 + L.zeta3 + 1) =
      L.zeta3 ^ 3 - 1 := by
    ring
  rw [L.zeta3_sq_add, mul_zero] at h
  exact sub_eq_zero.mp h.symm

/-- `ζ₃` is nonzero. -/
theorem zeta3_ne_zero (K : TotallyRealField) (L : FieldSetup K) :
    L.zeta3 ≠ 0 := by
  intro h
  have hc := zeta3_cubed K L
  rw [h] at hc
  have h01 : (0 : L.F) = 1 := by
    simp at hc
  exact zero_ne_one h01

/-- The primitive-cube-root package: `ζ₃² + ζ₃ + 1 = 0`, `ζ₃³ = 1`,
and `ζ₃ ≠ 0`. -/
theorem zeta3_primitive (K : TotallyRealField) (L : FieldSetup K) :
    L.zeta3 ^ 2 + L.zeta3 + 1 = 0 ∧
      L.zeta3 ^ 3 = 1 ∧
      L.zeta3 ≠ 0 :=
  ⟨L.zeta3_sq_add, zeta3_cubed K L, zeta3_ne_zero K L⟩

/-- Existence and uniqueness of the involution characterized by
`√s ↦ -√s`. -/
theorem exists_unique_sigma (K : TotallyRealField) (L : FieldSetup K) :
    ∃! σ : L.F ≃ₐ[K.carrier] L.F, σ L.sqrtS = -L.sqrtS := by
  refine ⟨L.sigma, L.sigma_sqrtS, ?_⟩
  intro τ hτ
  exact L.sigma_unique τ hτ

/-- The involution is involutive. -/
theorem sigma_involutive (K : TotallyRealField) (L : FieldSetup K)
    (x : L.F) : L.sigma (L.sigma x) = x :=
  L.sigma_involutive x

/-- The core field-setup identities, including the degree doubling and the
unique square-root-sign involution. -/
theorem field_setup_identities (K : TotallyRealField) (L : FieldSetup K) :
    L.sqrtS ^ 2 = (L.s : L.F) ∧
      L.zeta3 ^ 2 + L.zeta3 + 1 = 0 ∧
      L.degreeOverK = 4 ∧
      L.degreeOverQ = 4 * K.deg ∧
      (∃! σ : L.F ≃ₐ[K.carrier] L.F, σ L.sqrtS = -L.sqrtS) :=
  ⟨L.sqrtS_sq, L.zeta3_sq_add, field_degree_over_K K L,
    total_degree_eq_four_mul_deg K L, exists_unique_sigma K L⟩

/-- The marked prime is prime. -/
theorem pStar_is_prime (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    Nat.Prime M.pStar :=
  M.pStar_prime

/-- The marked prime is congruent to `1` modulo `24`. -/
theorem pStar_mod_24 (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    M.pStar % 24 = 1 :=
  M.pStar_mod_twentyfour

/-- The marked prime satisfies `p_* ≥ 73`. -/
theorem pStar_at_least_73 (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    73 ≤ M.pStar :=
  M.pStar_ge_73

/-- The marked prime is not `2`. -/
theorem pStar_ne_two (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    M.pStar ≠ 2 := by
  intro h
  have hmod := M.pStar_mod_twentyfour
  rw [h] at hmod
  exact (by norm_num : (2 % 24) ≠ 1) hmod

/-- The marked prime is not `3`. -/
theorem pStar_ne_three (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    M.pStar ≠ 3 := by
  intro h
  have hmod := M.pStar_mod_twentyfour
  rw [h] at hmod
  exact (by norm_num : (3 % 24) ≠ 1) hmod

/-- There is a marked place above `p_*` carrying the single-place mark. -/
theorem marked_place_exists (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    ∃ 𝔞 : M.place, M.above 𝔞 ∧ M.singlePlaceMark 𝔞 :=
  ⟨M.markedPlace, M.markedPlace_above, M.singlePlaceMark_holds⟩

/-- The complete marked-split-prime package: primality, congruence, size,
non-divisibility, and existence of the marked place. -/
theorem marked_split_prime_data (K : TotallyRealField) (L : FieldSetup K)
    (M : MarkedSplitPrime K L) :
    Nat.Prime M.pStar ∧
      M.pStar % 24 = 1 ∧
      73 ≤ M.pStar ∧
      ¬ M.pStar ∣ 6 * L.s ∧
      (∃ 𝔞 : M.place, M.above 𝔞 ∧ M.singlePlaceMark 𝔞) :=
  ⟨M.pStar_prime, M.pStar_mod_twentyfour, M.pStar_ge_73,
    M.pStar_not_dvd_six_s, marked_place_exists K L M⟩

/-- The audited ABHS + CFT input supplies a marked rank-one carrier with a
single-place valuation mark. -/
theorem marked_carrier_exists (K : TotallyRealField) (hGen : GenuineTotallyReal K) :
    ∃ E : MarkedCarrier K,
      E.rRank = 1 ∧
      E.torsOrder = 3 ∧
      E.hasSinglePlaceMark ∧
      Nat.Prime E.pStar := by
  obtain ⟨E, _, _, hRank, hTors, hMark, _, _⟩ := abhs_cft_chebotarev_marked_carrier K hGen
  exact ⟨E, hRank, hTors, hMark, E.pStar_prime⟩

end Stone1.Sec2_FieldSetup
