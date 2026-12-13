import TotallyRealH10.Wave3_CarrierAndFrobenius

set_option autoImplicit false

/-!
# Wave 5: Selmer group, local torsion and the Frobenius criterion

This file sharpens the three arithmetic residuals of `Wave3_CarrierAndFrobenius`
(`SelmerUpperBound` for `step2_rank_two`; the split fibre `D`/`hPlace` and the
Kummer–Chebotarev bridge `hBridge` for `prop_3_1`) using only Mathlib,
`External.ExternalInputs` and `Sec2_SelmerLinearAlgebra`. No `sorry`, no custom axioms.

## Proved here

* **Genuine `φ`-Selmer group.** `selmerGroup` / `selmerSubmodule`: the classes in
  `F^×/F^{×3}` satisfying the local Kummer condition `g_v ∈ W_v(A)` at every finite place
  `v` (completions `v.adicCompletion F`). It is a subgroup by the imported Kummer homomorphism
  `ThreeIsogenyKummerMap` applied over each completion (`mul_mem_kummerImage`,
  `inv_mem_kummerImage`). The global Kummer image lies in it (`kummerHom_mem_selmer`).
* **Reduction of `SelmerUpperBound`.** `selmerUpperBound_of_selmer`: from
  `dim_{𝔽₃} S(B) ≤ 2` for the genuine Selmer group; `selmerUpperBound_iff_card`: the residual is
  equivalent to `#E_B(F)/φE_B(F) ≤ 9`; `step2_rank_two_of_selmer`: `finrank ℤ E_B(F) = 2` on the
  Wave 3 carrier from the genuine Selmer bound.
* **Lemma 2.1 (second assertion) from the imported reciprocity and duality.**
  `symbol_sum_eq_zero` (product formula localized to `V` via local self-annihilation
  `ThreeIsogenyLocalDuality`), `selmer_dot_eq_zero` (the tame formula turns it into
  `⟨ev(g), ν(g')⟩ = 0`, which is the `hRec` hypothesis of
  `Sec2_SelmerLinearAlgebra.LocalLineSelmerSetup.selmer_comparison`), `symbol_two_places`
  (two-place reciprocity, for `ev_{(m₁)}[ρ] ≠ 0`).
* **Lemma 2.1 (third assertion) for `ρ ⟶ B`.** `selmerUpperBound_of_comparison`:
  `dim S(B) ≤ dim S(ρ) + 3 - 2r₀ ≤ 2` from `dim S(ρ) ≤ 1` and `r₀ ≥ 1`.
* **Local torsion** (for `[3]E_B(F)` in `Wave5_CMRankOneElimination`), from
  `FormalLogIntegrality`: `kernelOfReduction_torsionFree` (no torsion of `v`-unit order in the
  kernel of reduction), `torsion_x_integral` (Nagell–Lutz-type integrality),
  `phi_some_inKernel` (explicit computation: `Q - [ζ]Q` lies in the kernel of reduction when
  `v(x(Q)) > 0`), `torsion_x_eq_zero` and `torsion_dichotomy` (a torsion point of `v`-unit
  order has `x = 0`, i.e. lies in `{(0,0), (0,-B)}`, or `v(x) = 0`).
* **Frobenius criterion for Proposition 3.1.** `units_cube_iff`, `zmod_cube_iff` (cubic Euler
  criterion in `𝔽_p`), `padic_cube_iff_residue` (Hensel), and
  `detectsCubicTwist_of_frobenius` / `detectsCubicTwist_iff_frobenius`: at a split prime
  `p ≡ 1 (mod 24)`, `DetectsCubicTwist F r p` holds iff `ū^{(p-1)/3} ≠ 1` for the residues of `r`
  at every place above `p`.

## Remaining classical inputs (not provable from the current imports)

1. **Finiteness of `S(A)`** (class group + `S`-unit theorem exact sequence; Mathlib's
   `IsDedekindDomain.selmerGroup` has the finiteness as a TODO).
2. **The local lines at tame places** (`dim W_v(A) = 1`, unit line vs. ramified line, via the
   formal group and Hensel), needed to instantiate `LocalLineSelmerSetup` from `selmerGroup`.
3. **Proposition 2.2 (`dim S(ρ) = 1`)**: needs Kummer theory of `F(∛S(A₀))/F` inside a ray class
   field and Chebotarev for it. **Caveat:** `Wave3.step1_of_prime` chooses `ρ` by
   `exists_singlePlaceMark_mod_six` and does not require `p_*` to split completely, so the
   Wave 3 carrier is not the paper's; `dim S(B) ≤ 2` is only available after Step 1 is rebuilt
   on the Proposition 2.2 `ρ` with `p_* ≡ 1 (mod 24)` split completely in `T`.
4. **Full torsion bound `E_B(F)_tors = E_B[φ]`**: the paper's Step 3 needs the ramified extension
   `ℚ_{p_*}(∛B)` and the Galois action on the reduction; here only the good-place dichotomy
   is proved.
5. **Proposition 3.1 bridge** (`KummerChebotarevData`, split fibre `D`): construction of the Kummer
   field `M/ℚ`, `Gal(M/T) ≅ 𝔽₃ⁿ`, and identification of Frobenius with residue powers
   `ū^{(p-1)/3}` in `M`; the last local step is `detectsCubicTwist_iff_frobenius`. The CM
   Frobenius trace / Hasse bound / Deuring are not needed for `DetectsCubicTwist` and are not
   in Mathlib.
-/

namespace TotallyRealH10.Wave5_SelmerAndFrobenius

open NumberField IsDedekindDomain
open TotallyRealH10.External
open TotallyRealH10.Sec2_MarkedCurvePoints

section KummerImageAlgebra

variable {L : Type} [Field L]

/-- Every element of `KummerImage A` is `kummerRep A P · t³` for a point `P` of `E_A(L)`. -/
theorem mem_kummerImage_iff [CharZero L] [DecidableEq L] {A : L} (hA : A ≠ 0) (c : L) :
    c ∈ KummerImage A ↔
      ∃ (P : (markedCurve A).toAffine.Point) (t : L), t ≠ 0 ∧ c = kummerRep A P * t ^ 3 := by
  constructor
  · rintro ⟨t, ht, h | h | ⟨x, y, hy, heq, rfl⟩⟩
    · exact ⟨0, t, ht, by rw [h]; simp [kummerRep]⟩
    · refine ⟨.some 0 0 (model_nonsingular hA (by simp)), t, ht, ?_⟩
      simp only [kummerRep, ↓reduceIte]
      field_simp
      linear_combination h
    · refine ⟨.some x y (model_nonsingular hA heq), t, ht, ?_⟩
      simp [kummerRep, hy]
  · rintro ⟨P, t, ht, rfl⟩
    cases P with
    | zero => exact ⟨t, ht, Or.inl (by simp [kummerRep])⟩
    | some x y h =>
      by_cases hy : y = 0
      · refine ⟨t, ht, Or.inr (Or.inl ?_)⟩
        simp only [kummerRep, hy, ↓reduceIte]
        field_simp
      · have heq : y * (y + A) = x ^ 3 := (model_equation A x y).1 h.1
        exact ⟨t, ht, Or.inr (Or.inr ⟨x, y, hy, heq, by simp [kummerRep, hy]⟩)⟩


theorem kummerRep_ne_zero' [DecidableEq L] {A : L} (hA : A ≠ 0)
    (P : (markedCurve A).toAffine.Point) : kummerRep A P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    change (if y = 0 then A⁻¹ else y) ≠ 0
    split_ifs with hy
    · exact inv_ne_zero hA
    · exact hy

theorem one_mem_kummerImage (A : L) : (1 : L) ∈ KummerImage A :=
  ⟨1, one_ne_zero, Or.inl (by ring)⟩

theorem ne_zero_of_mem_kummerImage [CharZero L] {A : L} (hA : A ≠ 0) {c : L}
    (hc : c ∈ KummerImage A) : c ≠ 0 := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff hA c).1 hc
  exact mul_ne_zero (kummerRep_ne_zero' hA P) (pow_ne_zero _ ht)

/-- `KummerImage A` is stable under multiplication by nonzero cubes. -/
theorem mul_cube_mem_kummerImage [CharZero L] {A : L} (hA : A ≠ 0) {c s : L}
    (hc : c ∈ KummerImage A) (hs : s ≠ 0) : c * s ^ 3 ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff hA c).1 hc
  exact (mem_kummerImage_iff hA _).2 ⟨P, t * s, mul_ne_zero ht hs, by ring⟩

/-- **The local Kummer image is a subgroup** (multiplicativity), from the imported
3-isogeny Kummer homomorphism applied over `L`. -/
theorem mul_mem_kummerImage (hK : ThreeIsogenyKummerMap) [CharZero L] {ζ A : L}
    (hz : ζ ^ 2 + ζ + 1 = 0) (hA : A ≠ 0) {c d : L}
    (hc : c ∈ KummerImage A) (hd : d ∈ KummerImage A) : c * d ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff hA c).1 hc
  obtain ⟨Q, u, hu, rfl⟩ := (mem_kummerImage_iff hA d).1 hd
  obtain ⟨w, hw, hPQ⟩ := (hK L ζ A hz hA).1 P Q
  refine (mem_kummerImage_iff hA _).2 ⟨P + Q, t * u / w, div_ne_zero (mul_ne_zero ht hu) hw, ?_⟩
  rw [hPQ]
  field_simp

/-- **The local Kummer image is a subgroup** (inverses). -/
theorem inv_mem_kummerImage (hK : ThreeIsogenyKummerMap) [CharZero L] {ζ A : L}
    (hz : ζ ^ 2 + ζ + 1 = 0) (hA : A ≠ 0) {c : L} (hc : c ∈ KummerImage A) :
    c⁻¹ ∈ KummerImage A := by
  classical
  obtain ⟨P, t, ht, rfl⟩ := (mem_kummerImage_iff hA c).1 hc
  obtain ⟨w, hw, hP⟩ := (hK L ζ A hz hA).1 P (-P)
  rw [add_neg_cancel] at hP
  have h0 : kummerRep A (0 : (markedCurve A).toAffine.Point) = 1 := rfl
  rw [h0] at hP
  have hrP := kummerRep_ne_zero' hA P
  have hrQ := kummerRep_ne_zero' hA (-P)
  refine (mem_kummerImage_iff hA _).2 ⟨-P, w / t, div_ne_zero hw ht, ?_⟩
  field_simp
  linear_combination hP

end KummerImageAlgebra


/-! ## The genuine `φ`-Selmer group `S(A) ⊆ F^×/F^{×3}` -/

section SelmerGroup

open Sec3_MarkedDetection Wave3_CarrierAndFrobenius

variable {F : Type} [Field F] [NumberField F]

instance (v : Place F) : CharZero (v.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective

/-- The local `φ`-Selmer conditions of `E_A : y(y + A) = x³` at every finite place: the
image of `u` in `F_v` lies in the local Kummer image `W_v(A) = δ_φ(E_A(F_v))`. (The complex
places impose no condition.) -/
def SelmerCond (A : F) (u : Fˣ) : Prop :=
  ∀ v : Place F, algebraMap F (v.adicCompletion F) (u : F) ∈
    KummerImage (algebraMap F (v.adicCompletion F) A)

variable (hK : ThreeIsogenyKummerMap) {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0)

omit hK in
theorem map_zeta_eq {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place F) :
    (algebraMap F (v.adicCompletion F) ζ) ^ 2 + algebraMap F (v.adicCompletion F) ζ + 1 = 0 := by
  have := congrArg (algebraMap F (v.adicCompletion F)) hz
  simpa using this

/-- **The genuine `φ`-Selmer group** `S(A) = {g ∈ F^×/F^{×3} : g_v ∈ W_v(A) ∀ v}`, a subgroup
by the imported Kummer homomorphism over every completion `F_v`. -/
noncomputable def selmerGroup (A : F) (hA : A ≠ 0) : AddSubgroup (CubeClass F) where
  carrier := {g | ∃ u : Fˣ, cubeClass u = g ∧ SelmerCond A u}
  zero_mem' := ⟨1, rfl, fun v => by simpa using one_mem_kummerImage _⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl, hu⟩ ⟨u', rfl, hu'⟩
    refine ⟨u * u', cubeClass_mul u u', fun v => ?_⟩
    have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
    simpa using mul_mem_kummerImage hK (map_zeta_eq hz v) hAv (hu v) (hu' v)
  neg_mem' := by
    rintro _ ⟨u, rfl, hu⟩
    refine ⟨u⁻¹, ?_, fun v => ?_⟩
    · change Additive.ofMul (QuotientGroup.mk' _ u⁻¹) = -Additive.ofMul (QuotientGroup.mk' _ u)
      rw [map_inv, ofMul_inv]
    · have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
      simpa using inv_mem_kummerImage hK (map_zeta_eq hz v) hAv (hu v)

/-- Membership in `S(A)` may be tested on any representative. -/
theorem mem_selmerGroup_iff {A : F} (hA : A ≠ 0) (u : Fˣ) :
    cubeClass u ∈ selmerGroup hK hz A hA ↔ SelmerCond A u := by
  refine ⟨?_, fun h => ⟨u, rfl, h⟩⟩
  rintro ⟨u', hu'u, hu'⟩ v
  have hmk : QuotientGroup.mk' (powMonoidHom 3 : Fˣ →* Fˣ).range u' =
      QuotientGroup.mk' (powMonoidHom 3 : Fˣ →* Fˣ).range u := hu'u
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
  obtain ⟨t, ht⟩ := hmk
  have hu : (u : F) = (u' : F) * (t : F) ^ 3 := by
    have := congrArg Units.val ht
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at this
    rw [this]; simp
  have hAv : algebraMap F (v.adicCompletion F) A ≠ 0 := by simpa using hA
  rw [hu, map_mul, map_pow]
  exact mul_cube_mem_kummerImage hAv (hu' v) (by simp)

/-- The `φ`-Selmer group as an `𝔽₃`-subspace of `F^×/F^{×3}`. -/
noncomputable def selmerSubmodule (A : F) (hA : A ≠ 0) : Submodule (ZMod 3) (CubeClass F) :=
  AddSubgroup.toZModSubmodule 3 (selmerGroup hK hz A hA)

theorem mem_selmerSubmodule {A : F} (hA : A ≠ 0) (g : CubeClass F) :
    g ∈ selmerSubmodule hK hz A hA ↔ g ∈ selmerGroup hK hz A hA := Iff.rfl

end SelmerGroup


/-! ## The Kummer image lies in `S(B)`; reduction of `SelmerUpperBound` to `dim S(B) ≤ 2` -/

section KummerInSelmer

open Sec3_MarkedDetection Wave3_CarrierAndFrobenius

variable {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F] [NumberField E.F]

open scoped Classical in
/-- **Global-to-local compatibility of the Kummer map.** The representative `kummerRep B P` of
`δ_φ(P)` for `P ∈ E_B(F)` lies, at every finite place `v`, in the local Kummer image
`W_v(B)`. -/
theorem kummerUnit_selmerCond (P : E.points) :
    SelmerCond E.B (kummerUnit E P) := by
  intro v
  have hBv : algebraMap E.F (v.adicCompletion E.F) E.B ≠ 0 := by simpa using E.B_ne_zero
  change algebraMap E.F (v.adicCompletion E.F) (kummerRep E.B P) ∈ _
  cases P with
  | zero => simpa [kummerRep] using one_mem_kummerImage _
  | some x y h =>
    change algebraMap E.F (v.adicCompletion E.F) (if y = 0 then E.B⁻¹ else y) ∈ _
    split_ifs with hy
    · refine ⟨1, one_ne_zero, Or.inr (Or.inl ?_)⟩
      rw [map_inv₀, inv_mul_cancel₀ hBv, one_pow]
    · have heq : y * (y + E.B) = x ^ 3 := (model_equation E.B x y).1 h.1
      refine ⟨1, one_ne_zero, Or.inr (Or.inr ⟨algebraMap E.F _ x, algebraMap E.F _ y,
        by simpa using hy, ?_, by ring⟩)⟩
      have := congrArg (algebraMap E.F (v.adicCompletion E.F)) heq
      simpa using this

/-- **The Kummer image lies in the genuine Selmer group** `S(B)`. -/
theorem kummerHom_mem_selmer (hK : ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (P : E.points) : kummerHom E hK hz P ∈ selmerSubmodule hK hz E.B E.B_ne_zero :=
  (mem_selmerGroup_iff hK hz E.B_ne_zero _).2 (kummerUnit_selmerCond E P)

/-- **Reduction of the residual `SelmerUpperBound` to the genuine Selmer bound.**
`SelmerUpperBound` follows from `dim_{𝔽₃} S(B) ≤ 2` for the genuine `φ`-Selmer group. -/
theorem selmerUpperBound_of_selmer (hK : ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    [FiniteDimensional (ZMod 3) (selmerSubmodule hK hz E.B E.B_ne_zero)]
    (hdim : Module.finrank (ZMod 3) (selmerSubmodule hK hz E.B E.B_ne_zero) ≤ 2) :
    SelmerUpperBound E hK hz :=
  ⟨_, inferInstance, hdim, kummerHom_mem_selmer E hK hz⟩

omit [NumberField E.F] in
/-- **`SelmerUpperBound` is exactly `#E_B(F)/φE_B(F) ≤ 9`.** The residual hypothesis of
Wave 3 is equivalent to the statement `dim_{𝔽₃} E_B(F)/φE_B(F) ≤ 2` about the actual point
group (given finiteness of the quotient). -/
theorem selmerUpperBound_iff_card (hK : ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) [Finite (E.points ⧸ (phi E hz).range)] :
    SelmerUpperBound E hK hz ↔ Nat.card (E.points ⧸ (phi E hz).range) ≤ 9 := by
  classical
  constructor
  · rintro ⟨S, hfd, hdim, hmem⟩
    let desc : E.points ⧸ (phi E hz).range → S := fun q =>
      ⟨kummerDesc E hK hz q, by
        obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
        rw [kummerDesc_mk]; exact hmem P⟩
    have hinj : Function.Injective desc := fun a b h =>
      kummerDesc_injective E hK hz (congrArg Subtype.val h)
    have _ : Finite S := Module.finite_of_finite (ZMod 3)
    calc Nat.card (E.points ⧸ (phi E hz).range) ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
      _ = 3 ^ Module.finrank (ZMod 3) S := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
      _ ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hdim
  · intro hcard
    let R : AddSubgroup (CubeClass E.F) := AddMonoidHom.range (kummerDesc E hK hz)
    let S : Submodule (ZMod 3) (CubeClass E.F) := AddSubgroup.toZModSubmodule 3 R
    have hcardS : Nat.card S = Nat.card (E.points ⧸ (phi E hz).range) :=
      (Nat.card_congr (Equiv.ofInjective _ (kummerDesc_injective E hK hz))).symm
    have hfin : Finite S := Nat.finite_of_card_ne_zero (by
      rw [hcardS]; exact Nat.card_pos.ne')
    have hfd : FiniteDimensional (ZMod 3) S := Module.Finite.of_finite
    refine ⟨S, hfd, ?_, fun P => ⟨QuotientAddGroup.mk P, kummerDesc_mk E hK hz P⟩⟩
    have h3 : 3 ^ Module.finrank (ZMod 3) S ≤ 3 ^ 2 := by
      have := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := S)
      rw [Nat.card_zmod] at this
      rw [← this, hcardS]; simpa using hcard
    exact (Nat.pow_le_pow_iff_right (by decide)).1 h3

end KummerInSelmer


/-! ## Lemma 2.1, second assertion: orthogonality from cubic reciprocity and local duality -/

section Reciprocity

variable {F : Type} [Field F] [NumberField F]

/-- **Product formula localized to the exceptional set.** If `g ∈ S(A)`, `g' ∈ S(A')` and
`W_v(A) = W_v(A')` off a finite set `V`, then local Tate duality (`W_v(A)^⊥ = W_v(A)`, imported)
kills every Hilbert symbol off `V`, and Hilbert reciprocity (imported) gives
`∑_{v ∈ V} (g, g')_v = 0`. -/
theorem symbol_sum_eq_zero (hdual : ThreeIsogenyLocalDuality) {ζ : F} {hs : CubicSymbolFamily F}
    (H : IsCubicHilbertSymbol F ζ hs) {A A' : F} (hA : A ≠ 0) (V : Finset (Place F))
    (hsame : ∀ v ∉ V, KummerImage (algebraMap F (v.adicCompletion F) A') =
      KummerImage (algebraMap F (v.adicCompletion F) A))
    (g g' : Fˣ) (hg : SelmerCond A g) (hg' : SelmerCond A' g') :
    ∑ v ∈ V, hs v (toCompletionUnit v g) (toCompletionUnit v g') = 0 := by
  obtain ⟨-, hsum⟩ := H.reciprocity g g'
  have hsupp : (Function.support fun v : Place F =>
      hs v (toCompletionUnit v g) (toCompletionUnit v g')) ⊆ (V : Set (Place F)) := by
    intro v hv
    by_contra hvV
    apply hv
    have hmem : ((toCompletionUnit v g' : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
        KummerImage (algebraMap F (v.adicCompletion F) A) := by
      rw [← hsame v hvV]; exact hg' v
    exact ((hdual F ζ hs H A hA v _).2 hmem) _ (hg v)
  rwa [finsum_eq_sum_of_support_subset _ hsupp] at hsum

/-- A cube has trivial cubic Hilbert symbol. -/
theorem symbol_cube_left {ζ : F} {hs : CubicSymbolFamily F} (H : IsCubicHilbertSymbol F ζ hs)
    (v : Place F) (t b : (v.adicCompletion F)ˣ) : hs v (t ^ 3) b = 0 := by
  have h : t ^ 3 = t * (t * t) := pow_three t
  rw [h, H.bilinear_left, H.bilinear_left]
  have : (3 : ZMod 3) = 0 := rfl
  linear_combination (hs v t b) * this

/-- **Lemma 2.1, second assertion (`im ν ⊥ im ev`), from the imported cubic reciprocity and
local duality.** Let `pl : Fin j ↪ Places(F)` be tame places (`v ∤ 3`) off which
`W_v(A) = W_v(A')`. Let `g ∈ S(A)` be, at each `pl i`, a unit `a` times a cube, with
`a^{(Nv-1)/3} ≡ ζ^{e_i}` (the Frobenius evaluation `ev_v(g) = e_i`), and let `g' ∈ S(A')` have
valuation `≡ n_i (mod 3)` at `pl i`. Then `∑ e_i n_i = 0` in `𝔽₃`. -/
theorem selmer_dot_eq_zero (hdual : ThreeIsogenyLocalDuality) {ζ : F} {hs : CubicSymbolFamily F}
    (H : IsCubicHilbertSymbol F ζ hs) {A A' : F} (hA : A ≠ 0) {j : ℕ} (pl : Fin j → Place F)
    (hpl : Function.Injective pl)
    (hsame : ∀ v, v ∉ Set.range pl → KummerImage (algebraMap F (v.adicCompletion F) A') =
      KummerImage (algebraMap F (v.adicCompletion F) A))
    (h3 : ∀ i, (pl i).valuation F (3 : F) = 1)
    (g g' : Fˣ) (hg : SelmerCond A g) (hg' : SelmerCond A' g') (e n : Fin j → ZMod 3)
    (hev : ∀ i, ∃ a t : ((pl i).adicCompletion F)ˣ,
      toCompletionUnit (pl i) g = a * t ^ 3 ∧ Valued.v (a : (pl i).adicCompletion F) = 1 ∧
      Valued.v ((a : (pl i).adicCompletion F) ^ ((Ideal.absNorm (pl i).asIdeal - 1) / 3) -
        (algebraMap F ((pl i).adicCompletion F) ζ) ^ (e i).val) < 1)
    (hnu : ∀ i, ∃ m : ℤ, Valued.v ((toCompletionUnit (pl i) g' : ((pl i).adicCompletion F)ˣ) :
        (pl i).adicCompletion F) = WithZero.coe (Multiplicative.ofAdd (-m)) ∧ (m : ZMod 3) = n i) :
    Sec2_SelmerComparison.dotProduct e n = 0 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ε, hε, htame⟩ := H.tame
  have hsum := symbol_sum_eq_zero hdual H hA (Finset.univ.image pl)
    (fun v hv => hsame v (by simpa using hv)) g g' hg hg'
  rw [Finset.sum_image (fun i _ k _ h => hpl h)] at hsum
  have hterm : ∀ i, hs (pl i) (toCompletionUnit (pl i) g) (toCompletionUnit (pl i) g') =
      ε * (e i * n i) := by
    intro i
    obtain ⟨a, t, hgat, ha1, hak⟩ := hev i
    obtain ⟨m, hm, hmn⟩ := hnu i
    rw [hgat, H.bilinear_left, symbol_cube_left H, add_zero,
      htame (pl i) (h3 i) a _ m (e i) ha1 hm (by simpa using hak), hmn]
    ring
  simp only [hterm, ← Finset.mul_sum] at hsum
  have hdot : ∑ i, e i * n i = 0 := (mul_eq_zero.1 hsum).resolve_left hε
  exact hdot


/-- **Two-place reciprocity** (used for `ev_{(m₁)}([ρ]) ≠ 0` in Theorem 2.3, Step 2): if the
cubic Hilbert symbol `(a, b)_v` vanishes off two places `v₁ ≠ v₂`, then
`(a, b)_{v₁} = -(a, b)_{v₂}`; in particular one is nonzero iff the other is. -/
theorem symbol_two_places {ζ : F} {hs : CubicSymbolFamily F} (H : IsCubicHilbertSymbol F ζ hs)
    (a b : Fˣ) {v₁ v₂ : Place F} (hne : v₁ ≠ v₂)
    (hoff : ∀ v, v ≠ v₁ → v ≠ v₂ → hs v (toCompletionUnit v a) (toCompletionUnit v b) = 0) :
    hs v₁ (toCompletionUnit v₁ a) (toCompletionUnit v₁ b) =
      -hs v₂ (toCompletionUnit v₂ a) (toCompletionUnit v₂ b) := by
  classical
  obtain ⟨-, hsum⟩ := H.reciprocity a b
  have hsupp : (Function.support fun v : Place F =>
      hs v (toCompletionUnit v a) (toCompletionUnit v b)) ⊆ (({v₁, v₂} : Finset (Place F)) :
        Set (Place F)) := by
    intro v hv
    by_contra hv'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv'
    exact hv (hoff v hv'.1 hv'.2)
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

end Reciprocity

/-! ## Lemma 2.1, third assertion, applied to `ρ ⟶ B` (Theorem 2.3, Step 2) -/

section Comparison

open Sec2_SelmerLinearAlgebra Sec3_MarkedDetection Wave3_CarrierAndFrobenius

variable {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F]

/-- **Theorem 2.3, Step 2, dimension count `dim S(B) ≤ 1 + 3 - 2 = 2`.** If the
`ρ`-Selmer group `S = S(ρ)` has dimension at most `1` (Proposition 2.2), the passage
`ρ ⟶ B = ρ m₁ n₁ l₁` changes exactly the `j = 3` terminal unit lines into ramified lines
(the `LocalLineSelmerSetup`), the evaluation `ev` has rank `r₀ ≥ 1` (`ev_{(m₁)}[ρ] ≠ 0`), and
reciprocity holds (`selmer_dot_eq_zero`), then `SelmerUpperBound` holds for every
`S' = S(B)` containing the Kummer image. -/
theorem selmerUpperBound_of_comparison (hK : ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (L : LocalLineSelmerSetup (Fin 3) (CubeClass E.F))
    [FiniteDimensional F3 L.S] [FiniteDimensional F3 L.S']
    (hS : Module.finrank F3 L.S ≤ 1) (hr₀ : 1 ≤ Module.finrank F3 (LinearMap.range L.ev))
    (hRec : ∀ s : L.S, ∀ s' : L.S', Sec2_SelmerComparison.dotProduct (L.ev s) (L.nu s') = 0)
    (hsub : ∀ P, kummerHom E hK hz P ∈ L.S') :
    SelmerUpperBound E hK hz := by
  have h := L.selmer_comparison hRec
  simp only [Fintype.card_fin] at h
  refine ⟨L.S', inferInstance, ?_, hsub⟩
  change Module.finrank F3 L.S' ≤ 2
  omega

end Comparison


/-! ## Local torsion: the kernel of reduction and the `[ζ]`-difference (for `[3]E_B(F)`) -/

section Torsion

open Sec2_MarkedCurvePoints

theorem eq_one_of_pow_three {a : WithZero (Multiplicative ℤ)} (h : a ^ 3 = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

section TorsionLemmas

variable {F : Type} [Field F] [NumberField F]

theorem valuation_zeta {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place F) : v.valuation F ζ = 1 := by
  apply eq_one_of_pow_three
  rw [← map_pow, show ζ ^ 3 = 1 by linear_combination (ζ - 1) * hz, map_one]

theorem valuation_one_sub_zeta {ζ : F} (hz : ζ ^ 2 + ζ + 1 = 0) (v : Place F)
    (h3 : v.valuation F (3 : F) = 1) : v.valuation F (1 - ζ) = 1 := by
  have hζ := valuation_zeta hz v
  have hle : ∀ a : F, v.valuation F a = 1 → v.valuation F (1 - a) ≤ 1 := fun a ha =>
    (Valuation.map_sub _ _ _).trans (by rw [map_one, ha, max_self])
  have h1 := hle ζ hζ
  have h2 := hle (ζ ^ 2) (by rw [map_pow, hζ, one_pow])
  have hprod : v.valuation F (1 - ζ) * v.valuation F (1 - ζ ^ 2) = 1 := by
    rw [← map_mul, show (1 - ζ) * (1 - ζ ^ 2) = 3 by linear_combination (ζ - 2) * hz, h3]
  rcases h1.lt_or_eq with h1 | h1
  · exact absurd hprod (ne_of_lt (mul_lt_of_lt_of_le_one h1 h2))
  · exact h1

/-- At a place `v ∤ 3` with `v(A) = 0`, a point `(x, y)` of `E_A` with `v(x) > 0` has
`v(2y + A) = 0`. -/
theorem valuation_two_y_add {A x y : F} (v : Place F) (hA : v.valuation F A = 1)
    (heq : y * (y + A) = x ^ 3) (hx : v.valuation F x < 1) :
    v.valuation F (2 * y + A) = 1 := by
  have hx3 : v.valuation F (y * (y + A)) < 1 := by
    rw [heq, map_pow]; exact pow_lt_one₀ zero_le hx (by norm_num)
  have hy : v.valuation F y ≤ 1 := by
    by_contra hy
    have hy' := not_le.1 hy
    have hyA : v.valuation F (y + A) = v.valuation F y :=
      Valuation.map_add_eq_of_lt_left _ (hA ▸ hy')
    rw [map_mul, hyA] at hx3
    exact absurd hx3 (not_lt.2 (one_le_mul_of_one_le_of_one_le hy'.le hy'.le))
  have h2 : 2 * y + A = y + (y + A) := by ring
  rcases hy.lt_or_eq with hy1 | hy1
  · have hyA : v.valuation F (y + A) = 1 := by
      rw [add_comm, Valuation.map_add_eq_of_lt_left _ (hA ▸ hy1), hA]
    rw [h2, Valuation.map_add_eq_of_lt_right _ (hyA ▸ hy1), hyA]
  · have hyA : v.valuation F (y + A) < 1 := by
      rw [map_mul, hy1, one_mul] at hx3; exact hx3
    rw [h2, Valuation.map_add_eq_of_lt_left _ (hy1 ▸ hyA), hy1]


theorem one_le_of_le_sq {T : WithZero (Multiplicative ℤ)} (hT : T ≠ 0) (h : T ≤ T ^ 2) :
    1 ≤ T := by
  by_contra h'
  have h0 : 0 < T := zero_lt_iff.2 hT
  have := mul_lt_mul_of_pos_left (not_le.1 h') h0
  rw [mul_one, ← pow_two] at this
  exact absurd h (not_le.2 this)

theorem kernel_valuations {F : Type} [Field F] [NumberField F] {B : F} (v : Place F)
    (hB : v.valuation F B = 1) {x y : F} (heq : y * (y + B) = x ^ 3) (hx : 1 < v.valuation F x) :
    1 < v.valuation F y ∧ v.valuation F y ^ 2 = v.valuation F x ^ 3 := by
  have hx3 : 1 < v.valuation F x ^ 3 := one_lt_pow₀ hx (by norm_num)
  have hy : 1 < v.valuation F y := by
    by_contra hy
    have hy' := not_lt.1 hy
    have hyB : v.valuation F (y + B) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le hy' hB.le)
    have : v.valuation F (y * (y + B)) ≤ 1 := by
      rw [map_mul]; exact mul_le_one' hy' hyB
    rw [heq, map_pow] at this
    exact absurd this (not_le.2 hx3)
  refine ⟨hy, ?_⟩
  have hyB : v.valuation F (y + B) = v.valuation F y :=
    Valuation.map_add_eq_of_lt_left _ (hB ▸ hy)
  have := congrArg (v.valuation F) heq
  rw [map_mul, hyB, map_pow] at this
  rw [pow_two, this]

/-- **The kernel of reduction has no torsion of order prime to the residue characteristic**
(from the imported formal-group input `FormalLogIntegrality`). -/
theorem kernelOfReduction_torsionFree (hF : FormalLogIntegrality) {F : Type} [Field F]
    [NumberField F] [DecidableEq F] (B : F) (v : Place F) (hB : v.valuation F B = 1)
    (h3 : v.valuation F (3 : F) = 1) (P : (markedCurve B).toAffine.Point)
    (hP : InKernelOfReduction v B P) (n : ℤ) (hn : v.valuation F (n : F) = 1)
    (hnP : n • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hx : 1 < v.valuation F x := hP
    have heq : y * (y + B) = x ^ 3 := (model_equation B x y).1 h.1
    obtain ⟨hy, hyx⟩ := kernel_valuations v hB heq hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    have key := (hF F B v hB h3).2.2.2 n (.some x y h) hP
    rw [hnP] at key
    change v.valuation F (0 - (n : F) * (-x / y)) ≤ v.valuation F (-x / y) ^ 2 at key
    rw [zero_sub, Valuation.map_neg, map_mul, hn, one_mul] at key
    have ht0 : v.valuation F (-x / y) ≠ 0 := by simp [hx0, hy0]
    have h1 := one_le_of_le_sq ht0 key
    have h2 : 1 < v.valuation F (-x / y) ^ 2 * v.valuation F x :=
      one_lt_mul (one_le_pow₀ h1) hx
    have h3' : v.valuation F (-x / y) ^ 2 * v.valuation F x = 1 := by
      rw [map_div₀, Valuation.map_neg, div_pow, div_mul_eq_mul_div, ← pow_succ, hyx,
        div_self (pow_ne_zero _ (by simpa using hx0))]
    exact (ne_of_gt h2) h3'

end TorsionLemmas

/-- **Integrality of prime-to-`p` torsion** (Nagell–Lutz type, from `FormalLogIntegrality`):
at a place `v ∤ 3` of good reduction, a torsion point of `v`-unit order has `v`-integral `x`. -/
theorem torsion_x_integral (hF : FormalLogIntegrality) {F : Type} [Field F] [NumberField F]
    [DecidableEq F] (B : F) (v : Place F) (hB : v.valuation F B = 1)
    (h3 : v.valuation F (3 : F) = 1) {x y : F} (h : (markedCurve B).toAffine.Nonsingular x y)
    (n : ℤ) (hn : v.valuation F (n : F) = 1)
    (hnQ : n • (.some x y h : (markedCurve B).toAffine.Point) = 0) :
    v.valuation F x ≤ 1 := by
  by_contra hx
  exact WeierstrassCurve.Affine.Point.some_ne_zero h
    (kernelOfReduction_torsionFree hF B v hB h3 _ (not_le.1 hx) n hn hnQ)

section Phi

open Sec2_MarkedCurvePoints
variable {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F] [NumberField E.F]

theorem phi_some_inKernel (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (v : Place E.F)
    (hB : v.valuation E.F E.B = 1) (h3 : v.valuation E.F (3 : E.F) = 1)
    {x y : E.F} (h : E.curve.toAffine.Nonsingular x y) (hx0 : x ≠ 0)
    (hx : v.valuation E.F x < 1) :
    InKernelOfReduction v E.B (phi E hz (.some x y h)) := by
  classical
  have heq : y * (y + E.B) = x ^ 3 := (model_equation E.B x y).1 h.1
  have hζ3 : E.zeta ^ 3 = 1 := by linear_combination (E.zeta - 1) * hz
  have hζ1 : E.zeta ≠ 1 := by rintro h1; rw [h1] at hz; norm_num at hz
  have heq' : y * (y + E.B) = (E.zeta * x) ^ 3 := by rw [mul_pow, hζ3, one_mul, heq]
  have h' : E.curve.toAffine.Nonsingular (E.zeta * x) y := model_nonsingular E.B_ne_zero heq'
  have hcm : cm E hz (.some x y h) = .some (E.zeta * x) y h' :=
    ((cm_coordinates_iff E hz (.some x y h) (.some (E.zeta * x) y h')).1
      (by exact ⟨rfl, rfl⟩)).symm
  have hxne : x ≠ E.zeta * x := by
    intro hxx
    apply hζ1
    have : (E.zeta - 1) * x = 0 := by linear_combination -hxx
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx0)
  have hphi : phi E hz (.some x y h) = (.some x y h : E.points) - cm E hz (.some x y h) := rfl
  rw [hphi, hcm, sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.add_some (fun hh => hxne hh.1)]
  change 1 < v.valuation E.F (E.curve.toAffine.addX x (E.zeta * x)
    (E.curve.toAffine.slope x (E.zeta * x) y (E.curve.toAffine.negY (E.zeta * x) y)))
  rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, MarkedCarrier.curve]
  have hvx0 : v.valuation E.F x ≠ 0 := by simpa using hx0
  have h1ζ := valuation_one_sub_zeta hz v h3
  have hℓ : v.valuation E.F ((2 * y + E.B) / ((1 - E.zeta) * x)) * v.valuation E.F x = 1 := by
    rw [map_div₀, map_mul, h1ζ, one_mul, valuation_two_y_add v hB heq hx, one_div,
      inv_mul_cancel₀ hvx0]
  have hℓ2 : 1 < v.valuation E.F (((2 * y + E.B) / ((1 - E.zeta) * x)) ^ 2) := by
    rw [map_pow]
    by_contra hle
    have hlt : v.valuation E.F ((2 * y + E.B) / ((1 - E.zeta) * x)) ^ 2 *
        v.valuation E.F x ^ 2 < 1 :=
      mul_comm (v.valuation E.F x ^ 2) _ ▸
        mul_lt_of_lt_of_le_one (pow_lt_one₀ zero_le hx (by norm_num)) (not_lt.1 hle)
    rw [← mul_pow, hℓ, one_pow] at hlt
    exact lt_irrefl _ hlt
  have hsmall : v.valuation E.F ((1 + E.zeta) * x) < 1 := by
    rw [map_mul]
    have : v.valuation E.F (1 + E.zeta) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (by rw [map_one, valuation_zeta hz v, max_self])
    rw [mul_comm]; exact mul_lt_of_lt_of_le_one hx this
  have key : 1 < v.valuation E.F (((2 * y + E.B) / ((1 - E.zeta) * x)) ^ 2 -
      (1 + E.zeta) * x) := by
    rw [Valuation.map_sub_eq_of_lt_left _ (hsmall.trans hℓ2)]; exact hℓ2
  convert key using 2
  have h1ζ0 : (1 - E.zeta) ≠ 0 := sub_ne_zero.2 (Ne.symm hζ1)
  field_simp
  ring

theorem torsion_x_eq_zero (hF : FormalLogIntegrality) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (v : Place E.F) (hB : v.valuation E.F E.B = 1) (h3 : v.valuation E.F (3 : E.F) = 1)
    {x y : E.F} (h : E.curve.toAffine.Nonsingular x y) (n : ℤ)
    (hn : v.valuation E.F (n : E.F) = 1) (hnQ : n • (.some x y h : E.points) = 0)
    (hx : v.valuation E.F x < 1) : x = 0 := by
  classical
  by_contra hx0
  have hk := phi_some_inKernel E hz v hB h3 h hx0 hx
  have hnphi : n • phi E hz (.some x y h) = 0 := by rw [← map_zsmul, hnQ, map_zero]
  have h0 : phi E hz (.some x y h) = 0 :=
    kernelOfReduction_torsionFree hF E.B v hB h3 _ hk n hn hnphi
  rcases (phi_ker_iff E hz _).1 h0 with h1 | h1 | h1
  · exact WeierstrassCurve.Affine.Point.some_ne_zero h h1
  · exact hx0 (WeierstrassCurve.Affine.Point.some.inj h1).1
  · exact hx0 (WeierstrassCurve.Affine.Point.some.inj h1).1

/-- **Torsion dichotomy at a good place.** For `v ∤ 3` with `v(B) = 0`, a torsion point
`(x, y) ∈ E_B(F)` of `v`-unit order has either `x = 0` (so it is one of the `3`-torsion points
`(0, 0)`, `(0, -B)`), or `v(x) = 0` exactly. -/
theorem torsion_dichotomy (hF : FormalLogIntegrality) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (v : Place E.F) (hB : v.valuation E.F E.B = 1) (h3 : v.valuation E.F (3 : E.F) = 1)
    {x y : E.F} (h : E.curve.toAffine.Nonsingular x y) (n : ℤ)
    (hn : v.valuation E.F (n : E.F) = 1) (hnQ : n • (.some x y h : E.points) = 0) :
    x = 0 ∨ v.valuation E.F x = 1 := by
  classical
  have hint := torsion_x_integral hF E.B v hB h3 h n hn hnQ
  rcases hint.lt_or_eq with hlt | heq
  · exact Or.inl (torsion_x_eq_zero E hF hz v hB h3 h n hn hnQ hlt)
  · exact Or.inr heq

end Phi

end Torsion


/-! ## Theorem 2.3, Step 2 on the genuine carrier, from the genuine Selmer bound -/

section Step2Genuine

open Sec2_FieldSetupGenuine Sec2_MarkedCurvePoints Wave3_CarrierAndFrobenius

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ) [Fact (¬ IsSquare (s : K))]

/-- **Theorem 2.3, Step 2 with the residual replaced by the genuine Selmer bound.** On the
Step 1 carrier over `F = K(√s, ζ₃)`, `finrank ℤ E_B(F) = 2` follows from
`dim_{𝔽₃} S(B) ≤ 2` for the genuine `φ`-Selmer group `S(B)` (local Kummer conditions at all
finite places), instead of the abstract `SelmerUpperBound`. -/
theorem step2_rank_two_of_selmer (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp))
    (hρ : T.rho = (ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    [FiniteDimensional (ZMod 3) (selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB)]
    (hdim : Module.finrank (ZMod 3)
      (selmerSubmodule X.classical.kummerMap (zeta_eq K s) _ hB) ≤ 2) :
    Module.finrank ℤ (carrierOf K s _ hB pStar hp).points = 2 :=
  step2_rank_two K s X hp hT hB T hρ hm hn
    (selmerUpperBound_of_selmer (carrierOf K s _ hB pStar hp) X.classical.kummerMap
      (zeta_eq K s) hdim)

end Step2Genuine

/-! ## Proposition 3.1: the Frobenius criterion for cubic-twist detection -/

section Frobenius

/-- **Cubic Euler criterion** in `(ℤ/p)^×` for `p - 1 = 3m`. -/
theorem units_cube_iff {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : p - 1 = 3 * m) (a : (ZMod p)ˣ) :
    (∃ w : (ZMod p)ˣ, w ^ 3 = a) ↔ a ^ m = 1 := by
  have hcard : Nat.card (ZMod p)ˣ = 3 * m := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, hm]
  have hle : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range ≤
      (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    rintro _ ⟨w, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← hcard,
      pow_card_eq_one']
  have hm0 : 0 < m := by
    have := (Fact.out : p.Prime).two_le
    omega
  have heq : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range =
      (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).ker := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, hcard,
      Nat.gcd_mul_left_left, show Nat.gcd (3 * m) 3 = 3 from Nat.gcd_mul_right_left m 3,
      Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · rintro ⟨w, rfl⟩
    have : w ^ 3 ∈ (powMonoidHom m : (ZMod p)ˣ →* (ZMod p)ˣ).ker := hle ⟨w, rfl⟩
    exact this
  · intro ha
    have : a ∈ (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range := heq ▸ ha
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw⟩

/-- **Cubic Euler criterion** in `𝔽_p` for `p - 1 = 3m`: a nonzero `a` is a cube iff
`a^m = 1` (i.e. the Frobenius fixes `∛a`). -/
theorem zmod_cube_iff {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : p - 1 = 3 * m) {a : ZMod p}
    (ha : a ≠ 0) : (∃ w : ZMod p, w ^ 3 = a) ↔ a ^ m = 1 := by
  have h := units_cube_iff hm (Units.mk0 a ha)
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact ha hw.symm
    have := h.1 ⟨Units.mk0 w hw0, Units.ext (by simp [hw])⟩
    simpa using congrArg Units.val this
  · intro ham
    obtain ⟨w, hw⟩ := h.2 (Units.ext (by simpa using ham))
    exact ⟨w, by simpa using congrArg Units.val hw⟩

theorem norm_lt_one_of_toZMod_eq_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (h : PadicInt.toZMod z = 0) : ‖z‖ < 1 := by
  have hz : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h
  rw [PadicInt.ker_toZMod] at hz
  exact PadicInt.mem_nonunits.1 hz

theorem norm_eq_one_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 := by
  by_contra hz
  have hz' : ‖z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one z) hz
  have : z ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.2 hz'
  rw [← PadicInt.ker_toZMod] at this
  exact h this

/-- **Hensel's criterion for cubes in `ℚ_p`** (`p ≠ 3`): a `p`-adic unit `u` is a cube in `ℚ_p`
iff its residue is a cube in `𝔽_p`. -/
theorem padic_cube_iff_residue {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) {u : ℤ_[p]}
    (hu : ‖u‖ = 1) :
    (∃ z : ℚ_[p], z ^ 3 = (u : ℚ_[p])) ↔ ∃ w : ZMod p, w ^ 3 = PadicInt.toZMod u := by
  constructor
  · rintro ⟨z, hz⟩
    have hz1 : ‖z‖ ^ 3 = 1 := by
      rw [← norm_pow, hz, PadicInt.padic_norm_e_of_padicInt, hu]
    have hzle : ‖z‖ ≤ 1 := by
      by_contra hgt
      have := one_lt_pow₀ (not_le.1 hgt) (by norm_num : (3 : ℕ) ≠ 0)
      linarith
    let z' : ℤ_[p] := ⟨z, hzle⟩
    have hz' : z' ^ 3 = u := by
      apply Subtype.ext
      rw [PadicInt.coe_pow]
      exact hz
    exact ⟨PadicInt.toZMod z', by rw [← map_pow, hz']⟩
  · rintro ⟨w, hw⟩
    have hu0 : PadicInt.toZMod u ≠ 0 := by
      intro h0
      have := norm_lt_one_of_toZMod_eq_zero h0
      linarith
    set a : ℤ_[p] := ((w.val : ℕ) : ℤ_[p]) with ha
    have hta : PadicInt.toZMod a = w := by simp [ha]
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hu0 hw.symm
    have ha1 : ‖a‖ = 1 := norm_eq_one_of_toZMod_ne_zero (by rw [hta]; exact hw0)
    have h3 : ‖(3 : ℤ_[p])‖ = 1 := by
      apply norm_eq_one_of_toZMod_ne_zero
      intro h
      have h' : ((3 : ℕ) : ZMod p) = 0 := by rw [map_ofNat] at h; exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 h')
    let P : Polynomial ℤ_[p] := Polynomial.X ^ 3 - Polynomial.C u
    have hP : Polynomial.aeval a P = a ^ 3 - u := by simp [P]
    have hP' : Polynomial.aeval a (Polynomial.derivative P) = 3 * a ^ 2 := by
      simp [P]
      left; norm_num
    have hnorm : ‖Polynomial.aeval a P‖ < ‖Polynomial.aeval a (Polynomial.derivative P)‖ ^ 2 := by
      rw [hP, hP', norm_mul, norm_pow, h3, ha1]
      norm_num
      apply norm_lt_one_of_toZMod_eq_zero
      rw [map_sub, map_pow, hta, hw, sub_self]
    obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
    refine ⟨(z : ℚ_[p]), ?_⟩
    have : z ^ 3 - u = 0 := by simpa [P] using hz
    rw [← PadicInt.coe_pow, sub_eq_zero.1 this]

/-- Being a cube is invariant under ring isomorphisms. -/
theorem exists_cube_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    (∃ z : A, z ^ 3 = x) ↔ ∃ z : B, z ^ 3 = e x := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨e z, by rw [map_pow]⟩
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    apply e.injective
    rw [map_pow, RingEquiv.apply_symm_apply, hz]

/-- **Frobenius criterion at a split prime.** If `p ≡ 1 (mod 24)` and, at every place `𝔓 ∣ p`
of `F`, the completion is identified with `ℚ_p` so that `r` becomes a `p`-adic unit `u_𝔓`
whose residue satisfies `ū_𝔓^{(p-1)/3} ≠ 1` (the Frobenius moves `∛r`), then `p` detects the
cubic twist `r` in the sense of `DetectsCubicTwist`. The converse holds as well
(`detectsCubicTwist_iff_frobenius`). -/
theorem detectsCubicTwist_of_frobenius {F : Type} [Field F] [NumberField F] (r : F) {p : ℕ}
    (hp : p.Prime) (h24 : p % 24 = 1)
    (hloc : ∀ a : Place F, ((p : ℤ) : 𝓞 F) ∈ a.asIdeal →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ (e : a.adicCompletion F ≃+* ℚ_[p]) (u : ℤ_[p]),
        e (algebraMap F (a.adicCompletion F) r) = u ∧ ‖u‖ = 1 ∧
        PadicInt.toZMod u ^ ((p - 1) / 3) ≠ 1) :
    DetectsCubicTwist F r p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, h24, fun a ha => ?_⟩
  obtain ⟨e, u, heu, hu, hfrob⟩ := hloc a ha
  refine ⟨⟨e⟩, fun hcube => hfrob ?_⟩
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h24
  have hm : p - 1 = 3 * ((p - 1) / 3) := by omega
  rw [exists_cube_ringEquiv e, heu] at hcube
  obtain ⟨w, hw⟩ := (padic_cube_iff_residue hp3 hu).1 hcube
  have hu0 : PadicInt.toZMod u ≠ 0 := by
    intro h0
    have := norm_lt_one_of_toZMod_eq_zero h0
    linarith
  exact (zmod_cube_iff hm hu0).1 ⟨w, hw⟩

/-- **Frobenius criterion, iff form.** With the local identifications `e_𝔓 : F_𝔓 ≃ ℚ_p`
under which `r` is a unit `u_𝔓`, `DetectsCubicTwist F r p` holds iff
`ū_𝔓^{(p-1)/3} ≠ 1` at every `𝔓 ∣ p`. -/
theorem detectsCubicTwist_iff_frobenius {F : Type} [Field F] [NumberField F] (r : F) {p : ℕ}
    [Fact p.Prime] (h24 : p % 24 = 1)
    (e : ∀ a : Place F, ((p : ℤ) : 𝓞 F) ∈ a.asIdeal → (a.adicCompletion F ≃+* ℚ_[p]))
    (u : ∀ a : Place F, ((p : ℤ) : 𝓞 F) ∈ a.asIdeal → ℤ_[p])
    (heu : ∀ a ha, e a ha (algebraMap F (a.adicCompletion F) r) = u a ha)
    (hu : ∀ a ha, ‖u a ha‖ = 1) :
    DetectsCubicTwist F r p ↔
      ∀ a ha, PadicInt.toZMod (u a ha) ^ ((p - 1) / 3) ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h24
  have hm : p - 1 = 3 * ((p - 1) / 3) := by omega
  constructor
  · intro hdet' a ha hfrob
    obtain ⟨_, _, hdet⟩ := hdet'
    apply (hdet a ha).2
    have hu0 : PadicInt.toZMod (u a ha) ≠ 0 := by
      intro h0
      have := norm_lt_one_of_toZMod_eq_zero h0
      linarith [hu a ha]
    obtain ⟨w, hw⟩ := (zmod_cube_iff hm hu0).2 hfrob
    rw [exists_cube_ringEquiv (e a ha), heu]
    exact (padic_cube_iff_residue hp3 (hu a ha)).2 ⟨w, hw⟩
  · intro h
    exact detectsCubicTwist_of_frobenius r hp h24 fun a ha =>
      ⟨e a ha, u a ha, heu a ha, hu a ha, h a ha⟩

end Frobenius

end TotallyRealH10.Wave5_SelmerAndFrobenius

open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms mul_mem_kummerImage
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms inv_mem_kummerImage
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms selmerGroup
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms mem_selmerGroup_iff
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms kummerHom_mem_selmer
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms selmerUpperBound_of_selmer
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms selmerUpperBound_iff_card
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms symbol_sum_eq_zero
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms selmer_dot_eq_zero
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms symbol_two_places
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms selmerUpperBound_of_comparison
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms kernelOfReduction_torsionFree
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms torsion_x_integral
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms phi_some_inKernel
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms torsion_x_eq_zero
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms torsion_dichotomy
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms step2_rank_two_of_selmer
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms units_cube_iff
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms zmod_cube_iff
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms padic_cube_iff_residue
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms detectsCubicTwist_of_frobenius
open TotallyRealH10.Wave5_SelmerAndFrobenius in
#print axioms detectsCubicTwist_iff_frobenius
