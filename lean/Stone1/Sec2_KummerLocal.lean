import Stone1.ExternalInputs
import Stone1.Sec2_SelmerComparison
import Mathlib

set_option autoImplicit false

/-!
# §2. Kummer local images and self-annihilation dimensions over `F_3`

This file formalizes the local Kummer map for the curve
`E_A : y (y + A) = x^3`, the local image `W_v(A)` of the `3`-isogeny
Kummer map, the valuation-line disjointness used at places `v ∈ V`,
and the rank-nullity/self-annihilation dimension bound over `F_3`.
-/

open scoped BigOperators
open Stone1
open Module

namespace Stone1.Sec2_KummerLocal

/-! ## The curve `E_A : y(y+A)=x^3` and the `3`-isogeny Kummer map -/

/-- A finite point of the curve `E_A : y (y + A) = x^3`. -/
structure EPoint (F : Type*) [Field F] (A : F) where
  x : F
  y : F
  onCurve : y * (y + A) = x ^ 3

/-- The `3`-torsion point `(0,0)`. -/
def threeTorsionPoint {F : Type*} [Field F] (A : F) : EPoint F A where
  x := 0
  y := 0
  onCurve := by ring

/-- The point `(0,-A)`, whose Kummer class is the ramified class `[A]`. -/
def ramifiedPoint {F : Type*} [Field F] (A : F) : EPoint F A where
  x := 0
  y := -A
  onCurve := by ring

/-- Two units are in the same cube class when their quotient is a cube. -/
def cubeRel (F : Type*) [Field F] (a b : Fˣ) : Prop :=
  ∃ c : Fˣ, a = b * c ^ 3

/-- The equivalence relation defining `F^× / F^{×3}`. -/
def cubeSetoid (F : Type*) [Field F] : Setoid Fˣ where
  r := cubeRel F
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨1, by simp⟩
    · intro a b hab
      rcases hab with ⟨c, hc⟩
      refine ⟨c⁻¹, ?_⟩
      rw [hc]
      group
    · intro a b c hab hbc
      rcases hab with ⟨u, hu⟩
      rcases hbc with ⟨v, hv⟩
      refine ⟨v * u, ?_⟩
      rw [hu, hv]
      calc
        c * v ^ 3 * u ^ 3 = c * (v ^ 3 * u ^ 3) := by rw [mul_assoc]
        _ = c * (v * u) ^ 3 := by rw [mul_pow]

/-- The group of cube classes `F^× / F^{×3}`. -/
def CubeClass (F : Type*) [Field F] :=
  Quotient (cubeSetoid F)

/-- The class of a unit. -/
def cubeClass {F : Type*} [Field F] (a : Fˣ) : CubeClass F :=
  Quotient.mk _ a

/-- The cube class of a nonzero field element. -/
def cubeClassOf {F : Type*} [Field F] (a : F) (ha : a ≠ 0) : CubeClass F :=
  cubeClass (Units.mk0 a ha)

/-- Equality in the quotient detected by the defining relation. -/
theorem cubeClass_eq_of_rel {F : Type*} [Field F] {a b : Fˣ}
    (h : cubeRel F a b) : cubeClass a = cubeClass b :=
  Quotient.sound h

/-- Cube classes depend only on the field element, not on the proof of nonvanishing. -/
theorem cubeClassOf_congr {F : Type*} [Field F] {a b : F}
    (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0) :
    cubeClassOf a ha = cubeClassOf b hb := by
  apply cubeClass_eq_of_rel
  refine ⟨1, ?_⟩
  ext
  simp [h]

/-- The `3`-isogeny Kummer map `δ_φ`, in the model of the `-y`-coordinate:
a finite point with `y ≠ 0` is sent to the cube class of `-y`. -/
def deltaPhi {F : Type*} [Field F] {A : F} (P : EPoint F A)
    (hP : P.y ≠ 0) : CubeClass F :=
  cubeClassOf (-P.y) (by simpa using hP)

/-- The key ramified value: `δ_φ(0,-A) = [A]`. -/
theorem deltaPhi_ramifiedPoint {F : Type*} [Field F] {A : F} (hA : A ≠ 0) :
    deltaPhi (ramifiedPoint A)
      (by
        dsimp [ramifiedPoint]
        simpa using hA) = cubeClassOf A hA := by
  unfold deltaPhi
  refine cubeClassOf_congr ?_ _ _
  simp [ramifiedPoint]

/-- The local image `W_v(A)` of the Kummer map at a local field. -/
def localKummerImage {L : Type*} [Field L] (A : L) : Set (CubeClass L) :=
  {c : CubeClass L | ∃ (P : EPoint L A) (hP : P.y ≠ 0), deltaPhi P hP = c}

/-- Notation matching the paper's `W_v(A)`. -/
abbrev Wv {L : Type*} [Field L] (A : L) : Set (CubeClass L) :=
  localKummerImage A

/-- The ramified class `[A]` belongs to the local Kummer image whenever `A ≠ 0`. -/
theorem class_A_mem_localKummerImage {L : Type*} [Field L] {A : L}
    (hA : A ≠ 0) : cubeClassOf A hA ∈ localKummerImage A := by
  refine ⟨ramifiedPoint A, ?_, ?_⟩
  · dsimp [ramifiedPoint]
    simpa using hA
  · exact deltaPhi_ramifiedPoint hA

/-- Nonvanishing of `A` makes the local image nonempty. -/
theorem Wv_nonempty {L : Type*} [Field L] {A : L} (hA : A ≠ 0) :
    ∃ c : CubeClass L, c ∈ Wv A :=
  ⟨cubeClassOf A hA, class_A_mem_localKummerImage hA⟩

/-! ## The local valuation lines modulo cubes

At a place `v`, the unit line has valuation residue `0 ∈ F_3`, while a
ramified line has valuation residue `1 ∈ F_3`.  The valuation is additive,
so the lift to cube classes is well defined and the two lines are disjoint.
-/

/-- An additive discrete valuation on the unit group. -/
structure CubeValuation (L : Type*) [Field L] where
  val : Lˣ → ℤ
  map_mul : ∀ a b : Lˣ, val (a * b) = val a + val b
  map_one : val 1 = 0

/-- Cubing multiplies the valuation by three. -/
theorem cubeValuation_pow_three {L : Type*} [Field L] (v : CubeValuation L)
    (c : Lˣ) : v.val (c ^ 3) = 3 * v.val c := by
  have hpow : c ^ 3 = c * c * c := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, pow_two]
  rw [hpow, v.map_mul, v.map_mul]
  ring

/-- The valuation residue of a cube class modulo `3`. -/
def cubeValMod {L : Type*} [Field L] (v : CubeValuation L) :
    CubeClass L → ZMod 3 :=
  Quotient.lift (fun a : Lˣ => (v.val a : ZMod 3)) (by
    intro a b h
    rcases h with ⟨c, hc⟩
    rw [hc]
    calc
      ((v.val (b * c ^ 3) : ℤ) : ZMod 3)
          = ((v.val b + 3 * v.val c : ℤ) : ZMod 3) := by
            rw [v.map_mul, cubeValuation_pow_three v c]
      _ = (v.val b : ZMod 3) := by
            push_cast
            have h3 : (3 : ZMod 3) = 0 := by decide
            rw [h3]
            ring)

/-- The unit line: cube classes of valuation residue `0`. -/
def unitLine {L : Type*} [Field L] (v : CubeValuation L) : Set (CubeClass L) :=
  {c | cubeValMod v c = 0}

/-- A ramified line: cube classes of valuation residue `1`. -/
def ramifiedLine {L : Type*} [Field L] (v : CubeValuation L) : Set (CubeClass L) :=
  {c | cubeValMod v c = 1}

/-- The unit line and a ramified line intersect trivially in `F_v^× / F_v^{×3}`. -/
theorem unitLine_inter_ramifiedLine_empty {L : Type*} [Field L]
    (v : CubeValuation L) : unitLine v ∩ ramifiedLine v = ∅ := by
  ext c
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
  constructor
  · rintro ⟨hc0, hc1⟩
    change cubeValMod v c = 0 at hc0
    change cubeValMod v c = 1 at hc1
    have h01 : (0 : ZMod 3) = 1 := by rw [← hc0, hc1]
    exact (by decide : (0 : ZMod 3) ≠ 1) h01
  · intro h
    exact False.elim h

/-! ## Self-annihilation over `F_3` and the rank-nullity inequality -/

/-- The standard dot pairing on `F_3^V`. -/
def dotProductF3 {j : ℕ} (x y : Fin j → ZMod 3) : ZMod 3 :=
  ∑ i : Fin j, x i * y i

/-- `im ν` is orthogonal to `im ev`: the local self-annihilation statement. -/
def SelfAnnihilating {S S' : Type*}
    [AddCommGroup S] [Module (ZMod 3) S]
    [AddCommGroup S'] [Module (ZMod 3) S']
    {j : ℕ}
    (ev : S →ₗ[ZMod 3] (Fin j → ZMod 3))
    (nu : S' →ₗ[ZMod 3] (Fin j → ZMod 3)) : Prop :=
  ∀ x ∈ LinearMap.range ev, ∀ y ∈ LinearMap.range nu, dotProductF3 x y = 0

/-- Hilbert reciprocity, written in the additive tame cubic form, implies
that every element of `im ν` annihilates every element of `im ev`. -/
theorem selfAnnihilating_of_hilbert_reciprocity {S S' : Type*}
    [AddCommGroup S] [Module (ZMod 3) S]
    [AddCommGroup S'] [Module (ZMod 3) S']
    {j : ℕ}
    (ev : S →ₗ[ZMod 3] (Fin j → ZMod 3))
    (nu : S' →ₗ[ZMod 3] (Fin j → ZMod 3))
    (hRec : ∀ s : S, ∀ s' : S', dotProductF3 (ev s) (nu s') = 0) :
    SelfAnnihilating ev nu := by
  rintro x ⟨s, rfl⟩ y ⟨s', rfl⟩
  exact hRec s s'

/-- The dimension reduction in the proof:
with `r₀ = dim im ev`, self-annihilation (`SelfAnnihilating ev nu`) proves
`dim im ν + r₀ ≤ j`, and combined with `dim ker ν + r₀ ≤ dim S(A)` yields
`dim S(A') ≤ dim S(A) + j - 2 r₀`. -/
theorem selfAnnihilation_dimension_bound {S S' : Type*}
    [AddCommGroup S] [Module (ZMod 3) S] [FiniteDimensional (ZMod 3) S]
    [AddCommGroup S'] [Module (ZMod 3) S'] [FiniteDimensional (ZMod 3) S']
    {j : ℕ}
    (ev : S →ₗ[ZMod 3] (Fin j → ZMod 3))
    (nu : S' →ₗ[ZMod 3] (Fin j → ZMod 3))
    (hSelf : SelfAnnihilating ev nu)
    (hker : finrank (ZMod 3) (LinearMap.ker nu) +
        finrank (ZMod 3) (LinearMap.range ev) ≤ finrank (ZMod 3) S) :
    finrank (ZMod 3) S' ≤
      finrank (ZMod 3) S + j - 2 * finrank (ZMod 3) (LinearMap.range ev) := by
  have him : finrank (ZMod 3) (LinearMap.range nu) +
      finrank (ZMod 3) (LinearMap.range ev) ≤ j := by
    have h := Stone1.Sec2_SelmerComparison.orth_dim_le_of_dotProduct_zero
      (LinearMap.range ev) (LinearMap.range nu) hSelf
    simpa [Fintype.card_fin] using h
  have hrn := LinearMap.finrank_range_add_finrank_ker nu
  omega

/-! ## Ray-class reduction to the marked one-dimensional Selmer group -/

/-- The abstract `R = ℤ[ζ_3]`-rank, used as the Selmer `F_3`-dimension in
the marked carrier after the ray-class reduction. -/
def selmerDimension {K : TotallyRealField} (E : MarkedCarrier K) : ℕ :=
  E.rRank

/-- The ray-class reduction supplies a marked carrier whose Selmer group is
one-dimensional over `F_3`, with the required `3`-torsion and single-place
marking. -/
theorem exists_ray_class_reduction (K : TotallyRealField) (hGen : GenuineTotallyReal K) :
    ∃ E : MarkedCarrier K,
      selmerDimension E = 1 ∧ E.torsOrder = 3 ∧ E.hasSinglePlaceMark := by
  obtain ⟨E, _, _, hrank, htors, hmark, _, _⟩ := abhs_cft_chebotarev_marked_carrier K hGen
  refine ⟨E, ?_, htors, hmark⟩
  simpa [selmerDimension] using hrank

end Stone1.Sec2_KummerLocal
