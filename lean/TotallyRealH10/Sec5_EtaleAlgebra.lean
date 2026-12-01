import TotallyRealH10.ExternalInputs
import EtaleNorm
import Mathlib.Tactic

set_option autoImplicit false

open scoped TensorProduct
open ValuativeRel

namespace TotallyRealH10.Sec5_EtaleAlgebra

/-- The underlying tensor-product model `K ⊗_ℚ F` of the étale algebra `𝒜`. -/
abbrev EtaleTensor (K : TotallyRealH10.TotallyRealField) (E : TotallyRealH10.MarkedCarrier K)
    [Algebra ℚ K.carrier] [Algebra ℚ E.F] : Type :=
  TensorProduct ℚ K.carrier E.F

/-- A concrete model of the finite étale `K`-algebra
`𝒜 = K ⊗_ℚ F`, together with its multiplication surjection `π : 𝒜 → F`.

The fields `tensorTo` and `tensorInv` record the ring isomorphism with the
tensor product, and `pi_tmul` records that `π` is induced by multiplication:
`π(a ⊗ b) = a b`.  The determinant norm is identified with the algebra norm,
and the distinguished lift `1 ⊗ y` has rational determinant norm
`N_{F/ℚ}(y)`. -/
structure EtaleAlgebra (K : TotallyRealH10.TotallyRealField) (E : TotallyRealH10.MarkedCarrier K)
    [Algebra ℚ K.carrier] [Algebra ℚ E.F]
    [Module.Finite ℚ E.F] [Module.Free ℚ E.F] where
  A : Type
  [commRingA : CommRing A]
  [algebraKA : Algebra K.carrier A]
  [algebraFA : Algebra E.F A]
  tensorTo : A →+* EtaleTensor K E
  tensorInv : EtaleTensor K E →+* A
  tensorInv_tensorTo : ∀ x : A, tensorInv (tensorTo x) = x
  tensorTo_tensorInv : ∀ t : EtaleTensor K E, tensorTo (tensorInv t) = t
  pi : A →+* E.F
  pi_tmul : ∀ (a : K.carrier) (b : E.F),
    pi (tensorInv (a ⊗ₜ[ℚ] b)) = algebraMap K.carrier E.F a * b
  [moduleFiniteA : Module.Finite K.carrier A]
  [moduleFreeA : Module.Free K.carrier A]
  detNorm : A → K.carrier
  detNorm_eq_norm : ∀ x : A, detNorm x = Algebra.norm K.carrier x
  detNorm_distinguished : ∀ y : E.F,
    detNorm (tensorInv ((1 : K.carrier) ⊗ₜ[ℚ] y)) =
      algebraMap ℚ K.carrier (Algebra.norm ℚ y)

attribute [instance] EtaleAlgebra.commRingA EtaleAlgebra.algebraKA EtaleAlgebra.algebraFA
attribute [instance] EtaleAlgebra.moduleFiniteA EtaleAlgebra.moduleFreeA

variable {K : TotallyRealH10.TotallyRealField} {E : TotallyRealH10.MarkedCarrier K}
    [Algebra ℚ K.carrier] [Algebra ℚ E.F]
    [Module.Finite ℚ E.F] [Module.Free ℚ E.F]

/-- The distinguished lift `1 ⊗ y` of `y ∈ F` inside `𝒜 = K ⊗_ℚ F`. -/
noncomputable def distinguishedLift (M : EtaleAlgebra K E) (y : E.F) : M.A :=
  M.tensorInv ((1 : K.carrier) ⊗ₜ[ℚ] y)

/-- The distinguished lift is the tensor `1 ⊗ y` under the tensor-product model. -/
theorem distinguishedLift_tensor (M : EtaleAlgebra K E) (y : E.F) :
    M.tensorTo (distinguishedLift M y) = (1 : K.carrier) ⊗ₜ[ℚ] y := by
  unfold distinguishedLift
  exact M.tensorTo_tensorInv ((1 : K.carrier) ⊗ₜ[ℚ] y)

/-- On pure tensors, the projection `π` is multiplication. -/
theorem pi_apply_tmul (M : EtaleAlgebra K E) (a : K.carrier) (b : E.F) :
    M.pi (M.tensorInv (a ⊗ₜ[ℚ] b)) = algebraMap K.carrier E.F a * b :=
  M.pi_tmul a b

/-- The distinguished lift projects back to `y`. -/
theorem pi_distinguishedLift (M : EtaleAlgebra K E) (y : E.F) :
    M.pi (distinguishedLift M y) = y := by
  unfold distinguishedLift
  rw [M.pi_tmul (1 : K.carrier) y]
  simp

/-- A lift of `y ∈ F` is an element of `𝒜` projecting to `y`. -/
def IsLift (M : EtaleAlgebra K E) (Y : M.A) (y : E.F) : Prop :=
  M.pi Y = y

/-- The distinguished lift is a lift. -/
theorem distinguishedLift_isLift (M : EtaleAlgebra K E) (y : E.F) :
    IsLift M (distinguishedLift M y) y :=
  pi_distinguishedLift M y

/-- Every `y ∈ F` has at least one lift, namely `1 ⊗ y`. -/
theorem exists_lift (M : EtaleAlgebra K E) (y : E.F) :
    ∃ Y : M.A, M.pi Y = y :=
  ⟨distinguishedLift M y, pi_distinguishedLift M y⟩

/-- The projection `π : 𝒜 → F` is surjective. -/
theorem pi_surjective (M : EtaleAlgebra K E) : Function.Surjective M.pi := by
  intro y
  exact exists_lift M y

/-- An arbitrary lift decomposes as the distinguished lift plus a kernel element. -/
theorem lift_decomposition (M : EtaleAlgebra K E) (Y : M.A) (y : E.F)
    (_h : M.pi Y = y) :
    Y = distinguishedLift M y + (Y - distinguishedLift M y) := by
  abel

/-- The difference between a lift of `y` and the distinguished lift of `y`
lies in the kernel of `π`. -/
theorem pi_lift_difference (M : EtaleAlgebra K E) (Y : M.A) (y : E.F)
    (h : M.pi Y = y) :
    M.pi (Y - distinguishedLift M y) = 0 := by
  rw [map_sub, h, pi_distinguishedLift M y]
  exact sub_self y

/-- Arbitrary lifts of `y` are exactly the distinguished lift plus arbitrary
kernel elements.  Thus the complementary coordinates are completely free. -/
theorem lift_iff_distinguished_add_kernel (M : EtaleAlgebra K E)
    (Y : M.A) (y : E.F) :
    M.pi Y = y ↔
      ∃ Z : M.A, M.pi Z = 0 ∧ Y = distinguishedLift M y + Z := by
  constructor
  · intro h
    refine ⟨Y - distinguishedLift M y, pi_lift_difference M Y y h, ?_⟩
    abel
  · rintro ⟨Z, hZ, rfl⟩
    rw [map_add, pi_distinguishedLift M y, hZ, add_zero]

/-- The determinant norm of the distinguished lift equals the rational field norm
`N_{F/ℚ}(y)`, transported to `K`. -/
theorem detNorm_distinguishedLift (M : EtaleAlgebra K E) (y : E.F) :
    M.detNorm (distinguishedLift M y) =
      algebraMap ℚ K.carrier (Algebra.norm ℚ y) := by
  simpa [distinguishedLift] using M.detNorm_distinguished y

/-- The `K`-algebra norm of the distinguished lift equals the rational field norm
`N_{F/ℚ}(y)`. -/
theorem norm_distinguishedLift (M : EtaleAlgebra K E) (y : E.F) :
    Algebra.norm K.carrier (distinguishedLift M y) =
      algebraMap ℚ K.carrier (Algebra.norm ℚ y) := by
  rw [← M.detNorm_eq_norm (distinguishedLift M y)]
  exact detNorm_distinguishedLift M y

/-- The determinant norm of a distinguished lift is rational. -/
theorem detNorm_distinguishedLift_mem_rat (M : EtaleAlgebra K E) (y : E.F) :
    ∃ q : ℚ, M.detNorm (distinguishedLift M y) = algebraMap ℚ K.carrier q :=
  ⟨Algebra.norm ℚ y, detNorm_distinguishedLift M y⟩

/-- The algebra norm of a distinguished lift is rational. -/
theorem norm_distinguishedLift_mem_rat (M : EtaleAlgebra K E) (y : E.F) :
    ∃ q : ℚ, Algebra.norm K.carrier (distinguishedLift M y) =
      algebraMap ℚ K.carrier q :=
  ⟨Algebra.norm ℚ y, norm_distinguishedLift M y⟩

/-- Forget the tensor-product presentation to the shared `EtaleLiftSetup`
structure, keeping the same projection and determinant norm. -/
def toEtaleLiftSetup (M : EtaleAlgebra K E) : TotallyRealH10.EtaleLiftSetup K E where
  A := M.A
  commRingA := M.commRingA
  algKA := M.algebraKA
  algFA := M.algebraFA
  pi := M.pi
  detNorm := M.detNorm
  liftConst := 0
  liftConst_nonneg := le_refl 0

@[simp]
theorem toEtaleLiftSetup_pi (M : EtaleAlgebra K E) :
    (toEtaleLiftSetup M).pi = M.pi := rfl

@[simp]
theorem toEtaleLiftSetup_detNorm (M : EtaleAlgebra K E) (x : M.A) :
    (toEtaleLiftSetup M).detNorm x = M.detNorm x := rfl

@[simp]
theorem toEtaleLiftSetup_detNorm_eq_norm (M : EtaleAlgebra K E) (x : M.A) :
    (toEtaleLiftSetup M).detNorm x = Algebra.norm K.carrier x :=
  M.detNorm_eq_norm x

section LocalNormCompatibility

variable {G D Kc : Type*}
    [Field G] [CommRing D] [Algebra G D]
    [Module.Free G D] [Module.Finite G D]
    [Field Kc] [Algebra G Kc] [ValuativeRel Kc]
    [TopologicalSpace Kc] [IsNonarchimedeanLocalField Kc]
    {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)]
    [∀ i, Algebra Kc (L i)]
    [∀ i, (valuation Kc).HasExtension (valuation (L i))]

/-- Local-place form of finite-free norm compatibility, wired directly to the
verified `EtaleNorm.norm_at_place` theorem: the global norm is computed by the
determinant on an integral local product. -/
theorem etaleNorm_norm_at_place
    (e : Kc ⊗[G] D ≃ₐ[Kc] ∀ i, L i) (x : D) (b : ∀ i, 𝒪[L i])
    (hx : e ((1 : Kc) ⊗ₜ[G] x) = fun i ↦ (b i : L i)) :
    algebraMap G Kc (Algebra.norm G x) = (Algebra.norm 𝒪[Kc] b : Kc) :=
  EtaleNorm.norm_at_place e x b hx

end LocalNormCompatibility

end TotallyRealH10.Sec5_EtaleAlgebra
