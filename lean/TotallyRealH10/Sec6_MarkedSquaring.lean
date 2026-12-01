import TotallyRealH10.Sec5_LocalGate
import TotallyRealH10.Sec6_TruncatedLog
import TotallyRealH10.Sec6_SquaringSoundness
import TotallyRealH10.Sec6_SquaringCompleteness
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Charpoly.BaseChange

set_option autoImplicit false

open scoped TensorProduct BigOperators

namespace TotallyRealH10.Sec6_MarkedSquaring

/-- The underlying tensor-product model `K ⊗_ℚ F` of the étale algebra `𝒜`. -/
abbrev EtaleTensor (K : TotallyRealH10.TotallyRealField) (E : TotallyRealH10.MarkedCarrier K)
    [Algebra ℚ K.carrier] [Algebra ℚ E.F] : Type :=
  TensorProduct ℚ K.carrier E.F

noncomputable section

variable {K : TotallyRealField} {E : MarkedCarrier K}

/-- The image `[3]E_B(F)` in the actual point group. -/
def Lambda (E : MarkedCarrier K) : AddSubgroup E.points :=
  (nsmulAddMonoidHom (α := E.points) 3).range

@[simp] theorem mem_Lambda (S : E.points) :
    S ∈ Lambda E ↔ ∃ Q : E.points, (3 : ℕ) • Q = S :=
  Iff.rfl

/-- The affine coordinates with their zero values at infinity. The branch is
distinguished by the point itself, so an affine point is never identified with infinity. -/
def xCoord : E.points → E.F
  | .zero => 0
  | .some x _ _ => x

def yCoord : E.points → E.F
  | .zero => 0
  | .some _ y _ => y

/-- The reciprocal-x guard and the canonical local parameter `-x/y`. -/
def rho (P : E.points) : E.F := (xCoord P)⁻¹

def parameter (P : E.points) : E.F := -xCoord P / yCoord P

@[simp] theorem rho_zero : rho (0 : E.points) = 0 := inv_zero

@[simp] theorem parameter_zero : parameter (0 : E.points) = 0 := by
  simp [parameter, show xCoord (0 : E.points) = 0 from rfl]

@[simp] theorem xCoord_zero : xCoord (0 : E.points) = 0 := rfl

@[simp] theorem yCoord_zero : yCoord (0 : E.points) = 0 := rfl

theorem cubic_equation (P : E.points) :
    yCoord P * (yCoord P + E.B) = xCoord P ^ 3 := by
  cases P with
  | zero => simp [xCoord, yCoord]
  | some x y h =>
    have heq := (E.curve.toAffine.equation_iff x y).mp h.1
    simp only [MarkedCarrier.curve, WeierstrassCurve.toAffine,
      zero_mul, add_zero] at heq
    change y * (y + E.B) = x ^ 3
    linear_combination heq

/-- The reciprocal-y coordinate satisfies the formal chart equation. -/
theorem formal_chart (P : E.points) (hy : yCoord P ≠ 0) :
    -(yCoord P)⁻¹ = parameter P ^ 3 + E.B * (-(yCoord P)⁻¹) ^ 2 := by
  have heq := cubic_equation P
  unfold parameter
  field_simp
  linear_combination -heq

/-- The truncation at degree `e` of the integral of
`(1 - 4 B t^3)^(-1/2)`. At degree `3k+1` the coefficient is
`(2k choose k) B^k / (3k+1)`. -/
def logarithmTruncation (B : E.F) (e : ℕ) (t : E.F) : E.F :=
  Sec6_TruncatedLog.truncLog
    (fun j => if (j - 1) % 3 = 0 then
      (Nat.centralBinom ((j - 1) / 3) : E.F) * B ^ ((j - 1) / 3) / (j : E.F)
      else 0) e t

@[simp] theorem logarithmTruncation_zero [CharZero E.F] (B : E.F) (e : ℕ) :
    logarithmTruncation B e 0 = 0 := by
  unfold logarithmTruncation Sec6_TruncatedLog.truncLog
  simp only [zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]

/-- Applying `σ` to the ordinary truncation gives the conjugate truncation. -/
theorem map_logarithmTruncation [CharZero E.F] (B : E.F) (e : ℕ) (t : E.F) :
    E.sigma (logarithmTruncation B e t) =
      logarithmTruncation (E.sigma B) e (E.sigma t) := by
  simp only [logarithmTruncation, Sec6_TruncatedLog.truncLog, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

section Tensor

variable [CharZero E.F]

/-- The multiplication projection `K ⊗_ℚ F → F`. -/
def project : EtaleTensor K E →ₐ[K.carrier] E.F :=
  AlgHom.liftEquiv ℚ K.carrier E.F E.F (AlgHom.id ℚ E.F)

def distinguished (y : E.F) : EtaleTensor K E :=
  (1 : K.carrier) ⊗ₜ[ℚ] y

@[simp] theorem project_distinguished (y : E.F) :
    project (distinguished y : EtaleTensor K E) = y := by
  simp [project, distinguished]

variable [Module.Finite ℚ E.F]

/-- The characteristic polynomial of multiplication by an actual tensor lift. -/
def characteristicPolynomial (X : EtaleTensor K E) :
    Polynomial K.carrier :=
  (Algebra.lmul K.carrier (EtaleTensor K E) X).charpoly

/-- Nonleading coefficients, indexed from constant term upward. -/
def nonleadingCoefficient (X : EtaleTensor K E)
    (i : Fin (Module.finrank ℚ E.F)) : K.carrier :=
  (characteristicPolynomial X).coeff i.val

theorem characteristicPolynomial_distinguished (y : E.F) :
    characteristicPolynomial (distinguished y : EtaleTensor K E) =
      (Algebra.lmul ℚ E.F y).charpoly.map (algebraMap ℚ K.carrier) := by
  rw [characteristicPolynomial, distinguished, ← Algebra.baseChange_lmul,
    LinearMap.charpoly_baseChange]

theorem nonleadingCoefficient_distinguished (y : E.F) (i : Fin (Module.finrank ℚ E.F)) :
    nonleadingCoefficient (distinguished y : EtaleTensor K E) i =
      algebraMap ℚ K.carrier ((Algebra.lmul ℚ E.F y).charpoly.coeff i.val) := by
  simp [nonleadingCoefficient, characteristicPolynomial_distinguished]

/-- The contact scalar used in the §5 gate and in the three scaled differences. -/
def contact (T : HeightTube K) (ξ : K.carrier) : K.carrier :=
  14 * Polynomial.aeval ξ T.contactPoly

/-- The gated norm before introducing the rational-field witness equation. -/
def gatedNorm {I J : Type} [Fintype I] [Fintype J]
    (D : K.carrier) (Yinv : I → J → EtaleTensor K E) : K.carrier :=
  Sec5_LocalGate.gatedNorm D Yinv

/-- The §5 test with arbitrary tensor lifts and explicit inverses even when
the tensor has zero divisors. -/
def GatedTest {I J : Type} [Fintype I] [Fintype J]
    (T : HeightTube K) (ξ : K.carrier) (input : I → J → E.F) : Prop :=
  T.inTube ξ ∧
    ∃ Y Yinv : I → J → EtaleTensor K E,
    (∀ i j, project (Y i j) = input i j) ∧
    (∀ i j, (algebraMap K.carrier _ (contact T ξ) + Y i j ^ 2) * Yinv i j = 1) ∧
    let D := contact T ξ
    let u := gatedNorm D Yinv
    D + u ^ 2 ≠ 0 ∧
      ∃ c s t z : K.carrier, c * (D + u ^ 2) ^ 2 = 2 * D ∧
        (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2

section SingleShift

variable (e : ℕ) (P : Fin 3 → E.points)

/-- The complementary point `V_j = [3]P_j - U_j`. -/
def complement (U : Fin 3 → E.points) (j : Fin 3) : E.points :=
  (3 : ℕ) • P j - U j

def ordinaryTruncation (S : E.points) : E.F :=
  logarithmTruncation E.B e (parameter S)

/-- This is the truncation on the point `σS` on `E_{σ(B)}`: `σ` maps
the original `-x/y` to the corresponding parameter on the conjugate curve. -/
def conjugateTruncation (S : E.points) : E.F :=
  logarithmTruncation (E.sigma E.B) e (E.sigma (parameter S))

/-- The two ratios in the ordinary and conjugate truncated logarithms. -/
def ordinaryRatio (U : Fin 3 → E.points) (j : Fin 3) : E.F :=
  ordinaryTruncation e (U j) / ordinaryTruncation e (U 0)

def conjugateRatio (V : Fin 3 → E.points) (j : Fin 3) : E.F :=
  conjugateTruncation e (V j) / conjugateTruncation e (V 0)

/-- The six formal-locus guards and the three scaled differences in a group. -/
def groupInputs (D : E.F) (U V : Fin 3 → E.points) : Fin 9 → E.F :=
  ![rho (U 0), rho (U 1), rho (U 2),
    E.sigma (rho (V 0)), E.sigma (rho (V 1)), E.sigma (rho (V 2)),
    (ordinaryRatio e U 1 - conjugateRatio e V 1) / D ^ (e - 1),
    (ordinaryRatio e U 2 - conjugateRatio e V 2) / D ^ (e - 1),
    ((ordinaryRatio e U 1) ^ 2 - ordinaryRatio e U 2) / D ^ (e - 1)]

/-- The single-shift test on curve points, with an independent point triple
in each group and the actual gated norm of its nine inputs. -/
def SqTest (T : HeightTube K) (ξ : K.carrier) : Prop :=
  contact T ξ ^ (e - 1) ≠ 0 ∧
  ∃ U : Fin (8 * Module.finrank ℚ E.F) → Fin 3 → E.points,
    (∀ i j, U i j ∈ Lambda E) ∧
    (∀ i, U i 0 ≠ 0 ∧ complement P (U i) 0 ≠ 0 ∧
      ordinaryTruncation e (U i 0) ≠ 0 ∧
      conjugateTruncation e (complement P (U i) 0) ≠ 0) ∧
    GatedTest T ξ (fun i => groupInputs e (algebraMap K.carrier E.F (contact T ξ))
      (U i) (complement P (U i)))

end SingleShift

/-- The manuscript's squaring relation, including its identity branch and
a common shift for all coefficients of both arbitrary characteristic lifts. -/
def Sq (T : HeightTube K) (e M0 : ℕ) (P0 P1 P2 : E.points) : Prop :=
  (P1 = 0 ∧ P2 = 0) ∨
  (P1 ∈ Lambda E ∧ P2 ∈ Lambda E ∧ P1 ≠ 0 ∧ P2 ≠ 0 ∧
    let Ps : Fin 2 → E.points := ![P1, P2]
    let P : Fin 3 → E.points := ![P0, P1, P2]
    ∃ X : Fin 2 → EtaleTensor K E,
      (∀ j, project (X j) = xCoord (M0 • Ps j)) ∧
      ∃ ξ : K.carrier, SqTest e P T ξ ∧
        ∀ j i, SqTest e P T (ξ + nonleadingCoefficient (X j) i))

@[simp] theorem sq_identity (T : HeightTube K) (e M0 : ℕ) (P0 : E.points) :
    Sq T e M0 P0 0 0 :=
  Or.inl ⟨rfl, rfl⟩

/-- Distinguished lifts reduce the common-shift task to a finite rational
offset set. The single-shift test on the right retains its full curve-point
and determinant witnesses. -/
theorem sq_of_distinguished_common_shift (T : HeightTube K) (e M0 : ℕ)
    (P0 P1 P2 : E.points)
    (hL1 : P1 ∈ Lambda E) (hL2 : P2 ∈ Lambda E)
    (h1 : P1 ≠ 0) (h2 : P2 ≠ 0)
    (hshift : ∃ ξ : ℚ,
      ∀ α ∈ Sec6_SquaringCompleteness.rationalOffsets
          (fun j : Fin 2 => fun i : Fin (Module.finrank ℚ E.F) =>
            (Algebra.lmul ℚ E.F (xCoord (M0 • (![P1, P2] : Fin 2 → E.points) j))).charpoly.coeff i),
        SqTest e ![P0, P1, P2] T (algebraMap ℚ K.carrier (ξ + α))) :
    Sq T e M0 P0 P1 P2 := by
  obtain ⟨ξ, hξ⟩ := hshift
  let c := fun j : Fin 2 => fun i : Fin (Module.finrank ℚ E.F) =>
    (Algebra.lmul ℚ E.F (xCoord (M0 • (![P1, P2] : Fin 2 → E.points) j))).charpoly.coeff i
  refine Or.inr ⟨hL1, hL2, h1, h2,
    fun j => distinguished (xCoord (M0 • (![P1, P2] : Fin 2 → E.points) j)),
    fun j => project_distinguished _, algebraMap ℚ K.carrier ξ, ?_, ?_⟩
  · simpa using hξ 0 (Sec6_SquaringCompleteness.zero_mem_rationalOffsets c)
  · intro j i
    rw [nonleadingCoefficient_distinguished]
    simpa [c, map_add] using hξ (c j i)
      (Sec6_SquaringCompleteness.coefficient_mem_rationalOffsets c j i)

end Tensor

end

end TotallyRealH10.Sec6_MarkedSquaring
