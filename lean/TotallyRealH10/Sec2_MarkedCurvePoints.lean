import TotallyRealH10.ExternalInputs
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Tactic

set_option autoImplicit false

/-!
# §2.4: Points, CM, and the marked curve

The terminal point and the coordinate automorphisms here use the actual affine
point group of the Weierstrass model. Scaling also gives the change to the
good-reduction model once a cube root of the coefficient is supplied.
-/

namespace TotallyRealH10.Sec2_MarkedCurvePoints

open WeierstrassCurve WeierstrassCurve.Affine
open TotallyRealH10

/-- The terminal prime triple `(m₁, n₁, l₁)`, the auxiliary element `ρ`, and
the constant `C = 54 p_* |N(ρ)|` from §2.4, satisfying `l₁ = β m₁ - n₁` with
`β = C³ ρ` and `B = ρ m₁ n₁ l₁`. -/
structure TerminalPrimeTriple (K : TotallyRealField) (E : MarkedCarrier K) where
  C : ℕ
  C_pos : 0 < C
  three_dvd_C : 3 ∣ C
  six_dvd_C : 6 ∣ C
  rho : E.F
  rho_ne_zero : rho ≠ 0
  beta : E.F
  beta_eq : beta = (C : E.F) ^ 3 * rho
  m1 : E.F
  n1 : E.F
  l1 : E.F
  m1_ne_zero : m1 ≠ 0
  n1_ne_zero : n1 ≠ 0
  l1_ne_zero : l1 ≠ 0
  linear_relation : l1 = beta * m1 - n1
  curve_coeff : E.B = rho * m1 * n1 * l1

/-- The explicit point `P_* = (C ρ m₁ n₁, ρ m₁ n₁²)` from §2.4. -/
def TerminalPrimeTriple.point {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : E.F × E.F :=
  ((T.C : E.F) * T.rho * T.m1 * T.n1, T.rho * T.m1 * T.n1 ^ 2)

/-- The point `P_*` lies on `E_B : y(y + B) = x³`. -/
theorem terminal_point_curve_identity {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) :
    T.point.2 * (T.point.2 + E.B) = T.point.1 ^ 3 := by
  have hrelC : T.n1 + T.l1 = (T.C : E.F) ^ 3 * T.rho * T.m1 := by
    rw [T.linear_relation, T.beta_eq]
    ring
  change (T.rho * T.m1 * T.n1 ^ 2) * (T.rho * T.m1 * T.n1 ^ 2 + E.B) =
    ((T.C : E.F) * T.rho * T.m1 * T.n1) ^ 3
  rw [T.curve_coeff]
  calc
    (T.rho * T.m1 * T.n1 ^ 2) * (T.rho * T.m1 * T.n1 ^ 2 + T.rho * T.m1 * T.n1 * T.l1)
        = (T.rho * T.m1 * T.n1 ^ 2) * (T.rho * T.m1 * T.n1) * (T.n1 + T.l1) := by ring
    _ = (T.rho * T.m1 * T.n1 ^ 2) * (T.rho * T.m1 * T.n1) * ((T.C : E.F) ^ 3 * T.rho * T.m1) := by
          rw [hrelC]
    _ = ((T.C : E.F) * T.rho * T.m1 * T.n1) ^ 3 := by ring

/-- Nonvanishing of `B = ρ m₁ n₁ l₁`. -/
theorem terminal_B_ne_zero {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : E.B ≠ 0 := by
  rw [T.curve_coeff]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero T.rho_ne_zero T.m1_ne_zero) T.n1_ne_zero)
    T.l1_ne_zero

/-- The Weierstrass model `y(y+B) = x³`. -/
def model {R : Type*} (B : R) [Zero R] : WeierstrassCurve R :=
  ⟨0, 0, B, 0, 0⟩

@[simp] theorem model_equation {R : Type*} [CommRing R] (B x y : R) :
    (model B).toAffine.Equation x y ↔ y * (y + B) = x ^ 3 := by
  rw [equation_iff']
  simp only [model, zero_mul, add_zero, pow_two, sub_eq_zero]
  rw [mul_add, mul_comm B y]

@[simp] theorem model_discriminant {R : Type*} [CommRing R] (B : R) :
    (model B).Δ = -27 * B ^ 4 := by
  simp [model, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem model_isElliptic {F : Type*} [Field F] [NeZero (3 : F)] {B : F} (hB : B ≠ 0) :
    (model B).IsElliptic := by
  constructor
  rw [model_discriminant, show (-27 : F) = -(3 : F) ^ 3 by norm_num]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _)))
    (pow_ne_zero _ hB))

theorem model_nonsingular {F : Type*} [Field F] [NeZero (3 : F)] {B x y : F} (hB : B ≠ 0)
    (heq : y * (y + B) = x ^ 3) : (model B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff', model_equation]
  refine ⟨heq, ?_⟩
  simp only [model, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  by_cases hx : x = 0
  · right
    subst x
    rw [zero_pow (by decide : 3 ≠ 0), mul_eq_zero] at heq
    rcases heq with rfl | hy
    · simpa
    · have hy' : y = -B := eq_neg_of_add_eq_zero_left hy
      rw [hy', show 2 * -B + B = -B by ring]
      exact neg_ne_zero.mpr hB
  · left
    exact mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hx)

/-- The terminal triple's point in the actual Mathlib elliptic-curve group. -/
def terminalPoint {K : TotallyRealField} {E : MarkedCarrier K} [CharZero E.F]
    (T : TerminalPrimeTriple K E) : E.points :=
  .some T.point.1 T.point.2 (model_nonsingular (terminal_B_ne_zero T)
    (terminal_point_curve_identity T))

theorem terminalPoint_ne_zero {K : TotallyRealField} {E : MarkedCarrier K} [CharZero E.F]
    (T : TerminalPrimeTriple K E) : terminalPoint T ≠ 0 :=
  Point.some_ne_zero _

section Scaling

variable {F : Type*} [Field F] {B a b : F}

private theorem scaled_nonsingular (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2)
    {x y : F} (h : (model B).toAffine.Nonsingular x y) :
    (model (b * B)).toAffine.Nonsingular (a * x) (b * y) := by
  rw [nonsingular_iff', model_equation] at h ⊢
  simp only [model, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero] at h ⊢
  refine ⟨?_, h.2.imp ?_ ?_⟩
  · rw [← mul_add, mul_pow, hab, ← h.1]
    ring
  · intro hx
    rw [show 3 * (a * x) ^ 2 = a ^ 2 * (3 * x ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ ha) hx
  · intro hy
    rw [show 2 * (b * y) + b * B = b * (2 * y + B) by ring]
    exact mul_ne_zero hb hy

private theorem scaled_secant_eq (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2)
    (x₁ x₂ y₁ y₂ : F) [DecidableEq F] :
    (model (b * B)).toAffine.slope (a * x₁) (a * x₂) (b * y₁) (b * y₂) =
    (b / a) * (model B).toAffine.slope x₁ x₂ y₁ y₂ := by
  have hneg (x y : F) :
      (model (b * B)).toAffine.negY (a * x) (b * y) =
      b * (model B).toAffine.negY x y := by
    simp [model, negY]
    ring
  by_cases hx : x₁ = x₂
  · have hax : a * x₁ = a * x₂ := congrArg (a * ·) hx
    by_cases hy : y₁ = (model B).toAffine.negY x₂ y₂
    · have hby : b * y₁ = (model (b * B)).toAffine.negY (a * x₂) (b * y₂) :=
        (congrArg (b * ·) hy).trans (hneg x₂ y₂).symm
      rw [slope_of_Y_eq hax hby, slope_of_Y_eq hx hy, mul_zero]
    · have hby : b * y₁ ≠ (model (b * B)).toAffine.negY (a * x₂) (b * y₂) := by
        rw [hneg]
        intro h
        exact hy (mul_left_cancel₀ hb h)
      rw [slope_of_Y_ne hax hby, slope_of_Y_ne hx hy, hneg]
      simp only [model, mul_zero, zero_mul, add_zero, sub_zero]
      rw [show 3 * (a * x₁) ^ 2 = a ^ 2 * (3 * x₁ ^ 2) by ring, ← mul_sub, mul_div_mul_comm]
      congr 1
      apply (div_eq_div_iff hb ha).mpr
      rw [← pow_succ, hab, pow_two]
  · have hax : a * x₁ ≠ a * x₂ := fun h => hx (mul_left_cancel₀ ha h)
    rw [slope_of_X_ne hax, slope_of_X_ne hx, ← mul_sub, ← mul_sub, mul_div_mul_comm]

private theorem scaled_addX (ha : a ≠ 0) (hab : a ^ 3 = b ^ 2)
    (x₁ x₂ slope : F) :
    (model (b * B)).toAffine.addX (a * x₁) (a * x₂) ((b / a) * slope) =
    a * (model B).toAffine.addX x₁ x₂ slope := by
  have hsq : (b / a) ^ 2 = a := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ ha), ← hab]
    ring
  simp only [addX, model, zero_mul, add_zero, sub_zero, mul_pow, hsq]
  ring

private theorem scaled_addY (ha : a ≠ 0) (hab : a ^ 3 = b ^ 2)
    (x₁ x₂ y₁ slope : F) :
    (model (b * B)).toAffine.addY (a * x₁) (a * x₂) (b * y₁) ((b / a) * slope) =
    b * (model B).toAffine.addY x₁ x₂ y₁ slope := by
  let oldX := (model B).toAffine.addX x₁ x₂ slope
  let newX := (model (b * B)).toAffine.addX (a * x₁) (a * x₂) ((b / a) * slope)
  have hX : newX = a * oldX := scaled_addX ha hab _ _ _
  change -(b / a * slope * (newX - a * x₁) + b * y₁) - 0 * newX - b * B =
    b * (-(slope * (oldX - x₁) + y₁) - 0 * oldX - B)
  rw [hX, ← mul_sub]
  have hfactor : b / a * slope * a = b * slope := by field_simp
  rw [← mul_assoc, hfactor]
  ring

variable [DecidableEq F]

/-- A diagonal coordinate change `(x,y) ↦ (ax,by)` between the two actual
elliptic-curve point groups. -/
noncomputable def scale (B a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) :
    (model B).toAffine.Point →+ (model (b * B)).toAffine.Point := by
  refine
    { toFun := fun P => match P with
      | .zero => .zero
      | .some x y h => .some (a * x) (b * y) (scaled_nonsingular ha hb hab h)
      map_zero' := rfl
      map_add' := ?_ }
  intro P Q
  cases P with
  | zero => simp [← Point.zero_def]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [← Point.zero_def]
    | some x₂ y₂ h₂ =>
      have hvertical :
          (a * x₁ = a * x₂ ∧ b * y₁ = (model (b * B)).toAffine.negY (a * x₂) (b * y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (model B).toAffine.negY x₂ y₂) := by
        have hy : (model (b * B)).toAffine.negY (a * x₂) (b * y₂) =
            b * (model B).toAffine.negY x₂ y₂ := by
          simp [model, negY]
          ring
        rw [hy]
        exact and_congr (mul_right_inj' ha) (mul_right_inj' hb)
      by_cases hv : x₁ = x₂ ∧ y₁ = (model B).toAffine.negY x₂ y₂
      · rw [Point.add_of_Y_eq hv.1 hv.2]
        simp only
        exact (Point.add_of_Y_eq (hvertical.mpr hv).1 (hvertical.mpr hv).2).symm
      · rw [Point.add_some hv]
        simp only
        rw [Point.add_some (hvertical.not.mpr hv), Point.some.injEq]
        rw [scaled_secant_eq ha hb hab]
        exact ⟨(scaled_addX ha hab _ _ _).symm, (scaled_addY ha hab _ _ _ _).symm⟩

@[simp] theorem scale_some (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) {x y : F}
    (h : (model B).toAffine.Nonsingular x y) :
    scale B a b ha hb hab (.some x y h) =
      Point.some (a * x) (b * y) (scaled_nonsingular ha hb hab h) :=
  rfl

theorem scale_injective (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) :
    Function.Injective (scale B a b ha hb hab) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [← Point.zero_def, mul_right_inj' ha, mul_right_inj' hb]

end Scaling

end TotallyRealH10.Sec2_MarkedCurvePoints
