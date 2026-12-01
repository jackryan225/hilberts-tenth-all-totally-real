import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

namespace TotallyRealH10.Sec6_MultiplicationZ

open TotallyRealH10

/-!
# Multiplication on `R = ℤ[ζ₃]` and existential definition of `ℤ`

This file formalizes the two algebraic ingredients used in §6:

* the polarization identity
  `(a + b)^2 - a^2 - b^2 = 2ab`, both in an arbitrary commutative ring
  and in the coordinate model of `ℤ[ζ₃]`;
* the logical reduction of multiplication to the squaring relation via
  polarization;
* the identification of the standard copy of `ℤ` with the second-coordinate
  axis of the coordinate model, together with Denef–Lipshitz positive-existential
  definability;
* the Pell/norm identity `N(x + y√2) = x² - 2y²`, showing that Pell solutions
  are units of `ℤ[√2]`.
-/

/-! ## 1. Polarization in an abstract commutative ring -/

section Polarization

variable {A : Type*} [CommRing A]

/-- The polarization identity `(a+b)^2 - a^2 - b^2 = 2ab`. -/
theorem polarization_identity (a b : A) :
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = 2 * a * b := by
  ring

/-- The doubled form used when `2` is not inverted. -/
theorem polarization_identity_doubled (a b : A) :
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = a * b + a * b := by
  ring

/-- In a characteristic-zero domain, the polarized square relation determines
multiplication uniquely.  This is the logical reduction behind the existential
definition of multiplication. -/
theorem mul_iff_polarized_sq [IsDomain A] [CharZero A] (a b c : A) :
    c = a * b ↔ c + c = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by
  rw [polarization_identity_doubled]
  constructor
  · intro h
    simp [h]
  · intro h
    have h' : (2 : A) * c = (2 : A) * (a * b) := by
      calc
        (2 : A) * c = c + c := by ring
        _ = a * b + a * b := h
        _ = (2 : A) * (a * b) := by ring
    have htwo : (2 : A) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by norm_num : (2 : ℕ) ≠ 0)
    exact mul_left_cancel₀ htwo h'

end Polarization

/-! ## 2. Coordinate model of `R = ℤ[ζ₃]`

We write an element as `(x, y)` representing `x + y ζ₃`, with
`ζ₃² = -1 - ζ₃`.  Thus

`(a + bζ₃)(c + dζ₃) = (ac - bd) + (ad + bc - bd)ζ₃`.
-/

/-- Coordinate addition in `ℤ[ζ₃]`. -/
def eisAdd (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 + y.1, x.2 + y.2)

/-- Coordinate subtraction in `ℤ[ζ₃]`. -/
def eisSub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

/-- Coordinate multiplication in `ℤ[ζ₃]`. -/
def eisMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Squaring in the coordinate model of `ℤ[ζ₃]`. -/
def eisSq (x : ℤ × ℤ) : ℤ × ℤ :=
  eisMul x x

/-- The squaring relation `y = x²` on the coordinate model. -/
def eisSqRel (x y : ℤ × ℤ) : Prop :=
  y = eisSq x

/-- The multiplication relation `z = xy` on the coordinate model. -/
def eisMulRel (x y z : ℤ × ℤ) : Prop :=
  z = eisMul x y

theorem eisAdd_comm (x y : ℤ × ℤ) : eisAdd x y = eisAdd y x := by
  ext <;> simp [eisAdd] <;> ring

theorem eisAdd_assoc (x y z : ℤ × ℤ) :
    eisAdd (eisAdd x y) z = eisAdd x (eisAdd y z) := by
  ext <;> simp [eisAdd] <;> ring

theorem eisAdd_zero (x : ℤ × ℤ) : eisAdd x (0, 0) = x := by
  ext <;> simp [eisAdd]

theorem eisZero_add (x : ℤ × ℤ) : eisAdd (0, 0) x = x := by
  ext <;> simp [eisAdd]

theorem eisMul_comm (x y : ℤ × ℤ) : eisMul x y = eisMul y x := by
  ext <;> simp [eisMul] <;> ring

theorem eisMul_assoc (x y z : ℤ × ℤ) :
    eisMul (eisMul x y) z = eisMul x (eisMul y z) := by
  ext <;> simp [eisMul] <;> ring

theorem eisMul_add (x y z : ℤ × ℤ) :
    eisMul x (eisAdd y z) = eisAdd (eisMul x y) (eisMul x z) := by
  ext <;> simp [eisMul, eisAdd] <;> ring

theorem eisAdd_mul (x y z : ℤ × ℤ) :
    eisMul (eisAdd x y) z = eisAdd (eisMul x z) (eisMul y z) := by
  ext <;> simp [eisMul, eisAdd] <;> ring

theorem eisMul_zero (x : ℤ × ℤ) : eisMul x (0, 0) = (0, 0) := by
  ext <;> simp [eisMul]

theorem eisZero_mul (x : ℤ × ℤ) : eisMul (0, 0) x = (0, 0) := by
  ext <;> simp [eisMul]

theorem eisMul_one (x : ℤ × ℤ) : eisMul x (1, 0) = x := by
  ext <;> simp [eisMul]

theorem eisOne_mul (x : ℤ × ℤ) : eisMul (1, 0) x = x := by
  ext <;> simp [eisMul]

/-- Multiplication by the coordinate integer `2 = (2,0)`. -/
theorem eisMul_two (x : ℤ × ℤ) : eisMul (2, 0) x = eisAdd x x := by
  ext <;> simp [eisMul, eisAdd] <;> ring

/-- Polarization in the coordinate model of `ℤ[ζ₃]`. -/
theorem eisMul_polarization (a b : ℤ × ℤ) :
    eisSub (eisSub (eisSq (eisAdd a b)) (eisSq a)) (eisSq b)
      = eisAdd (eisMul a b) (eisMul a b) := by
  ext <;> simp [eisSub, eisSq, eisAdd, eisMul] <;> ring

/-- The graph of multiplication is characterized by the polarized square
relation.  This is the precise existential reduction of multiplication to
squaring in `ℤ[ζ₃]`. -/
theorem eis_eq_mul_iff_polarized_sq (a b c : ℤ × ℤ) :
    c = eisMul a b ↔
      eisAdd c c =
        eisSub (eisSub (eisSq (eisAdd a b)) (eisSq a)) (eisSq b) := by
  rw [eisMul_polarization]
  constructor
  · intro h
    simp [h]
  · intro h
    have h1 : c.1 = (eisMul a b).1 := by
      have hfst := congrArg Prod.fst h
      simp [eisAdd] at hfst
      omega
    have h2 : c.2 = (eisMul a b).2 := by
      have hsnd := congrArg Prod.snd h
      simp [eisAdd] at hsnd
      omega
    ext <;> assumption

/-- Multiplication is definable from addition and squaring alone: `c = ab`
iff there exist `s,t,u` with `s = (a+b)²`, `t = a²`, `u = b²`, and
`2c = s - t - u`. -/
theorem eisMulRel_iff_exists_sq (a b c : ℤ × ℤ) :
    eisMulRel a b c ↔
      ∃ s t u : ℤ × ℤ,
        eisSqRel (eisAdd a b) s ∧
        eisSqRel a t ∧
        eisSqRel b u ∧
        eisAdd c c = eisSub (eisSub s t) u := by
  constructor
  · intro h
    refine ⟨eisSq (eisAdd a b), eisSq a, eisSq b, rfl, rfl, rfl, ?_⟩
    change c = eisMul a b at h
    subst c
    exact (eisMul_polarization a b).symm
  · rintro ⟨s, t, u, hs, ht, hu, h⟩
    change s = eisSq (eisAdd a b) at hs
    change t = eisSq a at ht
    change u = eisSq b at hu
    rw [hs, ht, hu] at h
    change c = eisMul a b
    exact (eis_eq_mul_iff_polarized_sq a b c).mpr h

/-! ## 3. The standard copy of `ℤ` inside `R = ℤ[ζ₃]` -/

/-- The standard copy of `ℤ` is exactly the second-coordinate axis. -/
theorem eisenstein_Z_axis_mem (r : ℤ × ℤ) :
    r.2 = 0 ↔ ∃ n : ℤ, r = (n, 0) := by
  constructor
  · intro h
    exact ⟨r.1, by ext <;> simp [h]⟩
  · rintro ⟨n, hn⟩
    subst r
    rfl

/-- Denef–Lipshitz: the standard copy of `ℤ` is ring-natively positive-existentially
definable inside the Eisenstein ring `R = ℤ[ζ₃]`. -/
theorem denef_lipshitz_standard_Z :
    TotallyRealH10.IsRingDiophantine (fun x : TotallyRealH10.EisensteinInt => ∃ n : ℤ, x = (n : TotallyRealH10.EisensteinInt)) :=
  TotallyRealH10.denef_lipshitz_Z_in_Eisenstein

/-- The explicit ring-native positive-existential system produced by Denef–Lipshitz for
the standard copy of `ℤ` inside `R = ℤ[ζ₃]`. -/
theorem exists_pe_system_standard_Z :
    ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) ℤ),
      ∀ x : TotallyRealH10.EisensteinInt,
        (∃ n : ℤ, x = (n : TotallyRealH10.EisensteinInt)) ↔
          ∃ y : Fin m → TotallyRealH10.EisensteinInt, ∀ i : Fin k,
            MvPolynomial.eval₂ (Int.castRingHom TotallyRealH10.EisensteinInt) (Fin.cons x y) (sys i) = 0 := by
  have h := denef_lipshitz_standard_Z
  unfold TotallyRealH10.IsRingDiophantine at h
  exact h

/-- The standard copy of `ℤ` is nonempty. -/
theorem eisenstein_Z_axis_nonempty :
    ∃ r : ℤ × ℤ, ∃ n : ℤ, r = (n, 0) :=
  ⟨(0, 0), 0, rfl⟩

/-- The standard copy of `ℤ` is a proper subset of `R = ℤ[ζ₃]`. -/
theorem eisenstein_Z_axis_proper :
    ∃ r : ℤ × ℤ, ¬ ∃ n : ℤ, r = (n, 0) := by
  refine ⟨(0, 1), ?_⟩
  rintro ⟨n, hn⟩
  have h2 : (1 : ℤ) = 0 := by
    simpa using congrArg Prod.snd hn
  omega

/-! ## 4. The Pell/norm identity in `ℤ[√2]` -/

/-- Coordinate multiplication in `ℤ[√2]`. -/
def sqrt2Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The norm form `N(x + y√2) = x² - 2y²`. -/
def sqrt2Norm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - 2 * x.2 ^ 2

/-- The norm is multiplicative on `ℤ[√2]`. -/
theorem sqrt2Norm_mul (x y : ℤ × ℤ) :
    sqrt2Norm (sqrt2Mul x y) = sqrt2Norm x * sqrt2Norm y := by
  simp [sqrt2Norm, sqrt2Mul]
  ring

/-- Multiplication by the conjugate gives `x² - 2y²`. -/
theorem sqrt2_conjugate_mul (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (x ^ 2 - 2 * y ^ 2, 0) := by
  ext <;> simp [sqrt2Mul] <;> ring

/-- The Pell equation `x² - 2y² = 1` is exactly the statement that
`x + y√2` is a unit with inverse `x - y√2`. -/
theorem pell_norm_one_iff_unit (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) ↔ x ^ 2 - 2 * y ^ 2 = 1 := by
  rw [sqrt2_conjugate_mul]
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    ext
    · simpa using h
    · rfl

/-- A Pell solution gives a unit of `ℤ[√2]`. -/
theorem pell_unit_of_norm_one (x y : ℤ) (h : x ^ 2 - 2 * y ^ 2 = 1) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) :=
  (pell_norm_one_iff_unit x y).mpr h

/-- Conversely, a unit coming from the conjugate has Pell norm one. -/
theorem pell_norm_one_of_mul_conj_one (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) → sqrt2Norm (x, y) = 1 := by
  intro h
  have h' := (pell_norm_one_iff_unit x y).mp h
  simpa [sqrt2Norm] using h'

/-- A nontrivial Pell solution, namely `3² - 2·2² = 1`. -/
theorem pell_unit_example :
    sqrt2Mul (3, 2) (3, -2) = (1, 0) := by
  rw [pell_norm_one_iff_unit]
  norm_num

end TotallyRealH10.Sec6_MultiplicationZ
