import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Section 6 — Hasse unit index and Pell integrality over `R = ℤ[ζ₃]`

This file formalizes the algebraic core of

> Proposition (Hasse unit index and Pell integrality over `R = ℤ[ζ₃]`)

from `paper/totally-real-h10.tex`.

We give:

* explicit models of the real quadratic order `ℤ[√2]` and the Eisenstein order
  `ℤ[ζ₃]`, together with multiplicative norm identities;
* the concrete fundamental-unit computations `(1+√2)² = 3+2√2`,
  `N(1+√2) = -1`, and the sixth roots of unity in `ℤ[ζ₃]`;
* the field-theoretic root-of-unity argument used for `μ(K_DL) = μ₆`
  (a twelfth root of unity is a sixth root of unity once `-1` is not a square);
* the precise algebraic identity
  `(υ/ε₀)² = (υ/ῡ)(υῡ/ε₀²)` from the proof of `Q(K_DL) = 1`;
* the unit-structure derivation: a Pell unit `u = ζ εᵐ` with `ε·σ(ε) = -1`
  and `ζ⁶ = 1` satisfies `ζ² = (-1)ᵐ`, hence `ζ = ±1` and
  `u = ±εᵐ ∈ ℤ[√2]`, which is precisely Pell integrality;
* the Denef–Lipshitz consequence that `ℤ` is existentially definable in
  `R = ℤ[ζ₃]`.
-/

namespace TotallyRealH10.Sec6_HasseUnitPell

/-! ## The real quadratic order `ℤ[√2]`

We represent `a + b√2` by the pair `(a, b) : ℤ × ℤ`. -/

/-- Multiplication in `ℤ[√2]`: `(a+b√2)(c+d√2) = (ac+2bd) + (ad+bc)√2`. -/
def mulSqrt2 (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- The norm `N(a+b√2) = a² - 2b²`. -/
def normSqrt2 (u : ℤ × ℤ) : ℤ := u.1 ^ 2 - 2 * u.2 ^ 2

/-- The norm on `ℤ[√2]` is multiplicative. -/
theorem normSqrt2_mul (u v : ℤ × ℤ) :
    normSqrt2 (mulSqrt2 u v) = normSqrt2 u * normSqrt2 v := by
  unfold normSqrt2 mulSqrt2
  ring

/-- The fundamental unit `ε = 1 + √2`. -/
def eps : ℤ × ℤ := (1, 1)

theorem normSqrt2_eps : normSqrt2 eps = -1 := by
  unfold normSqrt2 eps
  norm_num

theorem eps_square : mulSqrt2 eps eps = (3, 2) := by
  unfold mulSqrt2 eps
  decide

/-- Powers in `ℤ[√2]`. -/
def powSqrt2 (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => mulSqrt2 (powSqrt2 u n) u

theorem normSqrt2_powSqrt2 (u : ℤ × ℤ) (n : ℕ) :
    normSqrt2 (powSqrt2 u n) = normSqrt2 u ^ n := by
  induction n with
  | zero =>
      have h0 : powSqrt2 u 0 = (1, 0) := rfl
      rw [h0, pow_zero]
      unfold normSqrt2
      norm_num
  | succ k ih =>
      have hstep : powSqrt2 u (k + 1) = mulSqrt2 (powSqrt2 u k) u := rfl
      rw [hstep, normSqrt2_mul, ih, pow_succ]

/-- Powers of the fundamental unit have norm `(-1)ⁿ`. -/
theorem normSqrt2_powSqrt2_eps (n : ℕ) :
    normSqrt2 (powSqrt2 eps n) = (-1) ^ n := by
  rw [normSqrt2_powSqrt2 eps n, normSqrt2_eps]

theorem powSqrt2_eps_two : powSqrt2 eps 2 = (3, 2) := by
  decide

/-- The genuine Pell solution `(x,y) = (3,2)`. -/
theorem pell_example : normSqrt2 (3, 2) = 1 := by
  unfold normSqrt2
  norm_num

/-! ## The Eisenstein order `R = ℤ[ζ₃]`

We represent `a + bζ₃` by `(a, b) : ℤ × ℤ`, using `ζ₃² = -1 - ζ₃`. -/

/-- Multiplication in `ℤ[ζ₃]`:
`(a+bζ)(c+dζ) = (ac-bd) + (ad+bc-bd)ζ`. -/
def mulEis (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- The Eisenstein norm `N(a+bζ₃) = a² - ab + b²`. -/
def normEis (u : ℤ × ℤ) : ℤ := u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2

/-- The Eisenstein norm is multiplicative. -/
theorem normEis_mul (u v : ℤ × ℤ) :
    normEis (mulEis u v) = normEis u * normEis v := by
  unfold normEis mulEis
  ring

/-- The primitive cube root of unity `ζ₃ = (0,1)`. -/
def zeta3 : ℤ × ℤ := (0, 1)

theorem normEis_zeta3 : normEis zeta3 = 1 := by
  unfold normEis zeta3
  norm_num

theorem zeta3_square : mulEis zeta3 zeta3 = (-1, -1) := by
  unfold mulEis zeta3
  decide

/-- Powers in `ℤ[ζ₃]`. -/
def powEis (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => mulEis (powEis u n) u

/-- `ζ₃³ = 1`. -/
theorem zeta3_pow_three : powEis zeta3 3 = (1, 0) := by
  decide

/-- `ζ₃⁶ = 1`, so `ζ₃ ∈ μ₆`. -/
theorem zeta3_pow_six : powEis zeta3 6 = (1, 0) := by
  decide

/-- `(-ζ₃)³ = -1`. -/
theorem negZeta3_pow_three : powEis (0, -1) 3 = (-1, 0) := by
  decide

/-- `(-ζ₃)⁶ = 1`, i.e. `μ₆ = ⟨-ζ₃⟩`. -/
theorem negZeta3_pow_six : powEis (0, -1) 6 = (1, 0) := by
  decide

/-! ## Roots of unity in a field

The following lemmas isolate the exact root-of-unity argument used in the text
to pass from `μ(K_DL) = μ₆` to the square identity `(υ/ε₀)² = ζ'`. -/

/-- In a field, every square root of `1` is `±1`. -/
theorem sq_eq_one_or_eq_neg_one {K : Type*} [Field K] {x : K} (h : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have hfac : (x - 1) * (x + 1) = 0 := by
    have hxy : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
    rw [hxy, h]
    ring
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left
    linear_combination h1
  · right
    linear_combination h1

/-- In a field of characteristic `0` in which `-1` is not a square,
no sixth root of unity has square `-1`.  This is the formal content of
`4 ∤ |μ(K_DL)|` together with `ζ₃⁶ = 1`. -/
theorem sq_ne_neg_one_of_pow_six {K : Type*} [Field K] [CharZero K] {ζ : K}
    (h6 : ζ ^ 6 = 1) : ζ ^ 2 ≠ -1 := by
  intro h
  have h4 : ζ ^ 4 = 1 := by
    have hsq : ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
    rw [hsq, h]
    norm_num
  have hsplit : ζ ^ 6 = ζ ^ 4 * ζ ^ 2 := by ring
  rw [h6, h4, h] at hsplit
  have h1m : (1 : K) = -1 := by simpa using hsplit
  have h2 : (2 : K) = 0 := by linear_combination h1m
  exact two_ne_zero h2

/-- If `-1` is not a square in `K`, then a twelfth root of unity is already a
sixth root of unity.  This is the step `(υ/ε₀)¹² = 1 ⟹ (υ/ε₀) ∈ μ₆`. -/
theorem pow_six_eq_one_of_pow_twelve {K : Type*} [Field K] [CharZero K]
    {w : K} (hno : ∀ z : K, z ^ 2 ≠ -1) (h : w ^ 12 = 1) : w ^ 6 = 1 := by
  have hz4 : (w ^ 3) ^ 4 = 1 := by
    have hpow : (w ^ 3) ^ 4 = w ^ 12 := by ring
    rw [hpow, h]
  have hz2sq : ((w ^ 3) ^ 2) ^ 2 = 1 := by
    have hpow : ((w ^ 3) ^ 2) ^ 2 = (w ^ 3) ^ 4 := by ring
    rw [hpow, hz4]
  have hz2 : (w ^ 3) ^ 2 = 1 := by
    rcases sq_eq_one_or_eq_neg_one hz2sq with h1 | h1
    · exact h1
    · exact absurd h1 (hno (w ^ 3))
  have hw6 : w ^ 6 = (w ^ 3) ^ 2 := by ring
  rw [hw6, hz2]

/-- The key identity used in the proof of `Q(K_DL) = 1`:
if `υ ῡ = ε₀²`, then `(υ/ε₀)² = υ/ῡ`. -/
theorem ratio_sq_eq {K : Type*} [Field K] {u ubar eps0 : K}
    (hu : u ≠ 0) (hubar : ubar ≠ 0) (heps : eps0 ≠ 0)
    (hprod : u * ubar = eps0 ^ 2) :
    (u / eps0) ^ 2 = u / ubar := by
  field_simp
  rw [← hprod]

/-- The literal form of the identity in the text:
`(υ/ε₀)² = (υ/ῡ)(υῡ/ε₀²)`. -/
theorem unit_ratio_sq_identity {K : Type*} [Field K] {u ubar eps0 : K}
    (hu : u ≠ 0) (hubar : ubar ≠ 0) (heps : eps0 ≠ 0)
    (hprod : u * ubar = eps0 ^ 2) :
    (u / eps0) ^ 2 = (u / ubar) * (u * ubar / eps0 ^ 2) := by
  have h2 : (u / eps0) ^ 2 = u / ubar := ratio_sq_eq hu hubar heps hprod
  rw [h2, hprod]
  have hsq : eps0 ^ 2 ≠ 0 := by
    rw [pow_two]
    exact mul_ne_zero heps heps
  rw [div_self hsq, mul_one]

/-- Consequently, if `υ/ῡ` is a sixth root of unity then `υ/ε₀` is a twelfth
root of unity. -/
theorem pow_twelve_of_ratio {K : Type*} [Field K] {u ubar eps0 : K}
    (hu : u ≠ 0) (hubar : ubar ≠ 0) (heps : eps0 ≠ 0)
    (hprod : u * ubar = eps0 ^ 2) (hzeta : (u / ubar) ^ 6 = 1) :
    (u / eps0) ^ 12 = 1 := by
  have h2 : (u / eps0) ^ 2 = u / ubar := ratio_sq_eq hu hubar heps hprod
  have hpow : (u / eps0) ^ 12 = ((u / eps0) ^ 2) ^ 6 := by ring
  rw [hpow, h2, hzeta]

/-! ## The Pell unit calculation

We now formalize the calculation `υ = ζ εᵐ`, `υ συ = 1`, `ε σε = -1`,
which forces `ζ² = (-1)ᵐ` and hence `ζ = ±1`.  This is the algebraic heart
of the Hasse unit-index statement and of Pell integrality. -/

/-- For `u = ζ εᵐ` with `σ(ζ) = ζ`, `ζ⁶ = 1` and `ε σ(ε) = -1`,
the Pell relation `u σ(u) = 1` forces `ζ² = (-1)ᵐ`. -/
theorem pell_exponent_even {K : Type*} [Field K] (σ : K →+* K) (m : ℕ)
    {ζ ε u : K}
    (hσζ : σ ζ = ζ) (_hζ6 : ζ ^ 6 = 1) (hεσ : ε * σ ε = -1)
    (hu : u = ζ * ε ^ m) (hPell : u * σ u = 1) :
    ζ ^ 2 = (-1) ^ m := by
  have hσu : σ u = ζ * (σ ε) ^ m := by
    rw [hu, map_mul, map_pow, hσζ]
  rw [hσu, hu] at hPell
  have hεm : ε ^ m * (σ ε) ^ m = (-1) ^ m := by
    rw [← mul_pow, hεσ]
  have hkey : ζ ^ 2 * (ε ^ m * (σ ε) ^ m) = 1 := by
    calc ζ ^ 2 * (ε ^ m * (σ ε) ^ m)
        = (ζ * ε ^ m) * (ζ * (σ ε) ^ m) := by ring
      _ = 1 := hPell
  rw [hεm] at hkey
  have hsign : (-1 : K) ^ m * (-1) ^ m = 1 := by
    have hneg : (-1 : K) * (-1) = 1 := by norm_num
    rw [← mul_pow, hneg, one_pow]
  calc ζ ^ 2 = ζ ^ 2 * ((-1 : K) ^ m * (-1) ^ m) := by rw [hsign, mul_one]
    _ = (ζ ^ 2 * (-1 : K) ^ m) * (-1) ^ m := by ring
    _ = 1 * (-1) ^ m := by rw [hkey]
    _ = (-1) ^ m := one_mul _

/-- The unit-index core: the root-of-unity factor of a Pell unit is `±1`. -/
theorem hasse_unit_index_core {K : Type*} [Field K] [CharZero K]
    (σ : K →+* K) (m : ℕ) {ζ ε u : K}
    (hσζ : σ ζ = ζ) (hζ6 : ζ ^ 6 = 1) (hεσ : ε * σ ε = -1)
    (hu : u = ζ * ε ^ m) (hPell : u * σ u = 1) :
    ζ = 1 ∨ ζ = -1 := by
  have hζ2_eq : ζ ^ 2 = (-1 : K) ^ m :=
    pell_exponent_even σ m hσζ hζ6 hεσ hu hPell
  have hζsq_ne : ζ ^ 2 ≠ -1 := sq_ne_neg_one_of_pow_six hζ6
  have hsign_sq : ((-1 : K) ^ m) ^ 2 = 1 := by
    rw [pow_two, ← mul_pow]
    have hneg : (-1 : K) * (-1) = 1 := by norm_num
    rw [hneg, one_pow]
  have hsign : (-1 : K) ^ m = 1 ∨ (-1 : K) ^ m = -1 :=
    sq_eq_one_or_eq_neg_one hsign_sq
  have hζ2 : ζ ^ 2 = 1 := by
    rcases hsign with hs | hs
    · rw [hζ2_eq, hs]
    · exfalso
      apply hζsq_ne
      rw [hζ2_eq, hs]
  exact sq_eq_one_or_eq_neg_one hζ2

/-- Pell integrality: a Pell unit `u = ζ εᵐ` is, up to sign, a power of the
fundamental unit `ε = 1 + √2`, hence lies in `ℤ[√2]`. -/
theorem pell_solution_is_power_of_fundamental {K : Type*} [Field K] [CharZero K]
    (σ : K →+* K) (m : ℕ) {ζ ε u : K}
    (hσζ : σ ζ = ζ) (hζ6 : ζ ^ 6 = 1) (hεσ : ε * σ ε = -1)
    (hu : u = ζ * ε ^ m) (hPell : u * σ u = 1) :
    u = ε ^ m ∨ u = -(ε ^ m) := by
  have hζ : ζ = 1 ∨ ζ = -1 :=
    hasse_unit_index_core σ m hσζ hζ6 hεσ hu hPell
  rcases hζ with h | h
  · left
    rw [hu, h, one_mul]
  · right
    rw [hu, h, neg_one_mul]

/-- The Pell equation `x² - 2y² = 1` is exactly the unit equation
`u σ(u) = 1` for `u = x + y√2`. -/
theorem pell_iff_unit {K : Type*} [Field K] (σ : K →+* K)
    {x y s u : K}
    (hσx : σ x = x) (hσy : σ y = y) (hσs : σ s = -s)
    (hs2 : s ^ 2 = 2) (hu : u = x + y * s) :
    u * σ u = 1 ↔ x ^ 2 - 2 * y ^ 2 = 1 := by
  have hσu : σ u = x - y * s := by
    rw [hu, map_add, map_mul, hσx, hσy, hσs]
    ring
  have hprod : (x + y * s) * (x - y * s) = x ^ 2 - 2 * y ^ 2 := by
    have hexp : (x + y * s) * (x - y * s) = x ^ 2 - y ^ 2 * s ^ 2 := by ring
    rw [hexp, hs2]
    ring
  rw [hσu, hu, hprod]

/-- Proposition (Hasse unit index and Pell integrality), algebraic transfer form:
a Pell solution `u = x + y√2` whose unit is represented through the Hasse
decomposition `u = ζ εᵐ` has `ζ = ±1` and is `±εᵐ ∈ ℤ[√2]`. -/
theorem hasse_pell_integrality {K : Type*} [Field K] [CharZero K]
    (σ : K →+* K) (m : ℕ) {ζ ε u s x y : K}
    (hσζ : σ ζ = ζ) (hζ6 : ζ ^ 6 = 1) (hεσ : ε * σ ε = -1)
    (hunit : u = ζ * ε ^ m)
    (hσx : σ x = x) (hσy : σ y = y) (hσs : σ s = -s) (hs2 : s ^ 2 = 2)
    (hrep : u = x + y * s) (hPell : x ^ 2 - 2 * y ^ 2 = 1) :
    (ζ = 1 ∨ ζ = -1) ∧ (u = ε ^ m ∨ u = -(ε ^ m)) := by
  have hσu : σ u = x - y * s := by
    rw [hrep, map_add, map_mul, hσx, hσy, hσs]
    ring
  have hprod : (x + y * s) * (x - y * s) = x ^ 2 - 2 * y ^ 2 := by
    have hexp : (x + y * s) * (x - y * s) = x ^ 2 - y ^ 2 * s ^ 2 := by ring
    rw [hexp, hs2]
    ring
  have hunitrel : u * σ u = 1 := by
    rw [hσu, hrep, hprod, hPell]
  exact ⟨hasse_unit_index_core σ m hσζ hζ6 hεσ hunit hunitrel,
         pell_solution_is_power_of_fundamental σ m hσζ hζ6 hεσ hunit hunitrel⟩

/-! ## Existential definability of `ℤ` in `R = ℤ[ζ₃]`

This is the Denef–Lipshitz consequence recorded in part (3) of the proposition. -/

/-- `ℤ` is ring-natively positive-existentially definable in `ℤ[ζ₃]`. -/
theorem eisenstein_integers_pe_definable :
    TotallyRealH10.IsRingDiophantine (fun x : TotallyRealH10.EisensteinInt => ∃ n : ℤ, x = (n : TotallyRealH10.EisensteinInt)) :=
  TotallyRealH10.denef_lipshitz_Z_in_Eisenstein

end TotallyRealH10.Sec6_HasseUnitPell
