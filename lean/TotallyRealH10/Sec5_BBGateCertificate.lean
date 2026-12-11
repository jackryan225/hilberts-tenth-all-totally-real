import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec5_CommonShiftCompleteness
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Bhargava–Burungale Gate-Valuation Certificate (Proposition 5.4, Part 3)

This module provides a complete, pure-Mathlib, axiom-free verification of the
arithmetic hypotheses of Bhargava–Burungale Lemma 2.2 for the rational gate
parameter `c = 2D / (D + u²)²` arising in Proposition 5.4(3):

1. `rat_four_squares_of_nonneg` and `rationalTube_of_arithmetic` (Lagrange's
   four-square theorem lifted to nonnegative rationals);
2. `RatValuation` (an abstract integer-valued nonarchimedean valuation on `ℚ`)
   together with its canonical instantiation `padicValRatValuation` via
   Mathlib's `padicValRat p` for every rational prime `p`;
3. Exact local gate-valuation formulas at `2`, at `7`, at each selected prime
   `ℓ ∈ S_primes` (`ℓ ≡ 1 mod 8`, `ℓ ∤ L₀`, `v_ℓ(u) = 0`), and at every other
   rational prime `p`;
4. Pure-arithmetic reconstruction of all Bhargava–Burungale Lemma 2.2
   hypotheses (`BBConditions` and `BBCertificate`):
   * `0 < c < 1`,
   * square reduced denominator (`IsSquare c.den`, `∃ d : ℕ, c.den = d ^ 2`),
   * `8 ≤ padicValRat 2 c` (hence `3 ≤ padicValRat 2 c` and `(2 ^ 8 : ℤ) ∣ c.num`),
   * positive squarefree part `m = 7 * ∏ ℓ ∈ S_primes, ℓ` satisfying
     `Squarefree m`, `m % 8 = 7`, and `∃ r : ℚ, r ≠ 0 ∧ c = m * r ^ 2`.

No custom axioms are introduced; any invocation of Bhargava–Burungale Lemma 2.2
takes it as an explicit hypothesis `BB22Hypothesis`.
-/

namespace TotallyRealH10.Sec5_BBGateCertificate

open scoped BigOperators
open TotallyRealH10.Sec5_CommonShiftCompleteness

/-! ## 1. Lagrange four squares on nonnegative rationals -/

/-- Every nonnegative rational is a sum of four rational squares, obtained by
clearing the denominator to a square and applying Lagrange's theorem. -/
theorem rat_four_squares_of_nonneg (x : ℚ) (hx : 0 ≤ x) :
    IsSumFourSquares x := by
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hden_ne : (x.den : ℚ) ≠ 0 := ne_of_gt hden_pos
  have hnum_ge : (0 : ℚ) ≤ (x.num : ℚ) := by
    have hxdiv : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hdiv : 0 ≤ (x.num : ℚ) / (x.den : ℚ) := by rwa [← hxdiv]
    have hprod : 0 ≤ ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) :=
      mul_nonneg hdiv (le_of_lt hden_pos)
    rwa [div_mul_cancel₀ (x.num : ℚ) hden_ne] at hprod
  have hnum_nonneg : 0 ≤ x.num := by exact_mod_cast hnum_ge
  let n : ℕ := x.num.natAbs
  have hn_int : (n : ℤ) = x.num := by
    simpa [n] using Int.natAbs_of_nonneg hnum_nonneg
  have hn_rat : (n : ℚ) = (x.num : ℚ) := by exact_mod_cast hn_int
  have hx' : x = (n : ℚ) / (x.den : ℚ) := by
    calc
      x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      _ = (n : ℚ) / (x.den : ℚ) := by rw [hn_rat]
  obtain ⟨a, b, c, d, habcd⟩ := TotallyRealH10.lagrange_four_squares (n * x.den)
  refine ⟨(a : ℚ) / (x.den : ℚ), (b : ℚ) / (x.den : ℚ),
    (c : ℚ) / (x.den : ℚ), (d : ℚ) / (x.den : ℚ), ?_⟩
  calc
    x = (n : ℚ) / (x.den : ℚ) := hx'
    _ = ((n * x.den : ℕ) : ℚ) / (x.den : ℚ) ^ 2 := by
      push_cast
      field_simp [hden_ne]
    _ = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) / (x.den : ℚ) ^ 2 := by
      rw [habcd]
    _ = ((a : ℚ) / (x.den : ℚ)) ^ 2 +
        ((b : ℚ) / (x.den : ℚ)) ^ 2 +
        ((c : ℚ) / (x.den : ℚ)) ^ 2 +
        ((d : ℚ) / (x.den : ℚ)) ^ 2 := by
      push_cast
      field_simp [hden_ne]

/-- The archimedean lower bound `2Q + 2 < x` already forces `x - 2Q ≥ 0`, so
Lagrange's four-square theorem supplies the full rational tube witness. -/
theorem rationalTube_of_arithmetic (Q : ℕ) (x : ℚ)
    (h : RationalTubeArithmetic Q x) : RationalTube Q x := by
  refine ⟨h, rat_four_squares_of_nonneg (x - 2 * (Q : ℚ)) ?_⟩
  unfold RationalTubeArithmetic at h
  linarith

/-! ## 2. Bhargava–Burungale Lemma 2.2 interface and size estimates -/

/-- The arithmetic hypotheses of Bhargava–Burungale v2, Lemma 2.2, for a
rational number `c`. Includes both the divisibility form `(2 ^ k : ℤ) ∣ c.num`
and the valuation form `3 ≤ padicValRat 2 c`, as well as `Squarefree m`. -/
structure BBConditions (c : ℚ) : Prop where
  pos : 0 < c
  lt_one : c < 1
  square_den : ∃ d : ℕ, c.den = d ^ 2
  two_adic_val : 3 ≤ padicValRat 2 c
  two_adic : ∃ k : ℕ, 3 ≤ k ∧ (2 ^ k : ℤ) ∣ c.num
  squarefree_part : ∃ m : ℕ,
    Squarefree m ∧ m % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ c = (m : ℚ) * r ^ 2

/-- The arithmetic certificate of Bhargava–Burungale Lemma 2.2 beyond the
archimedean bounds `0 < c < 1`. -/
structure BBCertificate (c : ℚ) : Prop where
  square_den : ∃ d : ℕ, c.den = d ^ 2
  two_adic_val : 3 ≤ padicValRat 2 c
  two_adic : ∃ k : ℕ, 3 ≤ k ∧ (2 ^ k : ℤ) ∣ c.num
  squarefree_part : ∃ m : ℕ,
    Squarefree m ∧ m % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ c = (m : ℚ) * r ^ 2

/-- From `BBConditions c`, the reduced denominator satisfies Mathlib's
`IsSquare c.den`. -/
theorem BBConditions.isSquare_den {c : ℚ} (h : BBConditions c) :
    IsSquare c.den := by
  rcases h.square_den with ⟨d, hd⟩
  exact ⟨d, by rw [hd, sq]⟩

/-- The Bhargava–Burungale conclusion `Φ(c)`: existence of rational witnesses
`s, t, z ∈ ℚ` satisfying `(1 - c)(s⁴ - c²)(t⁴ - c²) = z²`. -/
def BBPhi (c : ℚ) : Prop :=
  ∃ s t z : ℚ,
    (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2

/-- The gated test evaluated at `c`. -/
abbrev GatedTest (c : ℚ) : Prop :=
  BBPhi c

/-- The sufficiency direction of Bhargava–Burungale v2, Lemma 2.2, stated as an
explicit hypothesis (never an axiom). -/
def BB22Hypothesis : Prop :=
  ∀ c : ℚ, BBConditions c → BBPhi c

/-- Given Bhargava–Burungale Lemma 2.2 as an explicit hypothesis, any rational
`c` satisfying `BBConditions c` passes the gated test. -/
theorem gated_test_of_bb_conditions (hBB : BB22Hypothesis)
    {c : ℚ} (h : BBConditions c) : GatedTest c :=
  hBB c h

/-- The gate denominator `D + u²` is positive when `D > 14`. -/
theorem gate_den_pos (D u : ℚ) (hD : 14 < D) : 0 < D + u ^ 2 := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

/-- The gate parameter `c = 2D / (D + u²)²` is positive when `D > 14`. -/
theorem gate_parameter_pos (D u : ℚ) (hD : 14 < D) :
    0 < 2 * D / (D + u ^ 2) ^ 2 := by
  have hden : 0 < D + u ^ 2 := gate_den_pos D u hD
  have hden2 : 0 < (D + u ^ 2) ^ 2 := sq_pos_of_pos hden
  have hnum : 0 < 2 * D := by linarith
  exact div_pos hnum hden2

/-- The gate parameter satisfies `c < 1` whenever `D > 14` (indeed
`c ≤ 2 / D < 1 / 7 < 1`). -/
theorem gate_parameter_lt_one (D u : ℚ) (hD : 14 < D) :
    2 * D / (D + u ^ 2) ^ 2 < 1 := by
  have hDpos : 0 < D := by linarith
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hden : 0 < D + u ^ 2 := by linarith
  have hden2 : 0 < (D + u ^ 2) ^ 2 := sq_pos_of_pos hden
  rw [div_lt_iff₀ hden2]
  have hD2 : 2 * D < D * D := by nlinarith
  have hsq : D * D ≤ (D + u ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hDpos) hu2]
  nlinarith

/-- Combining the size bound `14 < D` with the arithmetic certificate gives
all hypotheses `BBConditions (2 * D / (D + u ^ 2) ^ 2)`. -/
theorem bb_conditions_of_certificate
    {D u : ℚ} (hD : 14 < D)
    (cert : BBCertificate (2 * D / (D + u ^ 2) ^ 2)) :
    BBConditions (2 * D / (D + u ^ 2) ^ 2) :=
  ⟨gate_parameter_pos D u hD, gate_parameter_lt_one D u hD,
    cert.square_den, cert.two_adic_val, cert.two_adic, cert.squarefree_part⟩

/-- Completeness data bundling `D > 14` with the arithmetic certificate. -/
structure CompletenessData where
  D : ℚ
  u : ℚ
  D_gt_fourteen : 14 < D
  certificate : BBCertificate (2 * D / (D + u ^ 2) ^ 2)

/-- Conditional completeness of the gated test from `CompletenessData` and
Bhargava–Burungale Lemma 2.2. -/
theorem test_of_local_passing (hBB : BB22Hypothesis) (X : CompletenessData) :
    GatedTest (2 * X.D / (X.D + X.u ^ 2) ^ 2) :=
  gated_test_of_bb_conditions hBB
    (bb_conditions_of_certificate X.D_gt_fourteen X.certificate)

/-! ## 3. Abstract rational valuations and local gate-valuation formulas -/

/-- An integer-valued nonarchimedean valuation on `ℚ`, with the convention
`v 0 = 0` and multiplicativity/ultrametricity away from zero. -/
structure RatValuation where
  v : ℚ → ℤ
  v_zero : v 0 = 0
  v_one : v 1 = 0
  v_mul : ∀ {x y : ℚ}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  v_inv : ∀ {x : ℚ}, x ≠ 0 → v x⁻¹ = -v x
  v_neg : ∀ x : ℚ, v (-x) = v x
  v_add_eq_min : ∀ {x y : ℚ}, x ≠ 0 → y ≠ 0 → v x ≠ v y →
    v (x + y) = min (v x) (v y)

namespace RatValuation

variable (V : RatValuation)

/-- Even integer predicate. -/
def IsEvenInt (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k

/-- Odd integer predicate. -/
def IsOddInt (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k + 1

lemma isEvenInt_iff_even (n : ℤ) : IsEvenInt n ↔ Even n := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

lemma isOddInt_iff_odd (n : ℤ) : IsOddInt n ↔ Odd n :=
  Iff.rfl

lemma val_pow {x : ℚ} (hx : x ≠ 0) (n : ℕ) :
    V.v (x ^ n) = (n : ℤ) * V.v x := by
  induction n with
  | zero => simp [V.v_one]
  | succ n ih =>
    rw [pow_succ, V.v_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

lemma val_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    V.v (x / y) = V.v x - V.v y := by
  rw [div_eq_mul_inv, V.v_mul hx (inv_ne_zero hy), V.v_inv hy]
  ring

lemma val_sub_eq_min {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : V.v x ≠ V.v y) :
    V.v (x - y) = min (V.v x) (V.v y) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [sub_eq_add_neg,
    V.v_add_eq_min hx hny (by simpa [V.v_neg y] using hxy),
    V.v_neg y]

lemma even_two_mul (k : ℤ) : IsEvenInt (2 * k) := ⟨k, rfl⟩

lemma odd_ne_zero {n : ℤ} (h : IsOddInt n) : n ≠ 0 := by
  rcases h with ⟨k, hk⟩
  omega

lemma not_even_and_odd (n : ℤ) : ¬ (IsEvenInt n ∧ IsOddInt n) := by
  rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  omega

lemma odd_neg {n : ℤ} (h : IsOddInt n) : IsOddInt (-n) := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k - 1, by omega⟩

lemma odd_add_even {a b : ℤ} (ha : IsOddInt a) (hb : IsEvenInt b) :
    IsOddInt (a + b) := by
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  exact ⟨k + l, by omega⟩

lemma even_min {a b : ℤ} (ha : IsEvenInt a) (hb : IsEvenInt b) :
    IsEvenInt (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

/-- Exact valuation of the gate parameter `c = 2D / (D + u²)²`:
`v(c) = v(2) + v(D) - 2 v(D + u²)`. -/
theorem val_gate_eq (D u c : ℚ) (hD : D ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (h2 : (2 : ℚ) ≠ 0) (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    V.v c = V.v 2 + V.v D - 2 * V.v (D + u ^ 2) := by
  have hden : (D + u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hDpu
  have hnum : 2 * D ≠ 0 := mul_ne_zero h2 hD
  have hpow : V.v ((D + u ^ 2) ^ 2) = 2 * V.v (D + u ^ 2) := by
    simpa using val_pow V hDpu 2
  rw [hc, val_div V hnum hden, V.v_mul h2 hD, hpow]

/-- If `v(D) ≠ 2 v(u)` (with `D, u ≠ 0`), then `v(D + u²) = min(v(D), 2 v(u))`. -/
theorem val_add_sq_eq_min (D u : ℚ) (hD : D ≠ 0) (hu : u ≠ 0)
    (hne : V.v D ≠ 2 * V.v u) :
    V.v (D + u ^ 2) = min (V.v D) (2 * V.v u) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hpow : V.v (u ^ 2) = 2 * V.v u := by
    simpa using val_pow V hu 2
  have hne' : V.v D ≠ V.v (u ^ 2) := by rwa [hpow]
  rw [V.v_add_eq_min hD hu2 hne', hpow]

/-- General valuation of `D = 14 Π / L₀^8`:
`v(D) = v(14) + v(Π) - 8 v(L₀)`. -/
theorem val_D_eq_general (Pprod L0 D : ℚ) (hPi_ne : Pprod ≠ 0) (hL0_ne : L0 ≠ 0)
    (hD : D = 14 * Pprod / L0 ^ 8) :
    V.v D = V.v 14 + V.v Pprod - 8 * V.v L0 := by
  have h14ne : (14 : ℚ) ≠ 0 := by norm_num
  have hL0pow : L0 ^ 8 ≠ 0 := pow_ne_zero 8 hL0_ne
  have hpow : V.v (L0 ^ 8) = 8 * V.v L0 := by
    simpa using val_pow V hL0_ne 8
  rw [hD, val_div V (mul_ne_zero h14ne hPi_ne) hL0pow, V.v_mul h14ne hPi_ne, hpow]

/-- Valuation of `D = 14 Π / L₀^8` when `v(14) = 1`, `v(Π) = b`, `v(L₀) = a`. -/
theorem val_D_eq (Pprod L0 D : ℚ) (b a : ℤ)
    (h14 : V.v 14 = 1) (hPi : V.v Pprod = b) (hL0 : V.v L0 = a)
    (hPi_ne : Pprod ≠ 0) (hL0_ne : L0 ≠ 0)
    (hD : D = 14 * Pprod / L0 ^ 8) :
    V.v D = 1 + b - 8 * a := by
  rw [val_D_eq_general V Pprod L0 D hPi_ne hL0_ne hD, h14, hPi, hL0]

/-- At a selected prime `ℓ = ℓ_{α,θ}`, where `v_ℓ(2) = 0`, `v_ℓ(D) = 1`, and
`v_ℓ(u) = 0` (`u ≠ 0`), we obtain `v_ℓ(c) = 1`. -/
theorem val_gate_at_selected_prime (D u c : ℚ)
    (hD : D ≠ 0) (hu : u ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (h2 : V.v 2 = 0) (hDv : V.v D = 1) (huv : V.v u = 0)
    (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    V.v c = 1 := by
  have hne : V.v D ≠ 2 * V.v u := by rw [hDv, huv]; norm_num
  have hsum : V.v (D + u ^ 2) = 0 := by
    rw [val_add_sq_eq_min V D u hD hu hne, hDv, huv]
    norm_num
  rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hDv, hsum]
  ring

/-- At the prime `2`, with `v₂(D) = 1 - 8a` (`a ≥ 1`) and `v₂(2) = 1`, the
valuation `v₂(c)` is even and at least `8` (for every `u : ℚ`, including `u = 0`). -/
theorem val_gate_at_two (D u c : ℚ) (a : ℤ)
    (hD : D ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (ha : 1 ≤ a) (h2 : V.v 2 = 1) (hDv : V.v D = 1 - 8 * a)
    (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    IsEvenInt (V.v c) ∧ 8 ≤ V.v c := by
  by_cases hu : u = 0
  · subst u
    have hsum : V.v (D + 0 ^ 2) = 1 - 8 * a := by simpa using hDv
    have hvc : V.v c = 8 * a := by
      rw [val_gate_eq V D 0 c hD hDpu (by norm_num) hc, h2, hsum, hDv]
      ring
    exact ⟨⟨4 * a, by omega⟩, by omega⟩
  · have hne : V.v D ≠ 2 * V.v u := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : V.v (D + u ^ 2) = V.v D := by
        rw [val_add_sq_eq_min V D u hD hu hne, min_eq_left (le_of_lt hlt)]
      have hvc : V.v c = 8 * a := by
        rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hmin, hDv]
        ring
      exact ⟨⟨4 * a, by omega⟩, by omega⟩
    · have hmin : V.v (D + u ^ 2) = 2 * V.v u := by
        rw [val_add_sq_eq_min V D u hD hu hne, min_eq_right (le_of_lt hgt)]
      have hvc : V.v c = 2 - 8 * a - 4 * V.v u := by
        rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hmin, hDv]
        ring
      exact ⟨⟨1 - 4 * a - 2 * V.v u, by omega⟩, by omega⟩

/-- At the prime `7`, with `v₇(D) = 1 - 8a` (`a ≥ 1`) and `v₇(2) = 0`, the
valuation `v₇(c)` is odd and at least `7` (for every `u : ℚ`, including `u = 0`). -/
theorem val_gate_at_seven (D u c : ℚ) (a : ℤ)
    (hD : D ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (ha : 1 ≤ a) (h2 : V.v 2 = 0) (hDv : V.v D = 1 - 8 * a)
    (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    IsOddInt (V.v c) ∧ 7 ≤ V.v c := by
  by_cases hu : u = 0
  · subst u
    have hsum : V.v (D + 0 ^ 2) = 1 - 8 * a := by simpa using hDv
    have hvc : V.v c = 8 * a - 1 := by
      rw [val_gate_eq V D 0 c hD hDpu (by norm_num) hc, h2, hsum, hDv]
      ring
    exact ⟨⟨4 * a - 1, by omega⟩, by omega⟩
  · have hne : V.v D ≠ 2 * V.v u := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : V.v (D + u ^ 2) = V.v D := by
        rw [val_add_sq_eq_min V D u hD hu hne, min_eq_left (le_of_lt hlt)]
      have hvc : V.v c = 8 * a - 1 := by
        rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hmin, hDv]
        ring
      exact ⟨⟨4 * a - 1, by omega⟩, by omega⟩
    · have hmin : V.v (D + u ^ 2) = 2 * V.v u := by
        rw [val_add_sq_eq_min V D u hD hu hne, min_eq_right (le_of_lt hgt)]
      have hvc : V.v c = 1 - 8 * a - 4 * V.v u := by
        rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hmin, hDv]
        ring
      exact ⟨⟨-4 * a - 2 * V.v u, by omega⟩, by omega⟩

/-- At every other prime `p ∉ {2, 7} ∪ S_primes`, where `v_p(D) = -8a` and
`v_p(2) = 0`, the valuation `v_p(c)` is even. -/
theorem val_gate_at_other_prime (D u c : ℚ) (a : ℤ)
    (hD : D ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (h2 : V.v 2 = 0) (hDv : V.v D = -8 * a)
    (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    IsEvenInt (V.v c) := by
  rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hDv]
  exact ⟨-4 * a - V.v (D + u ^ 2), by ring⟩

/-- Soundness-side valuation of `c` and `1 - c`: if `v(D) = A > 0` is odd,
`v(2) = 0`, and `u = 0` or `A ≤ v(u)`, then `v(c) = -A` and `v(1 - c) = -A`. -/
theorem val_one_sub_of_gate (D u c : ℚ) (A : ℤ)
    (hD : D ≠ 0) (hDpu : D + u ^ 2 ≠ 0)
    (hApos : 0 < A) (_hAodd : IsOddInt A)
    (h2 : V.v 2 = 0) (hDv : V.v D = A) (hu : u = 0 ∨ A ≤ V.v u)
    (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    V.v c = -A ∧ V.v (1 - c) = -A := by
  have hsum : V.v (D + u ^ 2) = A := by
    rcases hu with rfl | huv
    · simpa using hDv
    · have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, V.v_zero] at huv
        omega
      have hne : V.v D ≠ 2 * V.v u := by omega
      rw [val_add_sq_eq_min V D u hD hu0 hne, hDv, min_eq_left (by omega)]
  have hcval : V.v c = -A := by
    rw [val_gate_eq V D u c hD hDpu (by norm_num) hc, h2, hDv, hsum]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, V.v_zero] at hcval
    omega
  have hnc_ne : -c ≠ 0 := neg_ne_zero.mpr hc_ne
  have hdist : V.v (1 : ℚ) ≠ V.v (-c) := by
    rw [V.v_one, V.v_neg, hcval]
    omega
  have h1c : V.v (1 - c) = -A := by
    rw [sub_eq_add_neg, V.v_add_eq_min one_ne_zero hnc_ne hdist,
      V.v_one, V.v_neg, hcval, min_eq_right (by omega : -A ≤ (0 : ℤ))]
  exact ⟨hcval, h1c⟩

end RatValuation

/-- For an odd negative gate valuation `v(c) = -A`, every `s⁴ - c²` has nonzero
even valuation. -/
theorem val_fourth_sub_sq_even
    (V : RatValuation) (c s : ℚ) (A : ℤ)
    (hApos : 0 < A) (hAodd : RatValuation.IsOddInt A)
    (hc_val : V.v c = -A) :
    RatValuation.IsEvenInt (V.v (s ^ 4 - c ^ 2)) ∧
      V.v (s ^ 4 - c ^ 2) ≠ 0 := by
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, V.v_zero] at hc_val
    omega
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hc2_val : V.v (c ^ 2) = 2 * V.v c := by
    simpa using RatValuation.val_pow V hc_ne 2
  by_cases hs : s = 0
  · subst s
    have hcalc : V.v ((0 : ℚ) ^ 4 - c ^ 2) = 2 * (-A) := by
      have hz4 : (0 : ℚ) ^ 4 = 0 := by norm_num
      rw [hz4, zero_sub, V.v_neg, hc2_val, hc_val]
    exact ⟨⟨-A, by omega⟩, by omega⟩
  · have hs4_ne : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
    have hs4_val : V.v (s ^ 4) = 4 * V.v s := by
      simpa using RatValuation.val_pow V hs 4
    have hdist : V.v (s ^ 4) ≠ V.v (c ^ 2) := by
      rw [hs4_val, hc2_val, hc_val]
      rcases hAodd with ⟨k, hk⟩
      omega
    have hcalc : V.v (s ^ 4 - c ^ 2) = min (4 * V.v s) (2 * (-A)) := by
      rw [RatValuation.val_sub_eq_min V hs4_ne hc2_ne hdist, hs4_val, hc2_val, hc_val]
    constructor
    · rw [hcalc]
      exact RatValuation.even_min ⟨2 * V.v s, by ring⟩ ⟨-A, rfl⟩
    · rw [hcalc]
      by_cases hle : 4 * V.v s ≤ 2 * (-A)
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right (le_of_not_ge hle)]; omega

/-! ## 4. Instantiating `RatValuation` with Mathlib's `padicValRat` -/

/-- Ultrametric equality for `padicValRat`: when two nonzero rationals have
distinct `p`-adic valuations, their sum has valuation equal to the minimum. -/
theorem padicValRat_add_eq_min (p : ℕ) [Fact p.Prime] {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : padicValRat p x ≠ padicValRat p y) :
    padicValRat p (x + y) = min (padicValRat p x) (padicValRat p y) := by
  have hsum_ne : x + y ≠ 0 := by
    intro h
    have hxny : x = -y := eq_neg_of_add_eq_zero_left h
    apply hxy
    rw [hxny, padicValRat.neg]
  have hge : min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
    padicValRat.min_le_padicValRat_add hsum_ne
  apply le_antisymm _ hge
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]
    have h1 : min (padicValRat p (x + y)) (padicValRat p (-y)) ≤
        padicValRat p ((x + y) + (-y)) := by
      apply padicValRat.min_le_padicValRat_add
      simpa using hx
    simp only [add_neg_cancel_right, padicValRat.neg] at h1
    rcases le_total (padicValRat p (x + y)) (padicValRat p y) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      omega
  · rw [min_eq_right (le_of_lt hgt)]
    have h1 : min (padicValRat p (x + y)) (padicValRat p (-x)) ≤
        padicValRat p ((x + y) + (-x)) := by
      apply padicValRat.min_le_padicValRat_add
      simpa using hy
    simp only [add_neg_cancel_comm, padicValRat.neg] at h1
    rcases le_total (padicValRat p (x + y)) (padicValRat p x) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      omega

/-- Mathlib's genuine `p`-adic valuation on `ℚ` packaged as a `RatValuation`. -/
noncomputable def padicValRatValuation (p : ℕ) [Fact p.Prime] : RatValuation where
  v := padicValRat p
  v_zero := padicValRat.zero
  v_one := padicValRat.one
  v_mul := fun hx hy => padicValRat.mul hx hy
  v_inv := fun _ => padicValRat.inv _
  v_neg := fun _ => padicValRat.neg _
  v_add_eq_min := fun hx hy hxy => padicValRat_add_eq_min p hx hy hxy

/-! ## 5. Valuation-to-factorization bridge on `ℕ` and `ℚ` -/

/-- A positive natural number whose `p`-adic valuation is even at every prime `p`
is a perfect square. -/
theorem exists_sq_of_even_padicValNat {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → Even (padicValNat p n)) :
    ∃ d : ℕ, n = d ^ 2 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  rw [← pow_mul]
  congr 1
  have hfac : n.factorization p = padicValNat p n := Nat.factorization_def n hp_prime
  rcases heven p hp_prime with ⟨k, hk⟩
  rw [hfac, hk]
  omega

/-- For a nonzero rational `q`, `padicValRat p q = padicValNat p q.num.natAbs - padicValNat p q.den`. -/
theorem padicValRat_eq_num_natAbs_sub_den (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := by
  have hnum_ne : (q.num : ℚ) ≠ 0 := by
    exact_mod_cast Rat.num_ne_zero.mpr hq
  have hden_ne : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast q.den_nz
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq_eq]
  rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
  rfl

/-- By coprimality of reduced numerator and denominator, at least one of
`padicValNat p q.num.natAbs` and `padicValNat p q.den` is zero. -/
lemma padicValNat_num_or_den_zero (p : ℕ) [Fact p.Prime] (q : ℚ) :
    padicValNat p q.num.natAbs = 0 ∨ padicValNat p q.den = 0 := by
  by_cases hdiv : p ∣ q.den
  · left
    have hndiv : ¬ p ∣ q.num.natAbs := by
      intro hnum
      have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hnum hdiv
      rw [q.reduced] at hgcd
      exact (Fact.out : p.Prime).not_dvd_one hgcd
    exact padicValNat.eq_zero_of_not_dvd hndiv
  · right
    exact padicValNat.eq_zero_of_not_dvd hdiv

/-- If `padicValRat p q ≥ 0` (for `q ≠ 0`), then `padicValNat p q.den = 0` and
`padicValRat p q = padicValNat p q.num.natAbs`. -/
lemma padicValNat_den_eq_zero_of_nonneg (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0)
    (hnonneg : 0 ≤ padicValRat p q) :
    padicValNat p q.den = 0 ∧ padicValRat p q = (padicValNat p q.num.natAbs : ℤ) := by
  have heq := padicValRat_eq_num_natAbs_sub_den p hq
  rcases padicValNat_num_or_den_zero p q with hnum | hden
  · rw [hnum, Nat.cast_zero, zero_sub] at heq
    have hden0 : padicValNat p q.den = 0 := by omega
    exact ⟨hden0, by omega⟩
  · rw [hden, Nat.cast_zero, sub_zero] at heq
    exact ⟨hden, heq⟩

/-- If `padicValRat p q` is even (for `q ≠ 0`), then both
`padicValNat p q.num.natAbs` and `padicValNat p q.den` are even. -/
lemma even_padicValNat_num_and_den_of_even (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0)
    (heven : Even (padicValRat p q)) :
    Even (padicValNat p q.num.natAbs) ∧ Even (padicValNat p q.den) := by
  have heq := padicValRat_eq_num_natAbs_sub_den p hq
  rcases heven with ⟨k, hk⟩
  rcases padicValNat_num_or_den_zero p q with hnum | hden
  · refine ⟨⟨0, by omega⟩, ⟨(-k).toNat, ?_⟩⟩
    omega
  · refine ⟨⟨k.toNat, ?_⟩, ⟨0, by omega⟩⟩
    omega

/-- If a nonzero rational `q` has `padicValRat p q ≥ 0` or `Even (padicValRat p q)`
at every prime `p`, then its reduced denominator `q.den` is a perfect square. -/
theorem square_den_of_valuations {q : ℚ} (hq : q ≠ 0)
    (hval : ∀ p : ℕ, (hp : p.Prime) →
      letI : Fact p.Prime := ⟨hp⟩
      0 ≤ padicValRat p q ∨ Even (padicValRat p q)) :
    ∃ d : ℕ, q.den = d ^ 2 := by
  apply exists_sq_of_even_padicValNat q.den_nz
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rcases hval p hp with hnonneg | heven
  · have h0 := (padicValNat_den_eq_zero_of_nonneg p hq hnonneg).1
    exact ⟨0, by omega⟩
  · exact (even_padicValNat_num_and_den_of_even p hq heven).2

/-- If `k ≤ padicValRat p q` for `q ≠ 0`, then `(p ^ k : ℤ) ∣ q.num`. -/
theorem prime_pow_dvd_num_of_padicValRat_ge (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0)
    {k : ℕ} (hk : (k : ℤ) ≤ padicValRat p q) :
    ((p : ℤ) ^ k) ∣ q.num := by
  have hnonneg : 0 ≤ padicValRat p q := le_trans (Nat.cast_nonneg k) hk
  have hval := (padicValNat_den_eq_zero_of_nonneg p hq hnonneg).2
  have hk_nat : k ≤ padicValNat p q.num.natAbs := by omega
  have hnum_abs_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hdvd_nat : p ^ k ∣ q.num.natAbs :=
    (padicValNat_dvd_iff_le hnum_abs_ne).mpr hk_nat
  have hdvd_int : ((p ^ k : ℕ) : ℤ) ∣ (q.num.natAbs : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
  rw [Nat.cast_pow] at hdvd_int
  exact Int.dvd_natAbs.mp hdvd_int

/-- Every positive rational number whose `p`-adic valuation is even at every
prime `p` is the square of a nonzero rational number. -/
theorem exists_rat_sq_of_pos_of_even_valuations {q : ℚ} (hq : 0 < q)
    (heven : ∀ p : ℕ, (hp : p.Prime) →
      letI : Fact p.Prime := ⟨hp⟩
      Even (padicValRat p q)) :
    ∃ r : ℚ, r ≠ 0 ∧ q = r ^ 2 := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_abs_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hnum_pos)
  obtain ⟨a, ha⟩ := exists_sq_of_even_padicValNat hnum_abs_ne (fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact (even_padicValNat_num_and_den_of_even p hq_ne (heven p hp)).1)
  obtain ⟨b, hb⟩ := exists_sq_of_even_padicValNat q.den_nz (fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact (even_padicValNat_num_and_den_of_even p hq_ne (heven p hp)).2)
  have ha_ne : a ≠ 0 := by
    intro h0
    have ha0 : q.num.natAbs = 0 := by rw [ha, h0]; norm_num
    exact hnum_abs_ne ha0
  have hb_ne : b ≠ 0 := by
    intro h0
    have hb0 : q.den = 0 := by rw [hb, h0]; norm_num
    exact q.den_nz hb0
  refine ⟨(a : ℚ) / (b : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr ha_ne) (Nat.cast_ne_zero.mpr hb_ne), ?_⟩
  have hnum_eq : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum_pos)]
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by rw [hnum_eq]
    _ = ((a ^ 2 : ℕ) : ℚ) / ((b ^ 2 : ℕ) : ℚ) := by rw [ha, hb]
    _ = ((a : ℚ) / (b : ℚ)) ^ 2 := by push_cast; ring

/-! ## 6. Arithmetic of the selected prime product `Π = ∏ ℓ ∈ S_primes, ℓ` -/

/-- A product of a finite set of distinct rational primes is squarefree. -/
theorem squarefree_finset_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := hs_prime p hp
      have hne : a ≠ p := fun heq => ha (heq ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

/-- If every `ℓ ∈ S` satisfies `ℓ % 8 = 1`, then `(∏ ℓ ∈ S, ℓ) % 8 = 1`. -/
theorem prod_mod_eight_eq_one (S : Finset ℕ) (hmod : ∀ ℓ ∈ S, ℓ % 8 = 1) :
    (∏ ℓ ∈ S, ℓ) % 8 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hmod a (Finset.mem_insert_self a s),
      ih (fun ℓ hℓ => hmod ℓ (Finset.mem_insert_of_mem hℓ))]

/-- `padicValNat p (∏ ℓ ∈ S, ℓ)` equals `1` if `p ∈ S` and `0` if `p ∉ S`,
whenever `S` is a finite set of rational primes. -/
theorem padicValNat_finset_prod_primes (p : ℕ) [Fact p.Prime]
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    padicValNat p (∏ ℓ ∈ S, ℓ) = if p ∈ S then 1 else 0 := by
  classical
  by_cases hpS : p ∈ S
  · simp only [hpS, ↓reduceIte]
    rw [← Finset.mul_prod_erase S (fun x => x) hpS]
    have herase_ne : (∏ ℓ ∈ S.erase p, ℓ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro ℓ hℓ
      exact (hS ℓ (Finset.mem_of_mem_erase hℓ)).ne_zero
    have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [padicValNat.mul hp_ne herase_ne, padicValNat.self (Fact.out : p.Prime).one_lt]
    have hndiv : ¬ p ∣ ∏ ℓ ∈ S.erase p, ℓ := by
      intro hdvd
      rw [(Fact.out : p.Prime).prime.dvd_finsetProd_iff] at hdvd
      rcases hdvd with ⟨ℓ, hℓ, hpℓ⟩
      have hℓ_prime : ℓ.Prime := hS ℓ (Finset.mem_of_mem_erase hℓ)
      have heq : p = ℓ := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ_prime).mp hpℓ
      exact (Finset.mem_erase.mp hℓ).1 heq.symm
    rw [padicValNat.eq_zero_of_not_dvd hndiv, add_zero]
  · simp only [hpS, ↓reduceIte]
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    rw [(Fact.out : p.Prime).prime.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨ℓ, hℓ, hpℓ⟩
    have hℓ_prime : ℓ.Prime := hS ℓ hℓ
    have heq : p = ℓ := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ_prime).mp hpℓ
    exact hpS (heq ▸ hℓ)

/-- `padicValNat` of `14`: equals `1` at `p = 2` and `p = 7`, and `0` at all
other primes. -/
lemma padicValNat_fourteen (p : ℕ) [Fact p.Prime] :
    padicValNat p 14 = if p = 2 ∨ p = 7 then 1 else 0 := by
  have h14 : (14 : ℕ) = 2 * 7 := by norm_num
  rw [h14, padicValNat.mul (by norm_num) (by norm_num)]
  by_cases h2 : p = 2
  · subst h2
    have h7 : padicValNat 2 7 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    simp [h7]
  · by_cases h7 : p = 7
    · subst h7
      have h2' : padicValNat 7 2 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      simp [h2']
    · have hnd2 : ¬ p ∣ 2 := fun hd =>
        h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
      have hnd7 : ¬ p ∣ 7 := fun hd =>
        h7 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide : Nat.Prime 7)).mp hd)
      simp [h2, h7, padicValNat.eq_zero_of_not_dvd hnd2, padicValNat.eq_zero_of_not_dvd hnd7]

/-! ## 7. Complete pure-arithmetic verification of Bhargava–Burungale Lemma 2.2
for Proposition 5.4, Part 3 -/

/-- The concrete gate setup from Proposition 5.4(3):
* `L0 = D0 * δ` is a positive integer divisible by `14` (i.e., by `2` and `7`);
* `S_primes` is a finite set of rational primes (the eight distinct primes
  `ℓ_{α, θ}` for `θ ∈ Θ`), each satisfying `ℓ ≡ 1 mod 8` (hence `ℓ ∉ {2, 7}`)
  and `ℓ ∤ L0`;
* `D = 14 * (∏ ℓ ∈ S_primes, ℓ) / L0 ^ 8` satisfies `14 < D`;
* `u ∈ ℚ` is nonzero with `v_ℓ(u) = 0` at every `ℓ ∈ S_primes`. -/
structure BBGateSetup where
  L0 : ℕ
  S_primes : Finset ℕ
  u : ℚ
  L0_pos : 0 < L0
  two_dvd_L0 : 2 ∣ L0
  seven_dvd_L0 : 7 ∣ L0
  primes_prime : ∀ ℓ ∈ S_primes, ℓ.Prime
  primes_mod_eight : ∀ ℓ ∈ S_primes, ℓ % 8 = 1
  primes_not_dvd_L0 : ∀ ℓ ∈ S_primes, ¬ ℓ ∣ L0
  u_ne_zero : u ≠ 0
  u_val_selected : ∀ ℓ (hℓ : ℓ ∈ S_primes),
    letI : Fact ℓ.Prime := ⟨primes_prime ℓ hℓ⟩
    padicValRat ℓ u = 0
  D_gt_fourteen : 14 < 14 * ((∏ ℓ ∈ S_primes, ℓ : ℕ) : ℚ) / (L0 : ℚ) ^ 8

namespace BBGateSetup

/-- The product `Π = ∏ ℓ ∈ S_primes, ℓ`. -/
def primeProd (G : BBGateSetup) : ℕ :=
  ∏ ℓ ∈ G.S_primes, ℓ

/-- The gate modulus `D = 14 Π / L₀^8`. -/
def D (G : BBGateSetup) : ℚ :=
  14 * (G.primeProd : ℚ) / (G.L0 : ℚ) ^ 8

/-- The Bhargava–Burungale gate parameter `c = 2D / (D + u²)²`. -/
def c (G : BBGateSetup) : ℚ :=
  2 * G.D / (G.D + G.u ^ 2) ^ 2

/-- The squarefree odd integer `m = 7 * Π`. -/
def sqfPart (G : BBGateSetup) : ℕ :=
  7 * G.primeProd

lemma primeProd_ne_zero (G : BBGateSetup) : G.primeProd ≠ 0 := by
  unfold primeProd
  rw [Finset.prod_ne_zero_iff]
  intro ℓ hℓ
  exact (G.primes_prime ℓ hℓ).ne_zero

lemma primeProd_pos (G : BBGateSetup) : 0 < G.primeProd :=
  Nat.pos_of_ne_zero G.primeProd_ne_zero

lemma two_not_mem (G : BBGateSetup) : 2 ∉ G.S_primes := by
  intro h
  have := G.primes_mod_eight 2 h
  omega

lemma seven_not_mem (G : BBGateSetup) : 7 ∉ G.S_primes := by
  intro h
  have := G.primes_mod_eight 7 h
  omega

lemma D_pos (G : BBGateSetup) : 0 < G.D := by
  have := G.D_gt_fourteen
  unfold D primeProd
  linarith

lemma D_ne_zero (G : BBGateSetup) : G.D ≠ 0 :=
  ne_of_gt G.D_pos

lemma D_add_u_sq_pos (G : BBGateSetup) : 0 < G.D + G.u ^ 2 :=
  gate_den_pos G.D G.u G.D_gt_fourteen

lemma D_add_u_sq_ne_zero (G : BBGateSetup) : G.D + G.u ^ 2 ≠ 0 :=
  ne_of_gt G.D_add_u_sq_pos

lemma c_pos (G : BBGateSetup) : 0 < G.c :=
  gate_parameter_pos G.D G.u G.D_gt_fourteen

lemma c_lt_one (G : BBGateSetup) : G.c < 1 :=
  gate_parameter_lt_one G.D G.u G.D_gt_fourteen

lemma c_ne_zero (G : BBGateSetup) : G.c ≠ 0 :=
  ne_of_gt G.c_pos

/-- Exact formula for `padicValRat p G.D` at any prime `p`. -/
theorem padicValRat_D (G : BBGateSetup) (p : ℕ) [Fact p.Prime] :
    padicValRat p G.D =
      (padicValNat p 14 : ℤ) + (padicValNat p G.primeProd : ℤ) -
        8 * (padicValNat p G.L0 : ℤ) := by
  have hPi_ne : (G.primeProd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr G.primeProd_ne_zero
  have hL0_ne : (G.L0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt G.L0_pos)
  have h := RatValuation.val_D_eq_general (padicValRatValuation p)
    (G.primeProd : ℚ) (G.L0 : ℚ) G.D hPi_ne hL0_ne rfl
  change padicValRat p G.D =
    padicValRat p (14 : ℚ) + padicValRat p (G.primeProd : ℚ) -
      8 * padicValRat p (G.L0 : ℚ) at h
  rw [h, show (14 : ℚ) = ((14 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]

/-- At `p = 2`, `padicValRat 2 G.c` is even and at least `8`. -/
theorem padicValRat_c_at_two (G : BBGateSetup) :
    Even (padicValRat 2 G.c) ∧ 8 ≤ padicValRat 2 G.c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : (1 : ℤ) ≤ (padicValNat 2 G.L0 : ℤ) := by
    have hpos : 0 < padicValNat 2 G.L0 :=
      one_le_padicValNat_of_dvd (ne_of_gt G.L0_pos) G.two_dvd_L0
    omega
  have h14 : padicValNat 2 14 = 1 := by simp [padicValNat_fourteen]
  have hPi : padicValNat 2 G.primeProd = 0 := by
    rw [primeProd, padicValNat_finset_prod_primes 2 G.S_primes G.primes_prime]
    simp [G.two_not_mem]
  have hDv : (padicValRatValuation 2).v G.D = 1 - 8 * (padicValNat 2 G.L0 : ℤ) := by
    change padicValRat 2 G.D = _
    rw [G.padicValRat_D 2, h14, hPi]
    ring
  have h2 : (padicValRatValuation 2).v 2 = 1 := by
    change padicValRat 2 ((2 : ℕ) : ℚ) = 1
    rw [padicValRat.of_nat, padicValNat.self (by decide : 1 < 2)]
    rfl
  have hres := RatValuation.val_gate_at_two (padicValRatValuation 2)
    G.D G.u G.c (padicValNat 2 G.L0 : ℤ) G.D_ne_zero G.D_add_u_sq_ne_zero ha h2 hDv rfl
  exact ⟨(RatValuation.isEvenInt_iff_even _).mp hres.1, hres.2⟩

/-- At `p = 7`, `padicValRat 7 G.c` is odd and at least `7`. -/
theorem padicValRat_c_at_seven (G : BBGateSetup) :
    Odd (padicValRat 7 G.c) ∧ 7 ≤ padicValRat 7 G.c := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ha : (1 : ℤ) ≤ (padicValNat 7 G.L0 : ℤ) := by
    have hpos : 0 < padicValNat 7 G.L0 :=
      one_le_padicValNat_of_dvd (ne_of_gt G.L0_pos) G.seven_dvd_L0
    omega
  have h14 : padicValNat 7 14 = 1 := by simp [padicValNat_fourteen]
  have hPi : padicValNat 7 G.primeProd = 0 := by
    rw [primeProd, padicValNat_finset_prod_primes 7 G.S_primes G.primes_prime]
    simp [G.seven_not_mem]
  have hDv : (padicValRatValuation 7).v G.D = 1 - 8 * (padicValNat 7 G.L0 : ℤ) := by
    change padicValRat 7 G.D = _
    rw [G.padicValRat_D 7, h14, hPi]
    ring
  have h2 : (padicValRatValuation 7).v 2 = 0 := by
    change padicValRat 7 ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  have hres := RatValuation.val_gate_at_seven (padicValRatValuation 7)
    G.D G.u G.c (padicValNat 7 G.L0 : ℤ) G.D_ne_zero G.D_add_u_sq_ne_zero ha h2 hDv rfl
  exact ⟨(RatValuation.isOddInt_iff_odd _).mp hres.1, hres.2⟩

/-- At every selected prime `ℓ ∈ G.S_primes`, `padicValRat ℓ G.c = 1`. -/
theorem padicValRat_c_at_selected (G : BBGateSetup) (ℓ : ℕ) (hℓ : ℓ ∈ G.S_primes) :
    letI : Fact ℓ.Prime := ⟨G.primes_prime ℓ hℓ⟩
    padicValRat ℓ G.c = 1 := by
  have : Fact ℓ.Prime := ⟨G.primes_prime ℓ hℓ⟩
  have hℓ2 : ℓ ≠ 2 := fun h => G.two_not_mem (h ▸ hℓ)
  have hℓ7 : ℓ ≠ 7 := fun h => G.seven_not_mem (h ▸ hℓ)
  have h14 : padicValNat ℓ 14 = 0 := by simp [padicValNat_fourteen, hℓ2, hℓ7]
  have hPi : padicValNat ℓ G.primeProd = 1 := by
    rw [primeProd, padicValNat_finset_prod_primes ℓ G.S_primes G.primes_prime]
    simp [hℓ]
  have hL0 : padicValNat ℓ G.L0 = 0 :=
    padicValNat.eq_zero_of_not_dvd (G.primes_not_dvd_L0 ℓ hℓ)
  have hDv : (padicValRatValuation ℓ).v G.D = 1 := by
    change padicValRat ℓ G.D = 1
    rw [G.padicValRat_D ℓ, h14, hPi, hL0]
    ring
  have h2 : (padicValRatValuation ℓ).v 2 = 0 := by
    change padicValRat ℓ ((2 : ℕ) : ℚ) = 0
    have hnd2 : ¬ ℓ ∣ 2 := fun hd =>
      hℓ2 ((Nat.prime_dvd_prime_iff_eq (G.primes_prime ℓ hℓ) Nat.prime_two).mp hd)
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd2]
    rfl
  exact RatValuation.val_gate_at_selected_prime (padicValRatValuation ℓ)
    G.D G.u G.c G.D_ne_zero G.u_ne_zero G.D_add_u_sq_ne_zero h2 hDv (G.u_val_selected ℓ hℓ) rfl

/-- At every other prime `p ∉ {2, 7} ∪ G.S_primes`, `padicValRat p G.c` is even. -/
theorem padicValRat_c_at_other (G : BBGateSetup) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hpS : p ∉ G.S_primes) :
    Even (padicValRat p G.c) := by
  have h14 : padicValNat p 14 = 0 := by simp [padicValNat_fourteen, hp2, hp7]
  have hPi : padicValNat p G.primeProd = 0 := by
    rw [primeProd, padicValNat_finset_prod_primes p G.S_primes G.primes_prime]
    simp [hpS]
  have hDv : (padicValRatValuation p).v G.D = -8 * (padicValNat p G.L0 : ℤ) := by
    change padicValRat p G.D = _
    rw [G.padicValRat_D p, h14, hPi]
    ring
  have h2 : (padicValRatValuation p).v 2 = 0 := by
    change padicValRat p ((2 : ℕ) : ℚ) = 0
    have hnd2 : ¬ p ∣ 2 := fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd2]
    rfl
  exact (RatValuation.isEvenInt_iff_even _).mp <|
    RatValuation.val_gate_at_other_prime (padicValRatValuation p)
      G.D G.u G.c (padicValNat p G.L0 : ℤ) G.D_ne_zero G.D_add_u_sq_ne_zero h2 hDv rfl

/-- The squarefree part `m = 7 * Π` is squarefree. -/
theorem squarefree_sqfPart (G : BBGateSetup) : Squarefree G.sqfPart := by
  have hS7 : ∀ p ∈ insert 7 G.S_primes, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · decide
    · exact G.primes_prime p hmem
  have hprod : ∏ p ∈ insert 7 G.S_primes, p = G.sqfPart := by
    rw [Finset.prod_insert G.seven_not_mem]
    rfl
  rw [← hprod]
  exact squarefree_finset_prod_primes (insert 7 G.S_primes) hS7

/-- The squarefree part `m = 7 * Π` satisfies `m ≡ 7 mod 8`. -/
theorem sqfPart_mod_eight (G : BBGateSetup) : G.sqfPart % 8 = 7 := by
  unfold sqfPart primeProd
  rw [Nat.mul_mod, prod_mod_eight_eq_one G.S_primes G.primes_mod_eight]

/-- `padicValNat p G.sqfPart` equals `1` at `p = 7` and at `p ∈ G.S_primes`,
and `0` at all other primes. -/
theorem padicValNat_sqfPart (G : BBGateSetup) (p : ℕ) [Fact p.Prime] :
    padicValNat p G.sqfPart = if p = 7 ∨ p ∈ G.S_primes then 1 else 0 := by
  have hS7 : ∀ q ∈ insert 7 G.S_primes, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hmem
    · decide
    · exact G.primes_prime q hmem
  have hprod : ∏ q ∈ insert 7 G.S_primes, q = G.sqfPart := by
    rw [Finset.prod_insert G.seven_not_mem]
    rfl
  rw [← hprod, padicValNat_finset_prod_primes p (insert 7 G.S_primes) hS7]
  simp only [Finset.mem_insert]

/-- The reduced denominator of `G.c` is a perfect square. -/
theorem c_square_den (G : BBGateSetup) : ∃ d : ℕ, G.c.den = d ^ 2 := by
  apply square_den_of_valuations G.c_ne_zero
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    exact Or.inr G.padicValRat_c_at_two.1
  · by_cases hp7 : p = 7
    · subst hp7
      exact Or.inl (by linarith [G.padicValRat_c_at_seven.2])
    · by_cases hpS : p ∈ G.S_primes
      · left
        have h1 := G.padicValRat_c_at_selected p hpS
        linarith
      · exact Or.inr (G.padicValRat_c_at_other p hp2 hp7 hpS)

/-- The `2`-adic condition: `3 ≤ padicValRat 2 G.c` and `(2 ^ 8 : ℤ) ∣ G.c.num`. -/
theorem c_two_adic (G : BBGateSetup) :
    3 ≤ padicValRat 2 G.c ∧ ∃ k : ℕ, 3 ≤ k ∧ (2 ^ k : ℤ) ∣ G.c.num := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : (8 : ℤ) ≤ padicValRat 2 G.c := G.padicValRat_c_at_two.2
  refine ⟨by omega, 8, by omega, ?_⟩
  exact prime_pow_dvd_num_of_padicValRat_ge 2 G.c_ne_zero (k := 8) (by exact_mod_cast h8)

/-- The quotient `G.c / G.sqfPart` is a nonzero rational square; hence
`G.c = (7 * Π) * r²` with `r ≠ 0`, `Squarefree (7 * Π)`, and `(7 * Π) % 8 = 7`. -/
theorem c_squarefree_part (G : BBGateSetup) :
    ∃ m : ℕ, Squarefree m ∧ m % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ G.c = (m : ℚ) * r ^ 2 := by
  have hm_pos_nat : 0 < G.sqfPart := Nat.mul_pos (by decide) G.primeProd_pos
  have hm_pos : (0 : ℚ) < (G.sqfPart : ℚ) := by exact_mod_cast hm_pos_nat
  have hm_ne : (G.sqfPart : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hq_pos : 0 < G.c / (G.sqfPart : ℚ) := div_pos G.c_pos hm_pos
  obtain ⟨r, hr_ne, hr_eq⟩ := exists_rat_sq_of_pos_of_even_valuations hq_pos (fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.div G.c_ne_zero hm_ne, padicValRat.of_nat, G.padicValNat_sqfPart p]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [show ¬ (2 = 7 ∨ 2 ∈ G.S_primes) by simp [G.two_not_mem], ↓reduceIte,
        Nat.cast_zero, sub_zero]
      exact G.padicValRat_c_at_two.1
    · by_cases hp7 : p = 7
      · subst hp7
        simp only [true_or, ↓reduceIte, Nat.cast_one]
        rcases G.padicValRat_c_at_seven.1 with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      · by_cases hpS : p ∈ G.S_primes
        · simp only [hpS, or_true, ↓reduceIte, Nat.cast_one]
          have h1 := G.padicValRat_c_at_selected p hpS
          rw [h1, sub_self]
          exact ⟨0, rfl⟩
        · simp only [hp7, hpS, or_self, ↓reduceIte, Nat.cast_zero, sub_zero]
          exact G.padicValRat_c_at_other p hp2 hp7 hpS)
  refine ⟨G.sqfPart, G.squarefree_sqfPart, G.sqfPart_mod_eight, r, hr_ne, ?_⟩
  calc
    G.c = (G.sqfPart : ℚ) * (G.c / (G.sqfPart : ℚ)) := (mul_div_cancel₀ G.c hm_ne).symm
    _ = (G.sqfPart : ℚ) * r ^ 2 := by rw [hr_eq]

/-- Complete Bhargava–Burungale arithmetic certificate for `G.c`. -/
theorem bb_certificate (G : BBGateSetup) : BBCertificate G.c where
  square_den := G.c_square_den
  two_adic_val := G.c_two_adic.1
  two_adic := G.c_two_adic.2
  squarefree_part := G.c_squarefree_part

/-- Main Theorem (Proposition 5.4, Part 3 — Pure Arithmetic Certificate):
Every `BBGateSetup` satisfies all hypotheses of Bhargava–Burungale v2, Lemma 2.2. -/
theorem bb_conditions (G : BBGateSetup) : BBConditions G.c :=
  bb_conditions_of_certificate G.D_gt_fourteen G.bb_certificate

/-- Conditional completeness of the gated test for any `BBGateSetup` given
Bhargava–Burungale Lemma 2.2 as an explicit hypothesis. -/
theorem gated_test_of_gate_setup (hBB : BB22Hypothesis) (G : BBGateSetup) :
    GatedTest G.c :=
  gated_test_of_bb_conditions hBB G.bb_conditions

end BBGateSetup

end TotallyRealH10.Sec5_BBGateCertificate
