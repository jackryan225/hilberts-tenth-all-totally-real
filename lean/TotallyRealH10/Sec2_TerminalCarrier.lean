import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

/-!
# §2: The terminal prime triple and the universal marked carrier

The terminal triple gives a point satisfying the curve equation. Separate lemmas
describe the coordinate lattice and torsion under an isogeny. The existential
carrier conclusions below take the construction in §§2–3 as a hypothesis.
-/

namespace TotallyRealH10.Sec2_TerminalCarrier

open TotallyRealH10

/-! ## The terminal prime triple and the explicit point -/

/-- The terminal prime triple `(m₁,n₁,l₁)`, the auxiliary element `ρ`, and
the constant `C = 54 p_* |N(ρ)|`.  The field `E.F` is the totally complex
field `F = K(√s, ζ₃)`, and `E.B` is the coefficient of the marked curve
`E_B : y(y+B)=x³`.

The linear relation is exactly the relation
`l₁ = β m₁ - n₁`, with `β = C³ ρ`, used in the ABHS construction. -/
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

namespace TerminalPrimeTriple

/-- The explicit point
`P_* = (C ρ m₁ n₁, ρ m₁ n₁²)` from the ABHS construction. -/
def point {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : E.F × E.F :=
  ((T.C : E.F) * T.rho * T.m1 * T.n1,
    T.rho * T.m1 * T.n1 ^ 2)

end TerminalPrimeTriple

/-- The key algebraic verification: the point `P_*` lies on
`E_B : y(y+B)=x³`.  This is the identity
`y(P_*)(y(P_*)+B) = x(P_*)^3`. -/
theorem terminal_point_curve_identity {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) :
    T.point.2 * (T.point.2 + E.B) = T.point.1 ^ 3 := by
  have hrel : T.n1 + T.l1 = T.beta * T.m1 := by
    rw [T.linear_relation]
    ring
  have hrelC : T.n1 + T.l1 = (T.C : E.F) ^ 3 * T.rho * T.m1 := by
    calc
      T.n1 + T.l1 = T.beta * T.m1 := hrel
      _ = (T.C : E.F) ^ 3 * T.rho * T.m1 := by
        rw [T.beta_eq]
  change (T.rho * T.m1 * T.n1 ^ 2) *
        (T.rho * T.m1 * T.n1 ^ 2 + E.B) =
      ((T.C : E.F) * T.rho * T.m1 * T.n1) ^ 3
  rw [T.curve_coeff]
  calc
    (T.rho * T.m1 * T.n1 ^ 2) *
        (T.rho * T.m1 * T.n1 ^ 2 + T.rho * T.m1 * T.n1 * T.l1)
        = (T.rho * T.m1 * T.n1 ^ 2) *
            (T.rho * T.m1 * T.n1) * (T.n1 + T.l1) := by
          ring
    _ = (T.rho * T.m1 * T.n1 ^ 2) *
            (T.rho * T.m1 * T.n1) *
              ((T.C : E.F) ^ 3 * T.rho * T.m1) := by
          rw [hrelC]
    _ = ((T.C : E.F) * T.rho * T.m1 * T.n1) ^ 3 := by
          ring

/-- Bijectivity of the linear relation gives `B ≠ 0`. -/
theorem terminal_B_ne_zero {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : E.B ≠ 0 := by
  rw [T.curve_coeff]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero T.rho_ne_zero T.m1_ne_zero) T.n1_ne_zero)
    T.l1_ne_zero

/-- The `y`-coordinate of `P_*` is nonzero. -/
theorem terminal_point_y_ne_zero {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : T.point.2 ≠ 0 := by
  change T.rho * T.m1 * T.n1 ^ 2 ≠ 0
  exact mul_ne_zero (mul_ne_zero T.rho_ne_zero T.m1_ne_zero)
    (pow_ne_zero 2 T.n1_ne_zero)

/-- In particular, `P_*` is not the identity/zero point. -/
theorem terminal_point_ne_zero {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) : T.point ≠ (0, 0) := by
  intro h
  have hy : T.point.2 = 0 := by
    rw [h]
  exact terminal_point_y_ne_zero T hy

/-- The terminal triple produces a genuine nonzero point of `E_B`. -/
theorem terminal_triple_has_curve_point {K : TotallyRealField} {E : MarkedCarrier K}
    (T : TerminalPrimeTriple K E) :
    ∃ P : E.F × E.F,
      P.2 * (P.2 + E.B) = P.1 ^ 3 ∧ P ≠ (0, 0) := by
  exact ⟨T.point, terminal_point_curve_identity T, terminal_point_ne_zero T⟩

/-! ## The constant `C = 54 p_* |N(ρ)| = 2·3³ p_* |N(ρ)|` -/

/-- The factorisation `54 = 2·3³` used for the local cube condition. -/
theorem terminal_constant_factorization (p N : ℕ) :
    54 * p * N = 2 * 3 ^ 3 * p * N := by
  ring_nf

/-- The terminal constant is divisible by `2`, `3`, `6`, and by the marked
prime `p_*`. -/
theorem terminal_constant_dvd (p N : ℕ) :
    (2 ∣ 54 * p * N) ∧ (3 ∣ 54 * p * N) ∧
      (6 ∣ 54 * p * N) ∧ (p ∣ 54 * p * N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨27 * p * N, by ring⟩
  · exact ⟨18 * p * N, by ring⟩
  · exact ⟨9 * p * N, by ring⟩
  · exact ⟨54 * N, by ring⟩

/-- The terminal constant is strictly positive when `p_*` and the norm
factor are positive. -/
theorem terminal_constant_pos {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    0 < 54 * p * N := by
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) hp) hN

/-- At places `v ∣ 3` (so `v(3) > 0`), the exponent inequality
`v(C) ≥ 3v(3) > 2v(3)` gives the strict domination needed for
`1 + C𝓞_v ⊆ (F_v^×)^3`. -/
theorem valuation_three_threshold {vC v3 : ℤ} (hv3 : 0 < v3)
    (h : 3 * v3 ≤ vC) :
    2 * v3 < vC := by
  linarith

/-- The constant ordering `3 < p_* - 1` once `p_* ≥ 73`, used for the
formal-logarithm torsion argument at the marked place. -/
theorem ramification_index_lt_residue_minus_one {p : ℕ} (hp : 73 ≤ p) :
    3 < p - 1 := by
  omega

/-- The formal-logarithm degree estimate: if the degree-`j` coefficient
satisfies `3 v_p(j) < j - 1` and `v_L(t) ≥ 1`, then
`(j - 1) v_L(t) - 3 v_p(j) > 0`. -/
theorem formal_log_term_positive {j : ℕ} {vLt : ℤ} {vpj : ℕ}
    (hj : 2 ≤ j) (hvt : 1 ≤ vLt)
    (hsmall : 3 * (vpj : ℤ) < (j : ℤ) - 1) :
    0 < ((j : ℤ) - 1) * vLt - 3 * (vpj : ℤ) := by
  have hj1 : (0 : ℤ) ≤ (j : ℤ) - 1 := by
    have h2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    linarith
  have hv1 : (0 : ℤ) ≤ vLt - 1 := by linarith
  have hmul : 0 ≤ ((j : ℤ) - 1) * (vLt - 1) :=
    mul_nonneg hj1 hv1
  nlinarith

/-! ## The residues at the marked `p_*`-place -/

/-- If `p` is odd and `0 < a < p`, then `a ≠ p - a`.  This is the
arithmetic point behind
`N_{F/ℚ}(m₁) ≡ t_*` and `N_{F/ℚ}(n₁) ≡ -t_* (mod p_*)`. -/
theorem residue_ne_neg_self {p a : ℕ} (hp_odd : p % 2 = 1)
    (_ha_pos : 0 < a) (ha_lt : a < p) : a ≠ p - a := by
  intro h
  have h2 : p = 2 * a := by omega
  have hp_even : p % 2 = 0 := by
    rw [h2]
    omega
  omega

/-- Two rational norms with residues `a` and `p-a` modulo the odd prime
`p_*` are distinct. -/
theorem norms_distinct_of_residue_neq {p M N a : ℕ}
    (hM : M % p = a) (hN : N % p = p - a)
    (hne : a ≠ p - a) : M ≠ N := by
  intro h
  apply hne
  calc
    a = M % p := hM.symm
    _ = N % p := by rw [h]
    _ = p - a := hN

/-- The terminal norms are distinct once they have the prescribed
opposite residues at the marked `p_*`-place. -/
theorem terminal_norms_distinct {p M N a : ℕ}
    (hp_odd : p % 2 = 1) (ha_pos : 0 < a) (ha_lt : a < p)
    (hM : M % p = a) (hN : N % p = p - a) : M ≠ N :=
  norms_distinct_of_residue_neq hM hN
    (residue_ne_neg_self hp_odd ha_pos ha_lt)

/-! ## The lattice `[3]E_B(F)` and `R P₀` -/

/-- The action of `R = ℤ[ζ₃]` on coordinates `(a,b)` corresponding to
`a + bζ₃`, using `ζ₃² = -1 - ζ₃`. -/
def RAction (r P : ℤ × ℤ) : ℤ × ℤ :=
  (r.1 * P.1 - r.2 * P.2,
    r.1 * P.2 + r.2 * P.1 - r.2 * P.2)

/-- Multiplication by `[3]` in the `R`-coordinate model. -/
def mulByThree (P : ℤ × ℤ) : ℤ × ℤ :=
  (3 * P.1, 3 * P.2)

/-- The image `Λ = [3]E_B(F)` in the `R`-coordinate model. -/
def Lambda : Set (ℤ × ℤ) :=
  Set.range mulByThree

/-- The `R`-orbit of a point `P₀`. -/
def ROrbit (P : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {Q | ∃ r : ℤ × ℤ, RAction r P = Q}

/-- With `P₀ = (3,0)`, one has `[3]E_B(F) = R P₀`; this is
equation `(λ-gen)` of the paper. -/
theorem lambda_eq_rorbit :
    Lambda = ROrbit (3, 0) := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨Q, by ext <;> simp [RAction, mulByThree] <;> ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by ext <;> simp [RAction, mulByThree] <;> ring⟩

/-- Existential membership in `Λ`: `P ∈ [3]E_B(F)` iff `P = [3]Q` for
some `Q`. -/
theorem mem_Lambda_iff_exists_mulByThree (P : ℤ × ℤ) :
    P ∈ Lambda ↔ ∃ Q : ℤ × ℤ, P = mulByThree Q := by
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, hQ.symm⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, hQ.symm⟩

/-- Positive integer multiples in the coordinate model. -/
def integerMultiple (n : ℕ) (P : ℤ × ℤ) : ℤ × ℤ :=
  ((n : ℤ) * P.1, (n : ℤ) * P.2)

/-- An `R`-generator is of infinite order if none of its positive integer
multiples has canonical height zero. -/
def InfiniteOrder {K : TotallyRealField} (E : MarkedCarrier K)
    (P : ℤ × ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → E.canHeight (integerMultiple n P) ≠ 0

/-- The vector `P₀ = (3,0)` is an infinite-order generator of `Λ`: its
canonical height, and those of all positive multiples, are strictly
positive. -/
theorem lambda_generator_infinite_order {K : TotallyRealField}
    (E : MarkedCarrier K) :
    InfiniteOrder E (3, 0) ∧ E.canHeight (3, 0) ≠ 0 := by
  obtain ⟨c, hc, hquad⟩ := E.canHeight_quad
  constructor
  · intro n hn
    have hval : E.canHeight (integerMultiple n (3, 0)) =
        c * (9 * (n : ℝ) ^ 2) := by
      simp only [integerMultiple]
      rw [hquad]
      push_cast
      ring
    rw [hval]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero hn0
    have hpos : 0 < c * (9 * (n : ℝ) ^ 2) :=
      mul_pos hc (mul_pos (by norm_num) hn2)
    exact ne_of_gt hpos
  · have hval : E.canHeight (3, 0) = c * 9 := by
      rw [hquad]
      norm_num
    rw [hval]
    exact ne_of_gt (mul_pos hc (by norm_num))

/-! ## Torsion quotient reduction -/

/-- The torsion-injection argument: if `T₀ = φ(Q)` and `nT₀ = O`, then
`[3](nQ) = O`.  This is the formal reduction used to show that the
torsion quotient injects into `E_B(F)/φE_B(F)`. -/
theorem torsion_preimage_of_phi_torsion
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (ψ : B →+ A)
    (hcomp : ∀ x : A, ψ (φ x) = 3 • x)
    {Q : A} {T0 : B} {n : ℕ}
    (hQ : φ Q = T0) (hT0 : n • T0 = 0) :
    3 • (n • Q) = 0 := by
  have hφn : φ (n • Q) = n • T0 := by
    rw [map_nsmul, hQ]
  have h3 : ψ (φ (n • Q)) = 3 • (n • Q) := hcomp (n • Q)
  rw [hφn] at h3
  have hzero : ψ (n • T0) = 0 := by
    rw [hT0, map_zero]
  exact h3.symm.trans hzero

/-! ## The universal marked rank-one carrier -/

/-- Extract the rank and torsion conclusions from the carrier hypothesis. -/
theorem carrier_exact_rank_one_exact_torsion (K : TotallyRealField) (hCarrier : CarrierExistence K) :
    ∃ E : MarkedCarrier K,
      E.B ≠ 0 ∧ E.hasSinglePlaceMark ∧ E.rRank = 1 ∧ E.torsOrder = 3 := by
  obtain ⟨E, _, _, hr, ht, hm, _, _⟩ := hCarrier
  exact ⟨E, E.B_ne_zero, hm, hr, ht⟩

/-- Combine the arithmetic data supplied by the carrier hypothesis with the
previous calculation in the rank-one coordinate lattice. -/
theorem universal_marked_rank_one_carrier (K : TotallyRealField) (hCarrier : CarrierExistence K) :
    ∃ E : MarkedCarrier K,
      E.B ≠ 0 ∧ Nat.Prime E.pStar ∧ E.hasSinglePlaceMark ∧
      E.rRank = 1 ∧ E.torsOrder = 3 ∧
      Lambda = ROrbit (3, 0) ∧ InfiniteOrder E (3, 0) := by
  obtain ⟨E, _, _, hr, ht, hm, _, _⟩ := hCarrier
  refine ⟨E, E.B_ne_zero, E.pStar_prime, hm, hr, ht, lambda_eq_rorbit, ?_⟩
  exact (lambda_generator_infinite_order E).1

end TotallyRealH10.Sec2_TerminalCarrier
