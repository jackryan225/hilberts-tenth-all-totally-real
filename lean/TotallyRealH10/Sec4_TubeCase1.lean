import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

open Classical

namespace TotallyRealH10.Sec4_TubeCase1

/-!
# Height tube, Case 1: `sqrt 3 ∉ K`

This file formalizes the parts of Jaswal's Case 1 construction which are used by
the total-transfer argument:

* the common ramification of `(-1, 3q)` and `(-1, 11q)` is `{q}`;
* a rational `ξ` satisfying the four-square condition `ξ - 2Q` is automatically
  `> 2Q`, hence gives `z = 1 + Q/ξ ∈ (1, 3/2)`;
* if moreover `1/ξ` is integral at `q`, then the valuation of `z - 1` at the
  marked place is at least one;
* Jaswal's Theorem 1.6 supplies a genuine height tube in the case
  `sqrt 3 ∉ K`.
-/

/-! ## Four squares over `ℚ` -/

/-- `x` is a sum of four rational squares. -/
def SumFourSquaresRat (x : ℚ) : Prop :=
  ∃ a b c d : ℚ, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

theorem sumFourSquaresRat_nonneg {x : ℚ} (hx : SumFourSquaresRat x) :
    0 ≤ x := by
  rcases hx with ⟨a, b, c, d, hdef⟩
  rw [hdef]
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- A nonzero sum of four rational squares is strictly positive. -/
theorem sumFourSquaresRat_pos_of_ne_zero {x : ℚ}
    (hx : SumFourSquaresRat x) (hne : x ≠ 0) : 0 < x := by
  rcases hx with ⟨a, b, c, d, hdef⟩
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hsum_ne : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 := by
    intro hzero
    apply hne
    rw [hdef, hzero]
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 :=
    lt_of_le_of_ne hnonneg (Ne.symm hsum_ne)
  rw [hdef]
  exact hpos

/-- Lagrange's four-square theorem implies that every nonnegative rational is a
sum of four rational squares, by clearing the square denominator. -/
theorem rat_four_squares_of_nonneg (x : ℚ) (hx : 0 ≤ x) :
    ∃ a b c d : ℚ, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have hnum_ge : (0 : ℚ) ≤ (x.num : ℚ) := by
    have hden_pos : (0 : ℚ) < (x.den : ℚ) := by
      exact_mod_cast x.den_pos
    have hden_ne : (x.den : ℚ) ≠ 0 := ne_of_gt hden_pos
    have hxdiv : x = (x.num : ℚ) / (x.den : ℚ) :=
      (Rat.num_div_den x).symm
    have hdiv : 0 ≤ (x.num : ℚ) / (x.den : ℚ) := by
      rwa [← hxdiv]
    have hprod : 0 ≤ ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) :=
      mul_nonneg hdiv (le_of_lt hden_pos)
    have hnum_eq : ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) = (x.num : ℚ) :=
      div_mul_cancel₀ (x.num : ℚ) hden_ne
    rwa [hnum_eq] at hprod
  have hnum_nonneg : 0 ≤ x.num := by
    exact_mod_cast hnum_ge
  let n : ℕ := x.num.natAbs
  have hn_int : (n : ℤ) = x.num := by
    simpa [n] using Int.natAbs_of_nonneg hnum_nonneg
  have hn_rat : (n : ℚ) = (x.num : ℚ) := by
    exact_mod_cast hn_int
  have hx' : x = (n : ℚ) / (x.den : ℚ) := by
    calc
      x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      _ = (n : ℚ) / (x.den : ℚ) := by rw [hn_rat]
  obtain ⟨a, b, c, d, habcd⟩ := TotallyRealH10.lagrange_four_squares (n * x.den)
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := by
    exact_mod_cast x.den_pos
  have hden_ne : (x.den : ℚ) ≠ 0 := ne_of_gt hden_pos
  refine ⟨(a : ℚ) / (x.den : ℚ), (b : ℚ) / (x.den : ℚ),
    (c : ℚ) / (x.den : ℚ), (d : ℚ) / (x.den : ℚ), ?_⟩
  calc
    x = (n : ℚ) / (x.den : ℚ) := hx'
    _ = ((n * x.den : ℕ) : ℚ) / (x.den : ℚ) ^ 2 := by
      push_cast
      field_simp [hden_ne]
    _ = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) /
          (x.den : ℚ) ^ 2 := by
      rw [habcd]
    _ = ((a : ℚ) / (x.den : ℚ)) ^ 2 +
          ((b : ℚ) / (x.den : ℚ)) ^ 2 +
          ((c : ℚ) / (x.den : ℚ)) ^ 2 +
          ((d : ℚ) / (x.den : ℚ)) ^ 2 := by
      push_cast
      field_simp [hden_ne]

/-- The four-square condition is exactly the strict lower bound `2Q < ξ`. -/
theorem case1_four_squares_iff_gt (Q xi : ℚ) :
    (SumFourSquaresRat (xi - 2 * Q) ∧ xi - 2 * Q ≠ 0) ↔ 2 * Q < xi := by
  constructor
  · rintro ⟨hsq, hne⟩
    have hpos := sumFourSquaresRat_pos_of_ne_zero hsq hne
    linarith
  · intro hgt
    refine ⟨rat_four_squares_of_nonneg (xi - 2 * Q) ?_, ?_⟩
    · linarith
    · linarith

/-! ## The rational point `z = 1 + Q/ξ` -/

/-- The point `z` used in Case 1. -/
def case1Z (Q xi : ℚ) : ℚ :=
  1 + Q / xi

theorem case1_z_sub_one (Q xi : ℚ) :
    case1Z Q xi - 1 = Q / xi := by
  unfold case1Z
  ring

/-- The four-square lower bound on `ξ` places `z` in the interval `(1, 3/2)`. -/
theorem case1_z_bounds {Q xi : ℚ} (hQ : 0 < Q) (hxi : 2 * Q < xi) :
    1 < case1Z Q xi ∧ case1Z Q xi < 3 / 2 := by
  have hxi_pos : 0 < xi := by linarith
  have hquot_pos : 0 < Q / xi := div_pos hQ hxi_pos
  have hquot_lt : Q / xi < 1 / 2 := by
    rw [div_lt_iff₀ hxi_pos]
    linarith
  constructor
  · unfold case1Z
    linarith
  · unfold case1Z
    linarith

/-- Additivity of an abstract rational valuation, together with the value at
`q`, gives the valuation lower bound for `q/ξ`. -/
theorem valuation_shift_ge_one
    (q : ℕ) (v : ℚ → ℤ)
    (hv_mul : ∀ a b : ℚ, v (a * b) = v a + v b)
    (hv_q : v (q : ℚ) = 1)
    (xi : ℚ) (hint : 0 ≤ v (xi⁻¹)) :
    1 ≤ v ((q : ℚ) / xi) := by
  calc
    1 ≤ v (q : ℚ) + v (xi⁻¹) := by
      rw [hv_q]
      linarith
    _ = v ((q : ℚ) * xi⁻¹) := (hv_mul _ _).symm
    _ = v ((q : ℚ) / xi) := by
      rw [div_eq_mul_inv]

/-- The rational Case 1 hypotheses on `ξ`: integrality of `1/ξ` at `q`, and
the nonzero four-square condition on `ξ - 2q`. -/
def Case1XiConditionRat (q : ℕ) (v : ℚ → ℤ) (xi : ℚ) : Prop :=
  0 ≤ v (xi⁻¹) ∧
    SumFourSquaresRat (xi - 2 * (q : ℚ)) ∧
      xi - 2 * (q : ℚ) ≠ 0

/-- The resulting properties of `z = 1 + q/ξ`: the interval `(1,3/2)` and the
valuation bound at the marked prime. -/
def Case1ZConditionRat (v : ℚ → ℤ) (z : ℚ) : Prop :=
  1 < z ∧ z < 3 / 2 ∧ 1 ≤ v (z - 1)

/-- The Case 1 four-square/integrality conditions on `ξ` imply the required
total-positivity interval and the valuation bound for `z`. -/
theorem case1_xi_conditions_imply_z_conditions
    (q : ℕ) (hq : 0 < q) (v : ℚ → ℤ)
    (hv_mul : ∀ a b : ℚ, v (a * b) = v a + v b)
    (hv_q : v (q : ℚ) = 1)
    {xi : ℚ} (hxi : Case1XiConditionRat q v xi) :
    Case1ZConditionRat v (case1Z (q : ℚ) xi) := by
  rcases hxi with ⟨hint, hsq, hne⟩
  have hpos : 0 < xi - 2 * (q : ℚ) :=
    sumFourSquaresRat_pos_of_ne_zero hsq hne
  have hgt : 2 * (q : ℚ) < xi := by linarith
  have hqpos : (0 : ℚ) < (q : ℚ) := by
    exact_mod_cast hq
  have hbounds := case1_z_bounds (Q := (q : ℚ)) (xi := xi) hqpos hgt
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  have hz : case1Z (q : ℚ) xi - 1 = (q : ℚ) / xi :=
    case1_z_sub_one (q : ℚ) xi
  rw [hz]
  exact valuation_shift_ge_one q v hv_mul hv_q xi hint

/-- Conversely, every rational `ξ > 2q` with `1/ξ` integral at `q` satisfies
the Case 1 conditions; the four-square representation follows from Lagrange
after clearing the square denominator. -/
theorem case1_rational_xi_satisfies_conditions
    (q : ℕ) (v : ℚ → ℤ) {xi : ℚ}
    (hxi : 2 * (q : ℚ) < xi) (hint : 0 ≤ v (xi⁻¹)) :
    Case1XiConditionRat q v xi := by
  refine ⟨hint, ?_, ?_⟩
  · exact rat_four_squares_of_nonneg (xi - 2 * (q : ℚ)) (by linarith)
  · linarith

/-- The converse direction, packaged: rational `ξ > 2q` with `1/ξ` integral
at `q` satisfies both the rational integrality witness and the four-square
condition. -/
theorem case1_rational_xi_satisfies_both
    (q : ℕ) (v : ℚ → ℤ) {xi : ℚ}
    (hxi : 2 * (q : ℚ) < xi) (hint : 0 ≤ v (xi⁻¹)) :
    (∃ r : ℚ, r = xi⁻¹ ∧ 0 ≤ v r) ∧
      SumFourSquaresRat (xi - 2 * (q : ℚ)) := by
  refine ⟨⟨xi⁻¹, rfl, hint⟩, ?_⟩
  exact rat_four_squares_of_nonneg (xi - 2 * (q : ℚ)) (by linarith)

/-- Rational Case 1 implies the `z` conditions. -/
theorem case1_rational_xi_imply_z_conditions
    (q : ℕ) (hq : 0 < q) (v : ℚ → ℤ)
    (hv_mul : ∀ a b : ℚ, v (a * b) = v a + v b)
    (hv_q : v (q : ℚ) = 1)
    {xi : ℚ} (hxi : 2 * (q : ℚ) < xi) (hint : 0 ≤ v (xi⁻¹)) :
    Case1ZConditionRat v (case1Z (q : ℚ) xi) :=
  case1_xi_conditions_imply_z_conditions q hq v hv_mul hv_q
    (case1_rational_xi_satisfies_conditions q v hxi hint)

/-! ## The same construction over the number field `K` -/

/-- `x` is a sum of four squares in `K`. -/
def SumFourSquaresK (K : TotallyRealH10.TotallyRealField) (x : K.carrier) : Prop :=
  ∃ a b c d : K.carrier, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- `ξ` has inverse integral at every place in `S`. -/
def InvIntegralAtPlaces (K : TotallyRealH10.TotallyRealField)
    (S : Finset K.Place) (xi : K.carrier) : Prop :=
  ∀ w : K.Place, w ∈ S → 0 ≤ K.val w (xi⁻¹)

/-- The literal Case 1 conditions on `ξ` over `K`. -/
def Case1XiConditionK (K : TotallyRealH10.TotallyRealField) (q : ℕ)
    (S : Finset K.Place) (xi : K.carrier) : Prop :=
  InvIntegralAtPlaces K S xi ∧
    SumFourSquaresK K (xi - 2 * (q : K.carrier)) ∧
      xi - 2 * (q : K.carrier) ≠ 0

/-- The point `z = 1 + q/ξ` over `K`. -/
def Case1ZK (K : TotallyRealH10.TotallyRealField) (q : ℕ)
    (xi : K.carrier) : K.carrier :=
  1 + (q : K.carrier) / xi

theorem case1_z_sub_one_K
    (K : TotallyRealH10.TotallyRealField) (q : ℕ) (xi : K.carrier) :
    Case1ZK K q xi - 1 = (q : K.carrier) / xi := by
  unfold Case1ZK
  ring

/-- Valuation computation at a marked place: if `v(q) = 1` and `1/ξ` is
integral, then `v(z - 1) = v(q/ξ) ≥ 1`. -/
theorem case1_valuation_shift_K
    (K : TotallyRealH10.TotallyRealField) (q : ℕ) (qplace : K.Place)
    (xi : K.carrier)
    (hval_mul : ∀ w : K.Place, ∀ a b : K.carrier,
      K.val w (a * b) = K.val w a + K.val w b)
    (hval_q : K.val qplace (q : K.carrier) = 1)
    (hint : 0 ≤ K.val qplace (xi⁻¹)) :
    1 ≤ K.val qplace (Case1ZK K q xi - 1) := by
  rw [case1_z_sub_one_K K q xi]
  calc
    1 ≤ K.val qplace (q : K.carrier) + K.val qplace (xi⁻¹) := by
      rw [hval_q]
      linarith
    _ = K.val qplace ((q : K.carrier) * xi⁻¹) :=
      (hval_mul qplace (q : K.carrier) (xi⁻¹)).symm
    _ = K.val qplace ((q : K.carrier) / xi) := by
      rw [div_eq_mul_inv]

/-- The valuation bound follows directly from the Case 1 integrality hypothesis
at the marked place. -/
theorem case1_xi_condition_valuation_K
    (K : TotallyRealH10.TotallyRealField) (q : ℕ) (S : Finset K.Place)
    (qplace : K.Place) (xi : K.carrier)
    (hval_mul : ∀ w : K.Place, ∀ a b : K.carrier,
      K.val w (a * b) = K.val w a + K.val w b)
    (hval_q : K.val qplace (q : K.carrier) = 1)
    (hxi : Case1XiConditionK K q S xi) (hmem : qplace ∈ S) :
    1 ≤ K.val qplace (Case1ZK K q xi - 1) :=
  case1_valuation_shift_K K q qplace xi hval_mul hval_q
    (hxi.1 qplace hmem)

/-! ## The quaternion ramification sets -/

/-- For `q ≡ 7 (mod 12)`, both `3q` and `11q` are `1 (mod 4)`, hence the
quaternion algebras `(-1, 3q)` and `(-1, 11q)` split at `2` and at infinity. -/
theorem case1_quaternion_discriminants_mod_four (q : ℕ) (hq : q % 12 = 7) :
    (3 * q) % 4 = 1 ∧ (11 * q) % 4 = 1 := by
  constructor
  · omega
  · omega

/-- The common finite ramification of `{3,q}` and `{11,q}` is exactly `{q}`. -/
theorem case1_common_ramification_eq_singleton (q : ℕ) :
    ({3, q} : Finset ℕ) ∩ ({11, q} : Finset ℕ) = {q} := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | rfl
    · rcases h2 with h11 | hq
      · omega
      · exact hq
    · rfl
  · intro hp
    subst hp
    exact ⟨Or.inr rfl, Or.inr rfl⟩

/-- The prime `q` itself belongs to the common ramification set. -/
theorem case1_q_mem_common_ramification (q : ℕ) :
    q ∈ ({3, q} : Finset ℕ) ∩ ({11, q} : Finset ℕ) := by
  simp

/-- If a finite set `S` of places is precisely the fibre above `q`, then the
chosen degree-one place `qplace` belongs to it. -/
theorem case1_mem_common_ramification_of_ratPrime
    (K : TotallyRealH10.TotallyRealField) (q : ℕ) (S : Finset K.Place)
    (hS : ∀ w : K.Place, w ∈ S ↔ K.ratPrime w = q)
    (qplace : K.Place) (hqplace : K.ratPrime qplace = q) :
    qplace ∈ S :=
  (hS qplace).2 hqplace

/-! ## Constants and Jaswal's height tube -/

theorem case1_q_pos_of_gt (q : ℕ) (hq : 324 < q) : 0 < q := by
  omega

theorem case1_Q_gt_324 (q : ℕ) (hq : 324 < q) :
    (324 : ℚ) < (q : ℚ) := by
  exact_mod_cast hq

theorem case1_Q_gt_two (q : ℕ) (hq : 324 < q) :
    (2 : ℚ) < (q : ℚ) := by
  exact_mod_cast (by omega : 2 < q)

/-- In Case 1, Jaswal's Theorem 1.6 supplies a height tube over a genuine totally real field `K`. -/
noncomputable def case1HeightTube (K : TotallyRealH10.TotallyRealField)
    (hGen : TotallyRealH10.GenuineTotallyReal K) (h : K.hasSqrtThree = false) : TotallyRealH10.HeightTube K :=
  Classical.choice (TotallyRealH10.jaswal_v2_thm_1_6 K hGen h)

theorem case1_height_tube_nonempty
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    Nonempty (TotallyRealH10.HeightTube K) :=
  TotallyRealH10.jaswal_v2_thm_1_6 K hGen h

theorem case1_inTube_diophantine
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    TotallyRealH10.IsDiophantine (case1HeightTube K hGen h).inTube :=
  (case1HeightTube K hGen h).inTube_dioph

theorem case1_kappa_pos
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    0 < (case1HeightTube K hGen h).kappa :=
  (case1HeightTube K hGen h).kappa_pos

theorem case1_C_H_pos
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    0 < (case1HeightTube K hGen h).C_H :=
  (case1HeightTube K hGen h).C_H_pos

/-- The polynomial odd-contact height bound supplied by the Case 1 tube. -/
theorem case1_height_bound
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false)
    (x : K.carrier) (hx : (case1HeightTube K hGen h).inTube x) :
    K.height x ≤ (case1HeightTube K hGen h).C_H *
      ((case1HeightTube K hGen h).contactNorm x) ^
        (case1HeightTube K hGen h).kappa :=
  (case1HeightTube K hGen h).height_bound x hx

/-- The tube supplied by Theorem 1.6 has all the structural properties used
downstream. -/
theorem case1_tube_structure
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    ∃ H : TotallyRealH10.HeightTube K,
      0 < H.kappa ∧ 0 < H.C_H ∧
        (∀ x : K.carrier, H.inTube x →
          K.height x ≤ H.C_H * (H.contactNorm x) ^ H.kappa) := by
  let H := case1HeightTube K hGen h
  refine ⟨H, H.kappa_pos, H.C_H_pos, ?_⟩
  intro x hx
  exact H.height_bound x hx

/-- The tube contains all sufficiently large rational points `r > M ≥ 2Q` whose
reciprocal `1/r` is integral at the selected places. -/
theorem case1_tube_contains_large_rationals
    (K : TotallyRealH10.TotallyRealField) (hGen : TotallyRealH10.GenuineTotallyReal K)
    (h : K.hasSqrtThree = false) :
    ∃ M : ℕ, 2 * (case1HeightTube K hGen h).pullbackQ ≤ M ∧
      ∀ r : ℚ, (M : ℚ) < r →
        (∀ w ∈ (case1HeightTube K hGen h).integralityPlaces,
          0 ≤ K.val w (algebraMap ℚ K.carrier r⁻¹)) →
        (case1HeightTube K hGen h).inTube (algebraMap ℚ K.carrier r) :=
  (case1HeightTube K hGen h).contains_large_rat

end TotallyRealH10.Sec4_TubeCase1
