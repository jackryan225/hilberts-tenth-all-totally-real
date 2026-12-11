import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec4_NumberFieldPullback
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Section 4: tube arithmetic over genuine Mathlib number fields

This file proves the pure-Mathlib components of `totally-real-h10.tex`, §§4.1–4.3
and Proposition 4.1, over a genuine number field `K` (`[NumberField K]`,
`[NumberField.IsTotallyReal K]`), its finite places `HeightOneSpectrum (𝓞 K)`, the
canonical height `genuineWeilHeight`, and the canonical odd-contact norm
`genuineOddContactNorm`.

* Jaswal's rational functions `D_q, a_q, b_q, x_q, g_q`, the two contact
  discriminant identities, and total positivity of `g_q(z)` on `1 < z < 3/2`.
* Rational four squares (Lagrange after clearing a square denominator), total
  positivity of nonzero sums of four squares at every real place, and the
  rational converse of tube condition (2).
* The Möbius height bound `h(ξ) ≤ h(1 + Q/ξ) + log (2Q)`.
* The genuine odd-contact transfer `N_Σ(z) ≤ c_S · M(ξ)` along `z = 1 + Q/ξ`.
* Quaternion ramification arithmetic for `(-1,3q)`, `(-1,11q)` and `(-1,qq')`.
* Proposition 4.1 (pulled-back height inequality), with Jaswal's Theorems 1.6 /
  10.2 entering only as an explicit hypothesis, and the acyclic constant order.

No `sorry`, no custom axioms.
-/

namespace TotallyRealH10.Sec4_TubeArithmetic

open scoped BigOperators NumberField
open IsDedekindDomain NumberField
open TotallyRealH10.Sec4_NumberFieldPullback

/-! ## 1. Jaswal's rational coordinate functions (§4 preamble) -/

section Jaswal

variable {F : Type*} [Field F]

/-- `D_q = q^2 + 3`. -/
def Dq (q : F) : F := q ^ 2 + 3

/-- `a_q = (q - 3)(q + 1)/D_q`. -/
def aq (q : F) : F := (q - 3) * (q + 1) / Dq q

/-- `b_q = (q - 1)(q + 3)/D_q^2`. -/
def bq (q : F) : F := (q - 1) * (q + 3) / Dq q ^ 2

/-- `x_q(z) = (a_q z + b_q)/(q z^2)`. -/
def xq (q z : F) : F := (aq q * z + bq q) / (q * z ^ 2)

/-- The degree-four polynomial
`g_q(z) = (a_q z + b_q - q z^2)(a_q z + b_q - 4 q z^2)/(4 q^2)`. -/
def gq (q z : F) : F :=
  (aq q * z + bq q - q * z ^ 2) * (aq q * z + bq q - 4 * q * z ^ 2) / (4 * q ^ 2)

/-- The paper's defining formula `g_q(z) = z^4 (x_q(z) - 1)(x_q(z) - 4)/4`. -/
theorem gq_eq_xq_form [CharZero F] {q z : F} (hq : q ≠ 0) (hz : z ≠ 0) :
    gq q z = z ^ 4 * (xq q z - 1) * (xq q z - 4) / 4 := by
  unfold gq xq
  field_simp

/-- Jaswal's functions commute with ring homomorphisms (e.g. real embeddings). -/
theorem map_gq {L : Type*} [Field L] (φ : F →+* L) (q z : F) :
    φ (gq q z) = gq (φ q) (φ z) := by
  simp [gq, aq, bq, Dq, map_div₀, map_mul, map_sub, map_add, map_pow, map_ofNat]

theorem Dq_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (q : F) :
    0 < Dq q := by
  unfold Dq; positivity

/-- First contact discriminant `a_q^2 + 4 q b_q = 1`. -/
theorem aq_sq_add_four_mul_bq {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : F) : aq q ^ 2 + 4 * q * bq q = 1 := by
  have hD : Dq q ≠ 0 := (Dq_pos q).ne'
  unfold aq bq
  field_simp
  unfold Dq
  ring

/-- Second contact discriminant `a_q^2 + 16 q b_q = ((q^2 + 6q - 3)/D_q)^2`. -/
theorem aq_sq_add_sixteen_mul_bq {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : F) : aq q ^ 2 + 16 * q * bq q = ((q ^ 2 + 6 * q - 3) / Dq q) ^ 2 := by
  have hD : Dq q ≠ 0 := (Dq_pos q).ne'
  unfold aq bq
  field_simp
  try unfold Dq
  ring

section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem aq_lt_one {q : F} (hq : 0 < q) : aq q < 1 := by
  unfold aq
  rw [div_lt_iff₀ (Dq_pos q)]
  unfold Dq
  nlinarith

theorem bq_lt_one {q : F} (hq : 0 < q) : bq q < 1 := by
  unfold bq
  rw [div_lt_iff₀ (pow_pos (Dq_pos q) 2)]
  unfold Dq
  nlinarith [sq_nonneg (q ^ 2), sq_nonneg q, sq_nonneg (q - 1), mul_pos hq hq]

/-- For `q ≥ 3` and `1 < z < 3/2`, `a_q z + b_q < q z^2`, i.e. `x_q(z) < 1`. -/
theorem aq_mul_add_bq_lt {q z : F} (hq : 3 ≤ q) (hz1 : 1 < z) (hz2 : z < 3 / 2) :
    aq q * z + bq q < q * z ^ 2 := by
  have hqpos : 0 < q := by linarith
  have ha1 := aq_lt_one hqpos
  have hb1 := bq_lt_one hqpos
  have hz0 : 0 < z := by linarith
  have h1 : aq q * z < 3 / 2 := by nlinarith
  have hzsq : 1 < z ^ 2 := by nlinarith
  have h2 : 3 < q * z ^ 2 := by nlinarith
  linarith

/-- **Total positivity of `g_q`** on the real tube interval `1 < z < 3/2`, for `q ≥ 3`
(this covers Case 1, `q > 324`, and Case 2, `q ≥ 7`). -/
theorem gq_pos {q z : F} (hq : 3 ≤ q) (hz1 : 1 < z) (hz2 : z < 3 / 2) : 0 < gq q z := by
  have hqpos : 0 < q := by linarith
  have hlt := aq_mul_add_bq_lt hq hz1 hz2
  have hz2' : 0 < q * z ^ 2 := by positivity
  have hA : aq q * z + bq q - q * z ^ 2 < 0 := by linarith
  have hB : aq q * z + bq q - 4 * q * z ^ 2 < 0 := by nlinarith
  unfold gq
  exact div_pos (mul_pos_of_neg_of_neg hA hB) (by positivity)

/-- `x_q(z) < 1` on the tube interval. -/
theorem xq_lt_one {q z : F} (hq : 3 ≤ q) (hz1 : 1 < z) (hz2 : z < 3 / 2) : xq q z < 1 := by
  have hqpos : 0 < q := by linarith
  unfold xq
  rw [div_lt_iff₀ (by positivity)]
  linarith [aq_mul_add_bq_lt hq hz1 hz2]

end Ordered

end Jaswal

/-! ## 2. Rational four squares and total positivity (tube condition (2)) -/

/-- Lagrange over `ℚ`: every nonnegative rational is a sum of four rational squares
(after clearing a square denominator). -/
theorem rat_sum_four_squares_of_nonneg (q : ℚ) (hq : 0 ≤ q) :
    ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  obtain ⟨a, b, c, d, h⟩ := lagrange_four_squares (q.num.toNat * q.den)
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨a / q.den, b / q.den, c / q.den, d / q.den, ?_⟩
  have hcast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have h' : (q.num : ℚ) * q.den = (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [← hcast]; exact_mod_cast h
  have hqd : q * (q.den : ℚ) ^ 2 = (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [← h', ← Rat.mul_den_eq_num q]; ring
  field_simp
  linear_combination hqd

section TotallyReal

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The real embedding attached to an infinite place of a totally real field. -/
noncomputable def realEmb (v : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal v)

/-- A nonzero sum of four squares of a totally real field is totally positive. -/
theorem realEmb_pos_of_sum_four_squares {x a b c d : K}
    (hx : x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) (hne : x ≠ 0) (v : InfinitePlace K) :
    0 < realEmb v x := by
  have hne' : realEmb v x ≠ 0 := by
    intro h; exact hne ((realEmb v).injective (by rw [h, map_zero]))
  have hnn : 0 ≤ realEmb v x := by
    rw [hx]; simp only [map_add, map_pow]; positivity
  exact lt_of_le_of_ne hnn (Ne.symm hne')

/-- **Strict total positivity of nonzero sums of four squares**, in both forms used in §4:
`x = a²+b²+c²+d² ≠ 0`, or `y (a²+b²+c²+d²) = 1` (which forces the sum to be nonzero). -/
theorem strictly_totally_positive_of_nonzero_sum_four_squares {x : K}
    (h : (∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧ x ≠ 0) ∨
      (∃ a b c d y : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧ y * x = 1)) :
    ∀ v : InfinitePlace K, 0 < realEmb v x := by
  intro v
  rcases h with ⟨a, b, c, d, hx, hne⟩ | ⟨a, b, c, d, y, hx, hy⟩
  · exact realEmb_pos_of_sum_four_squares hx hne v
  · refine realEmb_pos_of_sum_four_squares hx ?_ v
    rintro rfl; simp at hy

/-- Tube condition (2): `ξ - 2Q` is a nonzero sum of four squares in `K`. -/
def FourSquareCondition (Q : ℚ) (ξ : K) : Prop :=
  ∃ a b c d : K, ξ - 2 * (Q : K) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧ ξ - 2 * (Q : K) ≠ 0

/-- Condition (2) forces `ξ > 2Q` at every real embedding. -/
theorem gt_two_Q_of_fourSquareCondition {Q : ℚ} {ξ : K} (h : FourSquareCondition Q ξ)
    (v : InfinitePlace K) : 2 * (Q : ℝ) < realEmb v ξ := by
  obtain ⟨a, b, c, d, hx, hne⟩ := h
  have := realEmb_pos_of_sum_four_squares hx hne v
  simp only [map_sub, map_mul, map_ofNat, map_ratCast] at this
  linarith

omit [NumberField.IsTotallyReal K] in
/-- Conversely, every rational `r > 2Q` satisfies condition (2) with **rational** witnesses. -/
theorem fourSquareCondition_of_rat_gt {Q r : ℚ} (hr : 2 * Q < r) :
    ∃ a b c d : ℚ, ((r : K) - 2 * (Q : K) = (a : K) ^ 2 + (b : K) ^ 2 + (c : K) ^ 2 + (d : K) ^ 2)
      ∧ (r : K) - 2 * (Q : K) ≠ 0 := by
  obtain ⟨a, b, c, d, h⟩ := rat_sum_four_squares_of_nonneg (r - 2 * Q) (by linarith)
  refine ⟨a, b, c, d, ?_, ?_⟩
  · have := congrArg (fun t : ℚ => (t : K)) h
    push_cast at this
    exact this
  · have : ((r - 2 * Q : ℚ) : K) ≠ 0 := by
      rw [Rat.cast_ne_zero]; linarith
    push_cast at this
    exact this

theorem fourSquareCondition_rat {Q r : ℚ} (hr : 2 * Q < r) :
    FourSquareCondition Q (r : K) := by
  obtain ⟨a, b, c, d, h1, h2⟩ := fourSquareCondition_of_rat_gt (K := K) hr
  exact ⟨a, b, c, d, h1, h2⟩

/-- The Möbius coordinate `z = 1 + Q/ξ` lies in `(1, 3/2)` whenever `ξ > 2Q > 0`. -/
theorem mobius_bounds {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {Q ξ : F} (hQ : 0 < Q) (hξ : 2 * Q < ξ) : 1 < 1 + Q / ξ ∧ 1 + Q / ξ < 3 / 2 := by
  have hξ0 : 0 < ξ := by linarith
  have h1 : 0 < Q / ξ := div_pos hQ hξ0
  have h2 : Q / ξ < 1 / 2 := by rw [div_lt_iff₀ hξ0]; linarith
  constructor <;> linarith

/-- **Pullback positivity**: if `ξ` satisfies condition (2) with `Q > 0`, then at every real
place `z = 1 + Q/ξ ∈ (1, 3/2)` and `g_q(z) > 0` (for any `q ≥ 3`). -/
theorem tube_point_totally_positive {Q : ℚ} (hQ : 0 < Q) {q : ℚ} (hq : 3 ≤ q) {ξ : K}
    (h : FourSquareCondition Q ξ) (v : InfinitePlace K) :
    1 < realEmb v (1 + (Q : K) / ξ) ∧ realEmb v (1 + (Q : K) / ξ) < 3 / 2 ∧
      0 < realEmb v (gq (q : K) (1 + (Q : K) / ξ)) := by
  have hgt := gt_two_Q_of_fourSquareCondition h v
  have hb := mobius_bounds (F := ℝ) (Q := (Q : ℝ)) (by exact_mod_cast hQ) hgt
  have hz : realEmb v (1 + (Q : K) / ξ) = 1 + (Q : ℝ) / realEmb v ξ := by
    simp [map_div₀]
  refine ⟨hz ▸ hb.1, hz ▸ hb.2, ?_⟩
  rw [map_gq, hz, map_ratCast]
  exact gq_pos (by exact_mod_cast hq) hb.1 hb.2

end TotallyReal

/-! ## 3. The Möbius height bound `h(ξ) ≤ h(1 + Q/ξ) + log (2Q)` -/

section Height

open Height Real

variable {K : Type*} [Field K] [NumberField K]

private theorem multiset_prod_max_le (n : ℕ) (hn : 1 ≤ n) (x : K)
    (hx : ∀ v : AbsoluteValue K ℝ, v x ≤ n) (s : Multiset (AbsoluteValue K ℝ)) :
    (s.map fun v => max (v x) 1).prod ≤ (n : ℝ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 ≤ (s.map fun v => max (v x) 1).prod :=
      Multiset.prod_nonneg (fun y hy => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hy
        exact le_trans zero_le_one (le_max_right _ _))
    rw [mul_comm ((n : ℝ) ^ _) _]
    exact mul_le_mul (max_le (hx a) hn') ih h0 (by linarith)

/-- `H(n) ≤ n^d` for a positive natural number `n` viewed in `K`. -/
theorem mulHeight₁_natCast_le (n : ℕ) (hn : 1 ≤ n) :
    mulHeight₁ (n : K) ≤ (n : ℝ) ^ Module.finrank ℚ K := by
  rw [Height.mulHeight₁_eq, ← NumberField.totalWeight_eq_finrank]
  have hfin : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), max (v.val (n : K)) 1 = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    apply max_eq_right
    exact (AdmissibleAbsValues.isNonarchimedean v.1 v.2).apply_natCast_le_one
      (by simp) (by simp)
  rw [hfin, mul_one]
  exact multiset_prod_max_le n hn (n : K) (fun v => v.apply_nat_le_self n) _

/-- `h_K(n) ≤ d log n` (unnormalized logarithmic height). -/
theorem logHeight₁_natCast_le (n : ℕ) (hn : 1 ≤ n) :
    logHeight₁ (n : K) ≤ Module.finrank ℚ K * Real.log n := by
  rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
  exact Real.log_le_log (mulHeight₁_pos _) (mulHeight₁_natCast_le n hn)

/-- **Möbius height bound** (proof of Proposition 4.1): for `ξ ≠ 0` and a natural `Q ≥ 1`,
`h(ξ) ≤ h(1 + Q/ξ) + log (2Q)` for the absolute logarithmic Weil height. -/
theorem genuineWeilHeight_mobius_le (Q : ℕ) (hQ : 1 ≤ Q) {ξ : K} (hξ : ξ ≠ 0) :
    genuineWeilHeight K ξ ≤
      genuineWeilHeight K (1 + (Q : K) / ξ) + Real.log (2 * (Q : ℝ)) := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hQK : (Q : K) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hξeq : ξ = (Q : K) * ((1 + (Q : K) / ξ) - 1)⁻¹ := by
    rw [add_sub_cancel_left, inv_div]
    field_simp
  have h1 : logHeight₁ ξ ≤ logHeight₁ (Q : K) + logHeight₁ ((1 + (Q : K) / ξ) - 1) := by
    conv_lhs => rw [hξeq]
    refine le_trans (logHeight₁_mul_le _ _) ?_
    rw [logHeight₁_inv]
  have h2 := logHeight₁_sub_le (1 + (Q : K) / ξ) 1
  rw [logHeight₁_one, add_zero, NumberField.totalWeight_eq_finrank] at h2
  have h3 := logHeight₁_natCast_le (K := K) Q hQ
  have hlog : Real.log (2 * (Q : ℝ)) = Real.log 2 + Real.log Q := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show Q ≠ 0 by omega))]
  unfold genuineWeilHeight
  rw [hlog, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

end Height

/-! ## 4. Genuine additive valuations on `HeightOneSpectrum (𝓞 K)` -/

section Valuation

variable (K : Type*) [Field K] [NumberField K]

/-- The finite places of `K`. -/
abbrev Place := HeightOneSpectrum (𝓞 K)

open Classical in
/-- The normalized additive valuation `v_w(x) ∈ ℤ` (with the convention `v_w(0) = 0`),
extracted from Mathlib's multiplicative `w.valuation K` exactly as in
`genuineOddContactNorm`. -/
noncomputable def vw (w : Place K) (x : K) : ℤ :=
  if hx : x = 0 then 0
  else -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hx)))

/-- The absolute norm `N w` of a finite place, as a real number. -/
noncomputable def normW (w : Place K) : ℝ := (Ideal.absNorm w.asIdeal : ℝ)

variable {K}

theorem one_le_normW (w : Place K) : 1 ≤ normW K w := by
  unfold normW
  have : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

@[simp] theorem vw_zero (w : Place K) : vw K w 0 = 0 := by simp [vw]

theorem valuation_eq_vw (w : Place K) {x : K} (hx : x ≠ 0) :
    w.valuation K x = (Multiplicative.ofAdd (-(vw K w x)) : Multiplicative ℤ) := by
  classical
  simp [vw, hx]

theorem vw_mul (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vw K w (x * y) = vw K w x + vw K w y := by
  have h := map_mul (w.valuation K) x y
  rw [valuation_eq_vw w (mul_ne_zero hx hy), valuation_eq_vw w hx, valuation_eq_vw w hy,
    ← WithZero.coe_mul] at h
  have h' := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  simp only [toAdd_ofAdd, toAdd_mul] at h'
  omega

theorem vw_one (w : Place K) : vw K w 1 = 0 := by
  simpa using vw_mul w (one_ne_zero : (1 : K) ≠ 0) one_ne_zero

theorem vw_div (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vw K w (x / y) = vw K w x - vw K w y := by
  have h := vw_mul w (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

theorem vw_inv (w : Place K) {x : K} (hx : x ≠ 0) : vw K w x⁻¹ = -vw K w x := by
  have h := vw_div w (one_ne_zero : (1 : K) ≠ 0) hx
  rw [one_div, vw_one] at h
  omega

theorem vw_sub_of_lt (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : vw K w x < vw K w y) : vw K w (x - y) = vw K w x := by
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hlt)
  have hvlt : w.valuation K y < w.valuation K x := by
    rw [valuation_eq_vw w hy, valuation_eq_vw w hx, WithZero.coe_lt_coe,
      Multiplicative.ofAdd_lt]
    omega
  have h := (w.valuation K).map_sub_eq_of_lt_left hvlt
  rw [valuation_eq_vw w hxy, valuation_eq_vw w hx] at h
  have h' := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
  simp only [toAdd_ofAdd] at h'
  omega

theorem vw_sub_of_gt (w : Place K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : vw K w y < vw K w x) : vw K w (x - y) = vw K w y := by
  have h := vw_sub_of_lt w hy hx hlt
  rw [← neg_sub, show -(x - y) = (-1 : K) * (x - y) by ring,
    vw_mul w (by norm_num) (sub_ne_zero.mpr (fun he => by simp [he] at hlt))] at h
  have h1 : vw K w (-1 : K) = 0 := by
    have := vw_mul w (show (-1 : K) ≠ 0 by norm_num) (show (-1 : K) ≠ 0 by norm_num)
    norm_num [vw_one] at this
    omega
  omega

theorem vw_prod {ι : Type*} (w : Place K) (s : Finset ι) (f : ι → K)
    (hne : ∀ i ∈ s, f i ≠ 0) : vw K w (∏ i ∈ s, f i) = ∑ i ∈ s, vw K w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vw_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      vw_mul w (hne a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- Integral elements have nonnegative valuation. -/
theorem vw_nonneg_of_integral (w : Place K) (r : 𝓞 K) : 0 ≤ vw K w (algebraMap (𝓞 K) K r) := by
  by_cases hr : (algebraMap (𝓞 K) K r) = 0
  · simp [hr]
  have h := w.valuation_le_one (K := K) r
  rw [valuation_eq_vw w hr, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_le] at h
  omega

/-- Elements of `w.asIdeal` have valuation at least one. -/
theorem one_le_vw_of_mem (w : Place K) {r : 𝓞 K} (hr0 : r ≠ 0) (hr : r ∈ w.asIdeal) :
    1 ≤ vw K w (algebraMap (𝓞 K) K r) := by
  have hr' : algebraMap (𝓞 K) K r ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
  have h := (w.valuation_lt_one_iff_mem (K := K) r).mpr hr
  rw [valuation_eq_vw w hr', ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_lt] at h
  omega

/-- Elements outside `w.asIdeal` have valuation zero. -/
theorem vw_eq_zero_of_not_mem (w : Place K) {r : 𝓞 K} (hr : r ∉ w.asIdeal) :
    vw K w (algebraMap (𝓞 K) K r) = 0 := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ w.asIdeal.zero_mem)
  have hle := vw_nonneg_of_integral w r
  have hr' : algebraMap (𝓞 K) K r ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
  have h : ¬ w.valuation K (algebraMap (𝓞 K) K r) < 1 :=
    fun h => hr ((w.valuation_lt_one_iff_mem (K := K) r).mp h)
  rw [valuation_eq_vw w hr', ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero,
    Multiplicative.ofAdd_lt] at h
  omega

/-- Places with positive valuation of a nonzero element form a finite set. -/
theorem finite_setOf_vw_pos {x : K} (hx : x ≠ 0) : {w : Place K | 0 < vw K w x}.Finite := by
  apply (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹).subset
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  change 1 < w.valuation K x⁻¹
  rw [map_inv₀, valuation_eq_vw w hx, ← WithZero.coe_inv, ← WithZero.coe_one,
    WithZero.coe_lt_coe, ← ofAdd_neg, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  omega

/-- Places with nonzero valuation of a nonzero element form a finite set. -/
theorem finite_setOf_vw_ne_zero {x : K} (hx : x ≠ 0) : {w : Place K | vw K w x ≠ 0}.Finite := by
  apply ((finite_setOf_vw_pos hx).union (finite_setOf_vw_pos (inv_ne_zero hx))).subset
  intro w hw
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
  rw [vw_inv w hx]
  omega

end Valuation

/-! ## 5. Odd-contact transfer along `z = 1 + Q/ξ` (proof of Proposition 4.1) -/

section Contact

variable {K : Type*} [Field K] [NumberField K]

/-- Positive odd contact of `z` at `w` with `∞` or with one of the finite contacts `γ ∈ C`. -/
def SourceOddContact (C : Finset ℚ) (w : Place K) (z : K) : Prop :=
  (0 < vw K w z⁻¹ ∧ Odd (vw K w z⁻¹)) ∨
  ∃ γ ∈ C, 0 < vw K w (z - (γ : K)) ∧ Odd (vw K w (z - (γ : K)))

open Classical in
/-- Jaswal's odd-contact norm `N_Σ(z) = ∏_{w ∉ Σ, z has positive odd contact at w} N w`. -/
noncomputable def sourceOddContactNorm (Sig : Finset (Place K)) (C : Finset ℚ) (z : K) : ℝ :=
  ∏ᶠ w : Place K, if w ∉ Sig ∧ SourceOddContact C w z then normW K w else 1

/-- A finite place is *good* for `(Q, C)` if `Q`, all `1 - γ`, and all pairwise differences of
pullback roots are `w`-units. -/
def GoodPlace (Q : ℚ) (C : Finset ℚ) (w : Place K) : Prop :=
  vw K w (Q : K) = 0 ∧ (∀ γ ∈ C, γ ≠ 1 ∧ vw K w (1 - (γ : K)) = 0) ∧
    ∀ θ ∈ pullbackRoots Q C, ∀ a ∈ pullbackRoots Q C, a ≠ θ → vw K w ((a : K) - (θ : K)) = 0

/-- The explicit finite exceptional set: only finitely many places are not good. -/
theorem finite_not_goodPlace (Q : ℚ) (hQ : Q ≠ 0) (C : Finset ℚ) (hC : ∀ γ ∈ C, γ ≠ 1) :
    {w : Place K | ¬ GoodPlace Q C w}.Finite := by
  classical
  have hQK : (Q : K) ≠ 0 := by exact_mod_cast hQ
  let R := pullbackRoots Q C
  have h1 := finite_setOf_vw_ne_zero (K := K) hQK
  have h2 : (⋃ γ ∈ C, {w : Place K | vw K w (1 - (γ : K)) ≠ 0}).Finite :=
    Set.Finite.biUnion C.finite_toSet fun γ hγ =>
      finite_setOf_vw_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (hC γ hγ).symm))
  have h3 : (⋃ θ ∈ R, ⋃ a ∈ R.filter (· ≠ θ),
      {w : Place K | vw K w ((a : K) - (θ : K)) ≠ 0}).Finite :=
    Set.Finite.biUnion R.finite_toSet fun θ _ =>
      Set.Finite.biUnion (R.filter (· ≠ θ)).finite_toSet fun a ha =>
        finite_setOf_vw_ne_zero (sub_ne_zero.mpr (by
          have := (Finset.mem_filter.mp ha).2; exact_mod_cast this))
  apply ((h1.union h2).union h3).subset
  intro w hw
  simp only [Set.mem_ofPred_eq, GoodPlace, not_and_or, not_forall] at hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
    exists_prop]
  rcases hw with h | h | h
  · exact Or.inl (Or.inl h)
  · obtain ⟨γ, hγ, h⟩ := h
    rcases h with h | h
    · exact absurd (hC γ hγ) h
    · exact Or.inl (Or.inr ⟨γ, hγ, h⟩)
  · obtain ⟨θ, hθ, a, ha, hne, h⟩ := h
    exact Or.inr ⟨θ, hθ, a, ⟨ha, hne⟩, h⟩

/-- There is a finite exceptional set `S ⊇ Σ` outside which every place is good. -/
theorem exists_good_exceptional_set (Sig : Finset (Place K)) (Q : ℚ) (hQ : Q ≠ 0)
    (C : Finset ℚ) (hC : ∀ γ ∈ C, γ ≠ 1) :
    ∃ S : Finset (Place K), Sig ⊆ S ∧ ∀ w, w ∉ S → GoodPlace Q C w := by
  classical
  refine ⟨Sig ∪ (finite_not_goodPlace (K := K) Q hQ C hC).toFinset, Finset.subset_union_left,
    fun w hw => ?_⟩
  by_contra h
  exact hw (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))

/-- At a good place, a positive contact contributes exactly its own order to `G(ξ)`. -/
theorem vw_pullbackPoly_at_root (w : Place K) (Q : ℚ) (C : Finset ℚ) {ξ : K} {θ : ℚ}
    (hθ : θ ∈ pullbackRoots Q C)
    (hsep : ∀ a ∈ pullbackRoots Q C, a ≠ θ → vw K w ((a : K) - (θ : K)) = 0)
    (hpos : 0 < vw K w (ξ - (θ : K))) :
    vw K w (Polynomial.aeval ξ (pullbackPoly Q C)) = vw K w (ξ - (θ : K)) := by
  classical
  have hξ : ξ - (θ : K) ≠ 0 := by
    intro he; rw [he, vw_zero] at hpos; omega
  have hne (a : ℚ) (ha : a ∈ pullbackRoots Q C) : ξ - (a : K) ≠ 0 := by
    by_cases h : a = θ
    · simpa [h] using hξ
    · intro he
      rw [sub_eq_zero.mp he, hsep a ha h] at hpos
      omega
  rw [eval_pullbackPoly, vw_prod w _ _ hne]
  apply Finset.sum_eq_single_of_mem θ hθ
  intro a ha h
  have hd : (a : K) - (θ : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hdiff := vw_sub_of_gt w hξ hd (by rw [hsep a ha h]; omega)
  rwa [sub_sub_sub_cancel_right, hsep a ha h] at hdiff

/-- **Pointwise odd-contact transfer.** At a good place `w`, if `z = 1 + Q/ξ` has positive
odd contact at `w`, then `v_w(G(ξ))` is positive and odd. -/
theorem source_odd_implies_pullback_odd (w : Place K) (Q : ℚ) (C : Finset ℚ) {ξ : K}
    (hξ : ξ ≠ 0) (hq : Q ≠ 0) (hgood : GoodPlace Q C w)
    (hsrc : SourceOddContact C w (sourceCoordinate (Q : K) ξ)) :
    0 < vw K w (Polynomial.aeval ξ (pullbackPoly Q C)) ∧
      Odd (vw K w (Polynomial.aeval ξ (pullbackPoly Q C))) := by
  obtain ⟨hqv, hgd, hsep⟩ := hgood
  set z := sourceCoordinate (Q : K) ξ with hzdef
  have hQ : (Q : K) ≠ 0 := by exact_mod_cast hq
  have hz1 : z - 1 = (Q : K) / ξ := by simp [hzdef, sourceCoordinate]
  have hv : vw K w (z - 1) = -vw K w ξ := by
    rw [hz1, vw_div w hQ hξ, hqv]; ring
  rcases hsrc with ⟨hp, ho⟩ | ⟨γ, hγ, hp, ho⟩
  · have hz : z ≠ 0 := by intro he; simp [he] at hp
    rw [vw_inv w hz] at hp ho
    have hw := vw_sub_of_lt w hz one_ne_zero (by rw [vw_one]; omega)
    have heq : vw K w ξ = -vw K w z := by omega
    have ht : (0 : ℚ) ∈ pullbackRoots Q C := by simp [pullbackRoots]
    have hr := vw_pullbackPoly_at_root w Q C (ξ := ξ) ht (hsep 0 ht)
      (by simp only [Rat.cast_zero, sub_zero]; omega)
    simp only [Rat.cast_zero, sub_zero] at hr
    rw [hr, heq]
    exact ⟨hp, by simpa using ho⟩
  · obtain ⟨hγ1, hγu⟩ := hgd γ hγ
    have hsub : z - (γ : K) ≠ 0 := by intro he; rw [he, vw_zero] at hp; omega
    have hunit : (1 : K) - (γ : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hγ1)
    have hz1' := vw_sub_of_gt w hsub hunit (by omega)
    rw [sub_sub_sub_cancel_right, hγu] at hz1'
    have hξ0 : vw K w ξ = 0 := by omega
    have hroot : ξ - (contactRoot Q γ : K) ≠ 0 := by
      intro he
      apply hsub
      simp [hzdef, sourceCoordinate_sub_contact Q γ ξ hξ hγ1, he]
    have hγ' : (1 : K) - (γ : K) ≠ 0 := hunit
    have heq : vw K w (z - (γ : K)) = vw K w (ξ - (contactRoot Q γ : K)) := by
      rw [hzdef, sourceCoordinate_sub_contact Q γ ξ hξ hγ1,
        vw_div w (mul_ne_zero hγ' hroot) hξ, vw_mul w hγ' hroot, hγu, hξ0]
      ring
    have ht : contactRoot Q γ ∈ pullbackRoots Q C := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ hγ
    rw [vw_pullbackPoly_at_root w Q C ht (hsep _ ht) (by omega), ← heq]
    exact ⟨hp, ho⟩

open Classical in
/-- `genuineOddContactNorm` unfolded through the additive valuation `vw`. -/
theorem genuineOddContactNorm_eq (S : Finset (Place K)) {y : K} (hy : y ≠ 0) :
    genuineOddContactNorm K S y =
      ∏ᶠ w : Place K, if w ∉ S ∧ 0 < vw K w y ∧ Odd (vw K w y) then normW K w else 1 := by
  classical
  unfold genuineOddContactNorm
  simp only [hy, vw, normW, dite_false]

private theorem one_le_finprod_real {α : Type*} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) :
    1 ≤ ∏ᶠ a, f a := by
  classical
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp)]
    calc (1 : ℝ) = ∏ _a ∈ hf.toFinset, (1 : ℝ) := by simp
      _ ≤ ∏ a ∈ hf.toFinset, f a :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun a _ => h a)
  · rw [finprod_of_infinite_mulSupport hf]

theorem one_le_genuineOddContactNorm (S : Finset (Place K)) (y : K) :
    1 ≤ genuineOddContactNorm K S y := by
  classical
  by_cases hy : y = 0
  · simp [genuineOddContactNorm, hy]
  rw [genuineOddContactNorm_eq S hy]
  exact one_le_finprod_real _ fun w => by
    split_ifs
    · exact one_le_normW w
    · exact le_rfl

open Classical in
/-- **Odd-contact radical bound** `N_Σ(z) ≤ c_S · M(ξ)` (proof of Proposition 4.1), with
`c_S = ∏_{w ∈ S \ Σ} N w` and `M(ξ) = genuineOddContactNorm K S (G(ξ))`, for every finite
set `S` outside which all places are good. -/
theorem sourceOddContactNorm_le (S Sig : Finset (Place K)) (Q : ℚ) (C : Finset ℚ) {ξ : K}
    (hξ : ξ ≠ 0) (hq : Q ≠ 0) (hG : Polynomial.aeval ξ (pullbackPoly Q C) ≠ 0)
    (hgood : ∀ w, w ∉ S → GoodPlace Q C w) :
    sourceOddContactNorm Sig C (sourceCoordinate (Q : K) ξ) ≤
      (∏ w ∈ S \ Sig, normW K w) *
        genuineOddContactNorm K S (Polynomial.aeval ξ (pullbackPoly Q C)) := by
  classical
  set y := Polynomial.aeval ξ (pullbackPoly Q C)
  set z := sourceCoordinate (Q : K) ξ
  let f : Place K → ℝ := fun w => if w ∉ Sig ∧ SourceOddContact C w z then normW K w else 1
  let m : Place K → ℝ := fun w => if w ∉ S ∧ 0 < vw K w y ∧ Odd (vw K w y) then normW K w else 1
  let c : Place K → ℝ := fun w => if w ∈ S \ Sig then normW K w else 1
  have hm1 : ∀ w, 1 ≤ m w := fun w => by
    simp only [m]; split_ifs
    · exact one_le_normW w
    · exact le_rfl
  have hc1 : ∀ w, 1 ≤ c w := fun w => by
    simp only [c]; split_ifs
    · exact one_le_normW w
    · exact le_rfl
  have hM : genuineOddContactNorm K S y = ∏ᶠ w, m w := genuineOddContactNorm_eq S hG
  have hcS : ∏ w ∈ S \ Sig, normW K w = ∏ w ∈ S \ Sig, c w :=
    Finset.prod_congr rfl fun w hw => by simp only [c]; rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
  have hpt : ∀ w, f w ≤ c w * m w := by
    intro w
    simp only [f]
    split_ifs with hfw
    · by_cases hS : w ∈ S
      · have : c w = normW K w := by simp [c, hS, hfw.1]
        rw [this]
        nlinarith [hm1 w, one_le_normW w]
      · have hodd := source_odd_implies_pullback_odd w Q C hξ hq (hgood w hS) hfw.2
        have : m w = normW K w := by simp only [m]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hS, hodd.1, hodd.2⟩)]
        rw [this]
        nlinarith [hc1 w, one_le_normW w]
    · nlinarith [hc1 w, hm1 w]
  have hmfin : (Function.mulSupport m).Finite := by
    apply (finite_setOf_vw_pos hG).subset
    intro w hw
    simp only [Function.mem_mulSupport, m] at hw
    simp only [Set.mem_ofPred_eq]
    by_contra hcon
    exact hw (ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcon h.2.1)))
  have hcfin : Function.mulSupport c ⊆ ((S \ Sig : Finset (Place K)) : Set (Place K)) := by
    intro w hw
    simp only [Function.mem_mulSupport, c] at hw
    by_contra hcon
    exact hw (ite_eq_right_of_eq_false _ _ (eq_false hcon))
  rw [hM, hcS]
  by_cases hf : (Function.mulSupport f).Finite
  · set T : Finset (Place K) := hf.toFinset ∪ hmfin.toFinset ∪ (S \ Sig) with hT
    have hfT : Function.mulSupport f ⊆ (T : Set (Place K)) := by
      intro w hw; simp [hT, hw]
    have hmT : Function.mulSupport m ⊆ (T : Set (Place K)) := by
      intro w hw; simp [hT, hw]
    have hcT : Function.mulSupport c ⊆ (T : Set (Place K)) := by
      intro w hw; have := hcfin hw; simp only [Finset.coe_sdiff] at this
      simp only [hT, Finset.coe_union, Finset.coe_sdiff]
      exact Or.inr this
    have hcprod : ∏ w ∈ S \ Sig, c w = ∏ w ∈ T, c w := by
      rw [← finprod_eq_prod_of_mulSupport_subset c hcfin,
        finprod_eq_prod_of_mulSupport_subset c hcT]
    change ∏ᶠ w, f w ≤ _
    rw [finprod_eq_prod_of_mulSupport_subset f hfT, finprod_eq_prod_of_mulSupport_subset m hmT,
      hcprod, ← Finset.prod_mul_distrib]
    have hf0 : ∀ w, 0 ≤ f w := fun w => by
      simp only [f]
      split_ifs
      · linarith [one_le_normW w]
      · exact zero_le_one
    exact Finset.prod_le_prod₀ (fun w _ => hf0 w) (fun w _ => hpt w)
  · change ∏ᶠ w, f w ≤ _
    rw [finprod_of_infinite_mulSupport hf]
    have h1 : 1 ≤ ∏ w ∈ S \ Sig, c w := by
      calc (1 : ℝ) = ∏ _w ∈ S \ Sig, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => hc1 w)
    have h2 : 1 ≤ ∏ᶠ w, m w := one_le_finprod_real m hm1
    nlinarith

end Contact

/-! ## 6. Tube conditions (1) and `G(ξ) ≠ 0`; rational completeness -/

section TubeConditions

variable {K : Type*} [Field K] [NumberField K]

/-- At a place `w` with `v_w(Q) ≥ 1` (e.g. `w ∣ q`), condition (1) `v_w(1/ξ) ≥ 0` gives
`v_w(z - 1) = v_w(Q/ξ) ≥ 1`. -/
theorem one_le_vw_z_sub_one (w : Place K) {Q : K} {ξ : K} (hQ : Q ≠ 0) (hξ : ξ ≠ 0)
    (hQw : 1 ≤ vw K w Q) (hint : 0 ≤ vw K w ξ⁻¹) :
    1 ≤ vw K w ((1 + Q / ξ) - 1) := by
  rw [add_sub_cancel_left, div_eq_mul_inv, vw_mul w hQ (inv_ne_zero hξ)]
  omega

/-- A rational prime `p` lying in `w` has `v_w(p) ≥ 1`. -/
theorem one_le_vw_natCast_of_mem (w : Place K) {p : ℕ} (hp : p ≠ 0)
    (hw : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal) : 1 ≤ vw K w (p : K) := by
  have h0 : ((p : ℤ) : 𝓞 K) ≠ 0 := by exact_mod_cast hp
  have := one_le_vw_of_mem w h0 hw
  simpa using this

/-- If an integer `d` is coprime to a rational prime `p ∈ w`, then `d` is a `w`-unit. -/
theorem vw_intCast_eq_zero_of_coprime (w : Place K) {p d : ℤ} (hcop : IsCoprime p d)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) : vw K w (d : K) = 0 := by
  have hd : (d : 𝓞 K) ∉ w.asIdeal := by
    intro hd
    obtain ⟨a, b, hab⟩ := hcop
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : ((a * p + b * d : ℤ) : 𝓞 K) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hd)
    simpa [hab] using this
  have := vw_eq_zero_of_not_mem w hd
  simpa using this

/-- **Rational integrality for condition (1).** If `w` lies above the rational prime `p` and
`p ∤ den(r)`, then `v_w(r) ≥ 0`; i.e. `r ∈ ℤ_(p)` is integral at every place above `p`. -/
theorem vw_ratCast_nonneg (w : Place K) {p : ℕ} (hp : p.Prime)
    (hw : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal) {r : ℚ} (hr : ¬ p ∣ r.den) : 0 ≤ vw K w (r : K) := by
  by_cases hr0 : r = 0
  · simp [hr0]
  have hnum : (r.num : K) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hr0
  have hden : ((r.den : ℤ) : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hrK : (r : K) = (r.num : K) / ((r.den : ℤ) : K) := by
    rw [← Rat.num_div_den r]; push_cast; rw [Rat.num_div_den]
  have hcop : IsCoprime (p : ℤ) (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime p r.den := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hr)).symm
    simpa [Int.gcd_natCast_natCast] using this
  rw [hrK, vw_div w hnum hden, vw_intCast_eq_zero_of_coprime w hcop hw, sub_zero]
  have := vw_nonneg_of_integral w (r.num : 𝓞 K)
  simpa using this

/-- If a rational prime `p ∈ w` divides `Q ≥ 1`, then `v_w(Q) ≥ 1` (Case 1: `p = q = Q`;
Case 2: `p ∈ {q, q'}`, `Q = qq'`). -/
theorem one_le_vw_natCast_of_dvd (w : Place K) {p Q : ℕ} (hQ : Q ≠ 0) (hpQ : p ∣ Q)
    (hw : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal) : 1 ≤ vw K w (Q : K) := by
  obtain ⟨m, rfl⟩ := hpQ
  apply one_le_vw_natCast_of_mem w hQ
  have : (((p * m : ℕ) : ℤ) : 𝓞 K) = ((p : ℤ) : 𝓞 K) * ((m : ℤ) : 𝓞 K) := by push_cast; ring
  rw [this]
  exact w.asIdeal.mul_mem_right _ hw

/-- **Tube valuation at ramified places.** If `w` lies above a prime `p ∣ Q` and condition (1)
holds at `w`, then `v_w(z - 1) ≥ 1` for `z = 1 + Q/ξ`. -/
theorem tube_one_le_vw_z_sub_one (w : Place K) {p Q : ℕ} (hQ : Q ≠ 0) (hpQ : p ∣ Q)
    (hw : ((p : ℤ) : 𝓞 K) ∈ w.asIdeal) {ξ : K} (hξ : ξ ≠ 0) (hint : 0 ≤ vw K w ξ⁻¹) :
    1 ≤ vw K w ((1 + (Q : K) / ξ) - 1) :=
  one_le_vw_z_sub_one w (by exact_mod_cast hQ) hξ (one_le_vw_natCast_of_dvd w hQ hpQ hw) hint

/-- All pullback roots are `≤ 0` when every finite contact satisfies `γ < 1` and `Q > 0`. -/
theorem pullbackRoots_nonpos {Q : ℚ} (hQ : 0 < Q) {C : Finset ℚ} (hC : ∀ γ ∈ C, γ < 1) :
    ∀ θ ∈ pullbackRoots Q C, θ ≤ 0 := by
  intro θ hθ
  simp only [pullbackRoots, Finset.mem_insert, Finset.mem_image] at hθ
  rcases hθ with rfl | rfl | ⟨γ, hγ, rfl⟩
  · exact le_rfl
  · norm_num
  · unfold contactRoot
    exact div_nonpos_of_nonneg_of_nonpos hQ.le (by linarith [hC γ hγ])

/-- For rational `r > 0` the contact polynomial does not vanish: `G(r) ≠ 0`. -/
theorem pullbackPoly_eval_ne_zero {Q : ℚ} (hQ : 0 < Q) {C : Finset ℚ} (hC : ∀ γ ∈ C, γ < 1)
    {r : ℚ} (hr : 0 < r) : Polynomial.aeval (r : K) (pullbackPoly Q C) ≠ 0 := by
  rw [eval_pullbackPoly, Finset.prod_ne_zero_iff]
  intro θ hθ
  have := pullbackRoots_nonpos hQ hC θ hθ
  rw [sub_ne_zero]
  intro h
  have : r = θ := by exact_mod_cast h
  linarith

/-- The genuine tube predicate `Tube(ξ)` (§4.3): condition (1) at the finite set `R` of common
ramified places, condition (2), and `G(ξ) ≠ 0`. -/
def Tube (R : Finset (Place K)) (Q : ℚ) (C : Finset ℚ) (ξ : K) : Prop :=
  (∀ w ∈ R, 0 ≤ vw K w ξ⁻¹) ∧
  (∃ a b c d : K, ξ - 2 * (Q : K) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧ ξ - 2 * (Q : K) ≠ 0) ∧
  Polynomial.aeval ξ (pullbackPoly Q C) ≠ 0

/-- **Rational completeness of the tube.** Let every place of `R` lie above one of the rational
primes in `P`. Every rational `r > 2Q` with `1/r ∈ ℤ_(p)` for all `p ∈ P` lies in `Tube`, with
rational four-square witnesses. -/
theorem tube_contains_rat (R : Finset (Place K)) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hR : ∀ w ∈ R, ∃ p ∈ P, ((p : ℤ) : 𝓞 K) ∈ w.asIdeal)
    {Q : ℚ} (hQ : 0 < Q) {C : Finset ℚ} (hC : ∀ γ ∈ C, γ < 1)
    {r : ℚ} (hr : 2 * Q < r) (hint : ∀ p ∈ P, ¬ p ∣ (r⁻¹).den) :
    Tube R Q C (r : K) := by
  refine ⟨fun w hw => ?_, ?_, pullbackPoly_eval_ne_zero hQ hC (by linarith)⟩
  · obtain ⟨p, hpP, hpw⟩ := hR w hw
    have := vw_ratCast_nonneg (K := K) w (hP p hpP) hpw (hint p hpP)
    simpa using this
  · obtain ⟨a, b, c, d, h1, h2⟩ := fourSquareCondition_of_rat_gt (K := K) hr
    exact ⟨a, b, c, d, h1, h2⟩

end TubeConditions

/-! ## 7. Quaternion ramification arithmetic (§§4.1–4.2) -/

section Quaternion

/-- **Real splitting criterion.** The real quaternion algebra `(a, b)_ℝ` splits, i.e. its
norm form `a x² + b y² = 1` has a real solution, iff `a > 0 ∨ b > 0`. -/
theorem real_quaternion_split_iff (a b : ℝ) :
    (∃ x y : ℝ, a * x ^ 2 + b * y ^ 2 = 1) ↔ (0 < a ∨ 0 < b) := by
  constructor
  · rintro ⟨x, y, h⟩
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hcon.1 (neg_nonpos.mpr (sq_nonneg x)),
      sq_nonneg x, sq_nonneg y, mul_nonpos_of_nonpos_of_nonneg hcon.1 (sq_nonneg x),
      mul_nonpos_of_nonpos_of_nonneg hcon.2 (sq_nonneg y)]
  · rintro (ha | hb)
    · refine ⟨1 / Real.sqrt a, 0, ?_⟩
      rw [div_pow, Real.sq_sqrt ha.le]; field_simp; ring
    · refine ⟨0, 1 / Real.sqrt b, ?_⟩
      rw [div_pow, Real.sq_sqrt hb.le]; field_simp; ring

/-- `(-1, b)` splits at every real place of a totally real field when `b > 0` is rational. -/
theorem quaternion_split_at_real_places {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {b : ℚ} (hb : 0 < b) (v : InfinitePlace K) :
    (0 < (-1 : ℝ) ∨ 0 < realEmb v (b : K)) ∧
      ∃ x y : ℝ, (-1) * x ^ 2 + realEmb v (b : K) * y ^ 2 = 1 := by
  have : 0 < realEmb v (b : K) := by rw [map_ratCast]; exact_mod_cast hb
  exact ⟨Or.inr this, (real_quaternion_split_iff _ _).mpr (Or.inr this)⟩

/-- For an odd prime `p ≡ 3 (mod 4)`, `-1` is a nonsquare mod `p`, so `(-1, b)_p = -1`
whenever `v_p(b) = 1`: `(-1, b)` is ramified at `p`. -/
theorem neg_one_nonsquare_of_three_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]; omega

/-- For an odd `b ≡ 1 (mod 4)`, the 2-adic exponent `ε(-1) ε(b) = ((-1-1)/2)((b-1)/2)` of the
Hilbert symbol `(-1, b)_2` is even, so `(-1, b)` splits at `2`. -/
theorem two_adic_exponent_even {b : ℤ} (hb : b % 4 = 1) : Even ((-1 - 1) / 2 * ((b - 1) / 2)) := by
  have : (-1 - 1 : ℤ) / 2 = -1 := by norm_num
  rw [this, Int.even_iff]
  omega

/-- **Case 1 arithmetic.** For `q > 324`, `q ≡ 7 (mod 12)`: `q ∉ {2, 3, 11}`,
`3q ≡ 11q ≡ 1 (mod 4)` (both algebras split at 2), and `3, 11, q ≡ 3 (mod 4)` (each is a
genuine ramified prime of `(-1,3q)` resp. `(-1,11q)`). -/
theorem case1_arith {q : ℕ} (hq : 324 < q) (hq12 : q % 12 = 7) :
    q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 11 ∧ (3 * q) % 4 = 1 ∧ (11 * q) % 4 = 1 ∧
      q % 4 = 3 ∧ 3 % 4 = 3 ∧ 11 % 4 = 3 := by
  omega

/-- Case 1: the ramification sets `{3, q}` and `{11, q}` over `ℚ` meet exactly in `{q}`. -/
theorem case1_common_ramification {q : ℕ} (hq : 324 < q) :
    ({3, q} : Finset ℕ) ∩ ({11, q} : Finset ℕ) = {q} := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Case 1: genuine ramification of `(-1,3q)` at `3` and `q`, of `(-1,11q)` at `11` and `q`. -/
theorem case1_ramified_primes {q : ℕ} [Fact q.Prime] (hq12 : q % 12 = 7) :
    ¬ IsSquare (-1 : ZMod 3) ∧ ¬ IsSquare (-1 : ZMod 11) ∧ ¬ IsSquare (-1 : ZMod q) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact ⟨neg_one_nonsquare_of_three_mod_four 3 (by norm_num),
    neg_one_nonsquare_of_three_mod_four 11 (by norm_num),
    neg_one_nonsquare_of_three_mod_four q (by omega)⟩

/-- **Case 2 arithmetic.** For `q ≡ q' ≡ 11 (mod 12)`, `q ≠ q'`: `q ≡ q' ≡ 3 (mod 4)`,
`Q = qq' ≡ 1 (mod 4)` (so `(-1,Q)` splits at 2), and `2 ∤ Q`. -/
theorem case2_arith {q q' : ℕ} (hq : q % 12 = 11) (hq' : q' % 12 = 11) :
    q % 4 = 3 ∧ q' % 4 = 3 ∧ (q * q') % 4 = 1 ∧ (q * q') % 2 = 1 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.mul_mod]; have h1 : q % 4 = 3 := by omega
    have h2 : q' % 4 = 3 := by omega
    rw [h1, h2]
  · rw [Nat.mul_mod]; have h1 : q % 2 = 1 := by omega
    have h2 : q' % 2 = 1 := by omega
    rw [h1, h2]

/-- Case 2: `(-1, qq')` is genuinely ramified at both `q` and `q'`. -/
theorem case2_ramified_primes {q q' : ℕ} [Fact q.Prime] [Fact q'.Prime]
    (hq : q % 12 = 11) (hq' : q' % 12 = 11) :
    ¬ IsSquare (-1 : ZMod q) ∧ ¬ IsSquare (-1 : ZMod q') :=
  ⟨neg_one_nonsquare_of_three_mod_four q (by omega),
    neg_one_nonsquare_of_three_mod_four q' (by omega)⟩

/-- **Base change of ramification sets.** If a finite place `w` (over the rational prime
`p w`, with local degree `deg w`) of a quaternion algebra's base change is ramified iff
`p w ∈ R` and `deg w` is odd, then the common ramification of two such algebras with
rational ramification sets `R₁, R₂` is `{w | p w ∈ R₁ ∩ R₂ ∧ Odd (deg w)}`. -/
theorem common_ramification_baseChange {ι : Type*} (p deg : ι → ℕ) (R₁ R₂ : Finset ℕ)
    (Ram₁ Ram₂ : ι → Prop) (h₁ : ∀ w, Ram₁ w ↔ p w ∈ R₁ ∧ Odd (deg w))
    (h₂ : ∀ w, Ram₂ w ↔ p w ∈ R₂ ∧ Odd (deg w)) (w : ι) :
    (Ram₁ w ∧ Ram₂ w) ↔ p w ∈ R₁ ∩ R₂ ∧ Odd (deg w) := by
  rw [h₁, h₂, Finset.mem_inter]; tauto

/-- Case 1: the common finite ramification of `(-1,3q)_K` and `(-1,11q)_K` is exactly the
set of places above `q` of odd local degree; it contains every degree-one place above `q`. -/
theorem case1_common_ramification_baseChange {ι : Type*} (p deg : ι → ℕ) {q : ℕ}
    (hq : 324 < q) (Ram₁ Ram₂ : ι → Prop)
    (h₁ : ∀ w, Ram₁ w ↔ p w ∈ ({3, q} : Finset ℕ) ∧ Odd (deg w))
    (h₂ : ∀ w, Ram₂ w ↔ p w ∈ ({11, q} : Finset ℕ) ∧ Odd (deg w)) :
    (∀ w, (Ram₁ w ∧ Ram₂ w) ↔ p w = q ∧ Odd (deg w)) ∧
      ∀ w, p w = q → deg w = 1 → Ram₁ w ∧ Ram₂ w := by
  have key : ∀ w, (Ram₁ w ∧ Ram₂ w) ↔ p w = q ∧ Odd (deg w) := fun w => by
    rw [common_ramification_baseChange p deg _ _ Ram₁ Ram₂ h₁ h₂ w,
      case1_common_ramification hq, Finset.mem_singleton]
  refine ⟨key, fun w hp hd => (key w).mpr ⟨hp, by rw [hd]; decide⟩⟩

/-- Case 2: if `q, q'` split completely (every place above them has local degree one), then
the finite ramification of `(-1, qq')_K` is the union of the two full fibres. -/
theorem case2_ramification_baseChange {ι : Type*} (p deg : ι → ℕ) {q q' : ℕ}
    (Ram : ι → Prop) (h : ∀ w, Ram w ↔ p w ∈ ({q, q'} : Finset ℕ) ∧ Odd (deg w))
    (hsplit : ∀ w, (p w = q ∨ p w = q') → deg w = 1) :
    ∀ w, Ram w ↔ (p w = q ∨ p w = q') := by
  intro w
  rw [h, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro hw; exact ⟨hw, by rw [hsplit w hw]; decide⟩

end Quaternion

/-! ## 8. Proposition 4.1 and the acyclic constant ordering (§4.3) -/

section Prop41

/-- The real-number core of Proposition 4.1: from `h(z) ≤ H_J N^κ`, `N ≤ c_S M`,
`h(ξ) ≤ h(z) + L` and `M ≥ 1`, deduce `h(ξ) ≤ (H_J c_S^κ + L) M^κ`. -/
theorem height_pullback_real {hξ hz N M HJ κ cS L : ℝ} (hκ : 0 < κ) (hHJ : 0 ≤ HJ)
    (hN : 0 ≤ N) (hNle : N ≤ cS * M) (hM : 1 ≤ M) (hcS : 1 ≤ cS) (hL : 0 ≤ L)
    (hzb : hz ≤ HJ * N ^ κ) (hxi : hξ ≤ hz + L) :
    hξ ≤ (HJ * cS ^ κ + L) * M ^ κ := by
  have h1 : N ^ κ ≤ cS ^ κ * M ^ κ := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow hN hNle hκ.le
  have hMk : 1 ≤ M ^ κ := Real.one_le_rpow hM hκ.le
  have h2 : HJ * N ^ κ ≤ HJ * (cS ^ κ * M ^ κ) := mul_le_mul_of_nonneg_left h1 hHJ
  nlinarith

/-- The exponent `e = max(1, ⌈d κ⌉)`. -/
noncomputable def eConst (d : ℕ) (κ : ℝ) : ℕ := max 1 ⌈(d : ℝ) * κ⌉₊

theorem one_le_eConst (d : ℕ) (κ : ℝ) : 1 ≤ eConst d κ := le_max_left _ _

theorem le_eConst (d : ℕ) (κ : ℝ) : (d : ℝ) * κ ≤ eConst d κ := by
  unfold eConst
  calc (d : ℝ) * κ ≤ ⌈(d : ℝ) * κ⌉₊ := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast le_max_right _ _

/-- `c_S = ∏_{w ∈ S \ Σ} N w`. -/
noncomputable def cSConst {α : Type*} [DecidableEq α] (N : α → ℝ) (S Sig : Finset α) : ℝ :=
  ∏ w ∈ S \ Sig, N w

theorem one_le_cSConst {α : Type*} [DecidableEq α] (N : α → ℝ) (hN : ∀ w, 1 ≤ N w)
    (S Sig : Finset α) : 1 ≤ cSConst N S Sig := by
  unfold cSConst
  calc (1 : ℝ) = ∏ _w ∈ S \ Sig, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => hN w)

/-- `C_H = H_J c_S^κ + log (2Q)`. -/
noncomputable def CHConst (HJ cS κ : ℝ) (Q : ℕ) : ℝ := HJ * cS ^ κ + Real.log (2 * (Q : ℝ))

theorem CHConst_pos {HJ cS κ : ℝ} {Q : ℕ} (hHJ : 0 < HJ) (hcS : 1 ≤ cS) (hQ : 1 ≤ Q) :
    0 < CHConst HJ cS κ Q := by
  unfold CHConst
  have h1 : 0 < cS ^ κ := Real.rpow_pos_of_pos (by linarith) κ
  have h2 : 0 ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
                        linarith)
  positivity

/-- **Acyclic constant ordering.** The data are frozen in the order
`(d, κ) → e → S_pre → p₀ → S → (c_S, C_H)`: given *any* rule `Spre` choosing `S_pre` from `e`,
and any rule `fib` choosing the `p₀`-fibre from `(e, S_pre)`, the final constants are obtained
by composition (no circularity), and satisfy `e ≥ 1`, `e ≥ dκ`, `Σ`-independent `c_S ≥ 1`,
`C_H > 0`. -/
theorem acyclic_constant_ordering {α : Type*} [DecidableEq α] (d : ℕ) (κ HJ : ℝ) (Q : ℕ)
    (N : α → ℝ) (hN : ∀ w, 1 ≤ N w) (Sig : Finset α)
    (Spre : ℕ → Finset α) (fib : ℕ → Finset α → Finset α)
    (hHJ : 0 < HJ) (hQ : 1 ≤ Q) :
    let e := eConst d κ
    let S := Spre e ∪ fib e (Spre e)
    let cS := cSConst N S Sig
    let CH := CHConst HJ cS κ Q
    1 ≤ e ∧ (d : ℝ) * κ ≤ e ∧ Spre e ⊆ S ∧ 1 ≤ cS ∧ 0 < CH := by
  intro e S cS CH
  exact ⟨one_le_eConst d κ, le_eConst d κ, Finset.subset_union_left,
    one_le_cSConst N hN S Sig, CHConst_pos hHJ (one_le_cSConst N hN S Sig) hQ⟩

open Classical in
/-- **Proposition 4.1 (pulled-back height inequality)** over a genuine number field.
Let `Q ≥ 1`, `S` a finite set of places outside which every place is good for `(Q, C)`,
and `Σ` any finite set of places. Suppose Jaswal's odd-contact bound
`h(z) ≤ H_J N_Σ(z)^κ` holds at `z = 1 + Q/ξ` (Theorems 1.6 / 10.2, supplied as a
hypothesis). Then `h(ξ) ≤ C_H M(ξ)^κ` with `C_H = H_J c_S^κ + log (2Q)` and
`M(ξ) = genuineOddContactNorm K S (G(ξ))`. -/
theorem height_pullback {K : Type*} [Field K] [NumberField K]
    (S Sig : Finset (Place K)) (Q : ℕ) (hQ : 1 ≤ Q) (C : Finset ℚ)
    (hgood : ∀ w, w ∉ S → GoodPlace (Q : ℚ) C w)
    (HJ κ : ℝ) (hHJ : 0 ≤ HJ) (hκ : 0 < κ) {ξ : K} (hξ : ξ ≠ 0)
    (hG : Polynomial.aeval ξ (pullbackPoly (Q : ℚ) C) ≠ 0)
    (hJaswal : genuineWeilHeight K (sourceCoordinate ((Q : ℚ) : K) ξ) ≤
      HJ * sourceOddContactNorm Sig C (sourceCoordinate ((Q : ℚ) : K) ξ) ^ κ) :
    genuineWeilHeight K ξ ≤
      CHConst HJ (cSConst (normW K) S Sig) κ Q *
        genuineOddContactNorm K S (Polynomial.aeval ξ (pullbackPoly (Q : ℚ) C)) ^ κ := by
  have hQ0 : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hN := sourceOddContactNorm_le S Sig (Q : ℚ) C hξ hQ0 hG hgood
  have hmob := genuineWeilHeight_mobius_le (K := K) Q hQ hξ
  have hsrc : sourceCoordinate ((Q : ℚ) : K) ξ = 1 + (Q : K) / ξ := by
    simp [sourceCoordinate]
  rw [hsrc] at hJaswal hN
  have hN0 : 0 ≤ sourceOddContactNorm Sig C (1 + (Q : K) / ξ) :=
    le_trans zero_le_one (by
      unfold sourceOddContactNorm
      exact one_le_finprod_real _ fun w => by
        split_ifs
        · exact one_le_normW w
        · exact le_rfl)
  have hL : 0 ≤ Real.log (2 * (Q : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
                        linarith)
  exact height_pullback_real hκ hHJ hN0 hN (one_le_genuineOddContactNorm S _)
    (one_le_cSConst (normW K) one_le_normW S Sig) hL hJaswal hmob

end Prop41

end TotallyRealH10.Sec4_TubeArithmetic
