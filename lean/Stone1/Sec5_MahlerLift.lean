import Stone1.ExternalInputs
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace Stone1.Sec5_MahlerLift

noncomputable section

/-- The monic polynomial encoded by its non-leading coefficients. -/
def coeffPolynomial {K : Type*} [Semiring K] (m : ℕ) (c : Fin m → K) : Polynomial K :=
  Polynomial.X ^ m +
    ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (m - (j.val + 1))

/-- `log (x^4) = 4 log x`, the logarithm of four conjugate factors. -/
theorem log_pow_four (x : ℝ) : Real.log (x ^ 4) = 4 * Real.log x := by
  rw [Real.log_pow]
  ring

/-- The archimedean Parseval constant satisfies `1 ≤ sqrt (m+1)`. -/
theorem one_le_sqrt_succ (m : ℕ) : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by
  have h : (1 : ℝ) ≤ (m : ℝ) + 1 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.zero_le m
    linarith
  have h' : Real.sqrt 1 ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at h'
  exact h'

/-- At a finite place, Gauss's identity gives `R = C`; since `sqrt (m+1) ≥ 1`,
this is bounded by the archimedean coefficient factor. -/
theorem finite_place_gauss_bound
    (m : ℕ) (R C : ℝ) (hC : 0 < C) (hR : R = C) :
    R ≤ Real.sqrt ((m : ℝ) + 1) * C := by
  rw [hR]
  have h1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := one_le_sqrt_succ m
  have hmul : 0 ≤ (Real.sqrt ((m : ℝ) + 1) - 1) * C :=
    mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hC)
  nlinarith

/-- If `p` divides `q`, then every root of `p` is a root of `q`.
This is the elementary content of the divisibility step for the characteristic polynomial. -/
theorem eval_zero_of_dvd {F : Type*} [Field F]
    (p q : Polynomial F) (z : F) (hpq : p ∣ q)
    (hz : Polynomial.eval z p = 0) :
    Polynomial.eval z q = 0 := by
  obtain ⟨r, hr⟩ := hpq
  rw [hr, Polynomial.eval_mul, hz, zero_mul]

/-- If a coefficient maximum is attained among factors which are all at least `1`,
then it is bounded by their product. This is the second inequality in the lemma. -/
theorem coeffMax_le_prod
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → ℝ) (c : ι → κ → ℝ)
    (h1 : ∀ i j, 1 ≤ c i j)
    (hatt : ∀ i, ∃ j, C i ≤ c i j) :
    ∀ i, C i ≤ ∏ j, c i j := by
  classical
  intro i
  obtain ⟨j, hj⟩ := hatt i
  have hrest : (1 : ℝ) ≤ Finset.prod (Finset.univ.erase j) (fun k => c i k) := by
    refine Finset.induction_on (Finset.univ.erase j) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha]
      have ha1 : (1 : ℝ) ≤ c i a := h1 i a
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ c i a * Finset.prod s (fun k => c i k) := by
          exact mul_le_mul ha1 ih zero_le_one (le_trans zero_le_one ha1)
  have hpos : 0 ≤ c i j := le_trans zero_le_one (h1 i j)
  have hmain : c i j ≤ c i j * Finset.prod (Finset.univ.erase j) (fun k => c i k) := by
    calc
      c i j = c i j * 1 := by ring
      _ ≤ c i j * Finset.prod (Finset.univ.erase j) (fun k => c i k) :=
        mul_le_mul_of_nonneg_left hrest hpos
  have hprod : (∏ k, c i k) =
      c i j * Finset.prod (Finset.univ.erase j) (fun k => c i k) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact Finset.prod_insert (by simp)
  rw [hprod]
  exact le_trans hj hmain

/-- Weighted local-to-global Mahler-measure inequality.

At every place, four conjugate factors are contained in the root product.
Gauss/Parseval bounds the root product by `sqrt (m+1)` times the maximal
coefficient factor, and the maximal coefficient factor is bounded by the
product of the individual coefficient factors. Summing with place weights
which add to one yields the global height inequality. -/
theorem weighted_mahler_bound
    {ι : Type*} [Fintype ι]
    (m : ℕ) (w X R C P : ι → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : (∑ i, w i) = 1)
    (hX_pos : ∀ i, 0 < X i)
    (hC_pos : ∀ i, 0 < C i)
    (hfour : ∀ i, (X i) ^ 4 ≤ R i)
    (harch : ∀ i, R i ≤ Real.sqrt ((m : ℝ) + 1) * C i)
    (hsecond : ∀ i, C i ≤ P i) :
    4 * (∑ i, w i * Real.log (X i)) ≤
        (∑ i, w i * Real.log (C i)) +
          (1 / 2) * Real.log ((m : ℝ) + 1) ∧
      (∑ i, w i * Real.log (C i)) +
          (1 / 2) * Real.log ((m : ℝ) + 1) ≤
        (∑ i, w i * Real.log (P i)) +
          (1 / 2) * Real.log ((m : ℝ) + 1) := by
  have hlocal : ∀ i,
      4 * Real.log (X i) ≤
        Real.log (C i) + (1 / 2) * Real.log ((m : ℝ) + 1) := by
    intro i
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
    have hlog1 : Real.log ((X i) ^ 4) = 4 * Real.log (X i) :=
      log_pow_four (X i)
    have hlog2 :
        Real.log ((X i) ^ 4) ≤
          Real.log (Real.sqrt ((m : ℝ) + 1) * C i) := by
      refine Real.log_le_log ?_ ?_
      · exact pow_pos (hX_pos i) 4
      · exact le_trans (hfour i) (harch i)
    rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt (hC_pos i)),
        Real.log_sqrt (by positivity)] at hlog2
    rw [hlog1] at hlog2
    linarith
  have hsum₁ :
      (∑ i, w i * (4 * Real.log (X i))) ≤
        ∑ i, w i *
          (Real.log (C i) + (1 / 2) * Real.log ((m : ℝ) + 1)) := by
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hlocal i) (hw_nonneg i)
  have hL :
      4 * (∑ i, w i * Real.log (X i)) =
        ∑ i, w i * (4 * Real.log (X i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hR :
      (∑ i, w i *
          (Real.log (C i) + (1 / 2) * Real.log ((m : ℝ) + 1))) =
        (∑ i, w i * Real.log (C i)) +
          (1 / 2) * Real.log ((m : ℝ) + 1) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  constructor
  · calc
      4 * (∑ i, w i * Real.log (X i))
          = ∑ i, w i * (4 * Real.log (X i)) := hL
      _ ≤ ∑ i, w i *
            (Real.log (C i) + (1 / 2) * Real.log ((m : ℝ) + 1)) := hsum₁
      _ = (∑ i, w i * Real.log (C i)) +
            (1 / 2) * Real.log ((m : ℝ) + 1) := hR
  · have hsum₂ :
        (∑ i, w i * Real.log (C i)) ≤
          ∑ i, w i * Real.log (P i) := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (hC_pos i) (hsecond i)) (hw_nonneg i)
    linarith

/-- Data witnessing the Mahler-measure height bound for an arbitrary lift `X ∈ 𝒜`.

The field `factor` is the characteristic polynomial `χ_{F/K}(x; U)`; it divides
the characteristic polynomial of `mult_X`. The local fields encode the root
multisets and the Gauss/Parseval bounds at the places of `K`. The field
`height_x` is the absolute height of the lifted point `x = π(X)`, decomposed
over the local places. -/
structure MahlerLift (K : TotallyRealField) (E : MarkedCarrier K)
    (L : EtaleLiftSetup K E) where
  X : L.A
  x : E.F
  isLift : L.pi X = x
  m : ℕ
  m_pos : 0 < m
  coeff : Fin m → K.carrier
  charpoly : Polynomial K.carrier
  charpoly_eq : charpoly = coeffPolynomial m coeff
  factor : Polynomial K.carrier
  factor_natDegree : factor.natDegree = 4
  factor_dvd_charpoly : factor ∣ charpoly
  Places : Type
  [fintypePlaces : Fintype Places]
  weight : Places → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : (∑ i, weight i) = 1
  localX : Places → ℝ
  localRoot : Places → ℝ
  coeffLocal : Places → Fin m → ℝ
  coeffMax : Places → ℝ
  localX_pos : ∀ i, 0 < localX i
  localRoot_pos : ∀ i, 0 < localRoot i
  coeffMax_pos : ∀ i, 0 < coeffMax i
  coeffLocal_one_le : ∀ i j, 1 ≤ coeffLocal i j
  coeffMax_ge : ∀ i j, coeffLocal i j ≤ coeffMax i
  coeffMax_attained : ∀ i, ∃ j, coeffMax i ≤ coeffLocal i j
  localX_pow_four_le_root : ∀ i, (localX i) ^ 4 ≤ localRoot i
  archimedean_root_le : ∀ i,
    localRoot i ≤ Real.sqrt ((m : ℝ) + 1) * coeffMax i
  projectiveHeight : ℝ
  projectiveHeight_eq : projectiveHeight =
    ∑ i, weight i * Real.log (coeffMax i)
  /-- The height of `x = π(X)`, decomposed over the places of `K`. -/
  height_x : ℝ
  height_x_eq : height_x =
    ∑ i, weight i * Real.log (localX i)
  coeff_sum_height_eq : (∑ j : Fin m, K.height (coeff j)) =
    ∑ i, weight i * Real.log (∏ j : Fin m, coeffLocal i j)

attribute [instance] MahlerLift.fintypePlaces

variable {K : TotallyRealField} {E : MarkedCarrier K} {L : EtaleLiftSetup K E}

/-- The characteristic polynomial is exactly the polynomial encoded by the
coefficients `c₁, …, c_m`. -/
theorem charpoly_factorization (D : MahlerLift K E L) :
    D.charpoly = coeffPolynomial D.m D.coeff :=
  D.charpoly_eq

/-- The `F/K`-factor divides the characteristic polynomial of `mult_X`, expressed
in the coefficient polynomial model. -/
theorem factor_dvd_coeffPolynomial (D : MahlerLift K E L) :
    D.factor ∣ coeffPolynomial D.m D.coeff := by
  rw [← D.charpoly_eq]
  exact D.factor_dvd_charpoly

/-- Every root of `χ_{F/K}(x; U)` is a root of `det(U - mult_X)`. -/
theorem factor_root_is_charpoly_root (D : MahlerLift K E L) (z : K.carrier)
    (hz : Polynomial.eval z D.factor = 0) :
    Polynomial.eval z D.charpoly = 0 :=
  eval_zero_of_dvd D.factor D.charpoly z D.factor_dvd_charpoly hz

/-- The maximal local coefficient factor is bounded by the product of the
individual local coefficient factors. -/
theorem coefficient_max_le_product (D : MahlerLift K E L) :
    ∀ i : D.Places,
      D.coeffMax i ≤ ∏ j : Fin D.m, D.coeffLocal i j :=
  coeffMax_le_prod D.coeffMax D.coeffLocal
    D.coeffLocal_one_le D.coeffMax_attained

/-- **Arbitrary-lift height bound.**

For any lift `X ∈ 𝒜` of `x = π(X)`, with characteristic polynomial
`det(U - mult_X) = U^m + c₁U^{m-1} + ⋯ + c_m`, one has
`4 h(x) ≤ h(1:c₁:…:c_m) + ½ log(m+1)`, and the projective coefficient
height is bounded by `∑ h(c_j) + ½ log(m+1)`. -/
theorem arbitrary_lift_height_bound (D : MahlerLift K E L) :
    4 * D.height_x ≤
        D.projectiveHeight +
          (1 / 2) * Real.log ((D.m : ℝ) + 1) ∧
      D.projectiveHeight +
          (1 / 2) * Real.log ((D.m : ℝ) + 1) ≤
        (∑ j : Fin D.m, K.height (D.coeff j)) +
          (1 / 2) * Real.log ((D.m : ℝ) + 1) := by
  have hsecond : ∀ i : D.Places,
      D.coeffMax i ≤ ∏ j : Fin D.m, D.coeffLocal i j :=
    coefficient_max_le_product D
  have h := weighted_mahler_bound D.m D.weight D.localX D.localRoot D.coeffMax
      (fun i : D.Places => ∏ j : Fin D.m, D.coeffLocal i j)
      D.weight_nonneg D.weight_sum D.localX_pos D.coeffMax_pos
      D.localX_pow_four_le_root D.archimedean_root_le hsecond
  rw [← D.height_x_eq, ← D.projectiveHeight_eq,
      ← D.coeff_sum_height_eq] at h
  exact h

end

end Stone1.Sec5_MahlerLift
