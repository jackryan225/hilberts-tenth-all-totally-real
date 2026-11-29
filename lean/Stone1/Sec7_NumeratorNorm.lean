import Stone1.ExternalInputs
import EtaleNorm
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace Stone1.Sec7_NumeratorNorm

open Stone1

/-!
# Numerator-ideal norm and the one-input height bound

This file isolates the arithmetic mechanism from §7 of Stone 1: using the
numerator ideal rather than the absolute norm prevents cancellation between
places above the same rational prime.  The resulting numerator norm `A(P')`
controls the split-place product `M(ξ)`, and hence the height of one input.
-/

/-- The local divisor data attached to the numerator/denominator factorization
of `(ρ_E(P'))`.  The prime-support product is the norm of the numerator ideal. -/
structure NumeratorIdealModel (K : TotallyRealField) where
  Point : Type
  primeSupport : Point → Finset ℕ
  primeExponent : Point → ℕ → ℕ
  primeSupport_prime :
    ∀ (P : Point) (p : ℕ), p ∈ primeSupport P → Nat.Prime p
  primeExponent_pos :
    ∀ (P : Point) (p : ℕ), p ∈ primeSupport P → 0 < primeExponent P p
  numeratorExponent : K.Place → Point → ℕ
  denominatorExponent : K.Place → Point → ℕ
  localValuation : K.Place → Point → ℤ
  valuation_eq :
    ∀ (w : K.Place) (P : Point),
      localValuation w P =
        (numeratorExponent w P : ℤ) - (denominatorExponent w P : ℤ)
  ratPrime_mem_support_of_numerator_pos :
    ∀ (w : K.Place) (P : Point), 0 < numeratorExponent w P →
      K.ratPrime w ∈ primeSupport P

/-- The numerator-ideal norm `A(P')`. -/
def numeratorIdealNorm {K : TotallyRealField}
    (D : NumeratorIdealModel K) (P : D.Point) : ℕ :=
  (D.primeSupport P).prod (fun p => p ^ D.primeExponent P p)

/-- The product of the distinct rational primes occurring below the counted
places. -/
def rationalPrimeBase (K : TotallyRealField) (S : Finset K.Place) : ℕ :=
  (S.image K.ratPrime).prod (fun l => l)

/-- The split-place product `M(ξ)`, written as `∏_ℓ ℓ^d`. -/
def rationalPrimeProduct (K : TotallyRealField) (S : Finset K.Place)
    (d : ℕ) : ℕ :=
  (rationalPrimeBase K S) ^ d

/-- The one-input height scale `H = A(P')^{d_1}`. -/
def oneInputHeightBound {K : TotallyRealField}
    (D : NumeratorIdealModel K) (P : D.Point) (d1 : ℕ) : ℕ :=
  numeratorIdealNorm D P ^ d1

/-- The constant `C₂ = 2 C_H + log 2` from the two-input height estimate. -/
noncomputable def C2 (C_H : ℝ) : ℝ :=
  2 * C_H + Real.log 2

theorem numeratorIdealNorm_pos {K : TotallyRealField}
    (D : NumeratorIdealModel K) (P : D.Point) :
    0 < numeratorIdealNorm D P := by
  unfold numeratorIdealNorm
  exact Finset.prod_pos (fun p hp => by
    have hp2 : 2 ≤ p := (D.primeSupport_prime P p hp).two_le
    have hp0 : 0 < p := by omega
    exact pow_pos hp0 (D.primeExponent P p))

theorem one_le_numeratorIdealNorm {K : TotallyRealField}
    (D : NumeratorIdealModel K) (P : D.Point) :
    1 ≤ numeratorIdealNorm D P := by
  have h := numeratorIdealNorm_pos D P
  omega

/-- A positive local valuation forces a positive numerator exponent.  This is
the precise point where the numerator ideal avoids cancellation with the
denominator ideal. -/
theorem numeratorExponent_pos_of_valuation_ge_one
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    {w : K.Place} {P : D.Point}
    (h : 1 ≤ D.localValuation w P) :
    0 < D.numeratorExponent w P := by
  have hden : (0 : ℤ) ≤ (D.denominatorExponent w P : ℤ) := by
    exact_mod_cast Nat.zero_le (D.denominatorExponent w P)
  have hval : 1 ≤ (D.numeratorExponent w P : ℤ) -
      (D.denominatorExponent w P : ℤ) := by
    simpa [D.valuation_eq w P] using h
  have hnum : (0 : ℤ) < (D.numeratorExponent w P : ℤ) := by
    omega
  exact_mod_cast hnum

/-- Even if the denominator has a positive exponent at the same local place,
a positive total valuation still forces the place into the numerator support. -/
theorem numeratorExponent_pos_despite_denominator
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    {w : K.Place} {P : D.Point}
    (_hden : 0 < D.denominatorExponent w P)
    (h : 1 ≤ D.localValuation w P) :
    0 < D.numeratorExponent w P :=
  numeratorExponent_pos_of_valuation_ge_one D h

private lemma le_pow_of_one_le {a e : ℕ} (ha : 1 ≤ a) (he : 1 ≤ e) :
    a ≤ a ^ e := by
  cases e with
  | zero => omega
  | succ k =>
      have ha0 : 0 < a := by omega
      have hkpos : 0 < a ^ k := pow_pos ha0 k
      calc
        a = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * a ^ k := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hkpos)
        _ = a ^ (k + 1) := by
          rw [pow_succ]
          ring

private lemma prod_le_prod_of_subset_of_le_of_one_le
    {α : Type*} [DecidableEq α] :
    ∀ (s t : Finset α) (f g : α → ℕ),
      s ⊆ t →
      (∀ a ∈ s, f a ≤ g a) →
      (∀ a ∈ t, 1 ≤ g a) →
      s.prod f ≤ t.prod g := by
  intro s t f g
  revert s
  induction t using Finset.induction_on with
  | empty =>
      intro s hst hfg hg1
      have hs : s = ∅ := Finset.subset_empty.mp hst
      rw [hs]
      simp
  | insert a t' ha ih =>
      intro s hst hfg hg1
      by_cases has : a ∈ s
      · have hsub' : s.erase a ⊆ t' := by
          intro x hx
          have hx' : x ∈ insert a t' := hst ((Finset.mem_erase.mp hx).2)
          have hxne : x ≠ a := (Finset.mem_erase.mp hx).1
          simpa [hxne] using hx'
        have hfg' : ∀ x ∈ s.erase a, f x ≤ g x := by
          intro x hx
          exact hfg x ((Finset.mem_erase.mp hx).2)
        have hg1' : ∀ x ∈ t', 1 ≤ g x := by
          intro x hx
          exact hg1 x (Finset.mem_insert_of_mem hx)
        have hih := ih (s.erase a) hsub' hfg' hg1'
        have hs_eq : s = insert a (s.erase a) :=
          (Finset.insert_erase has).symm
        rw [hs_eq, Finset.prod_insert (by simp), Finset.prod_insert ha]
        exact Nat.mul_le_mul (hfg a has) hih
      · have hsub' : s ⊆ t' := by
          intro x hx
          have hx' : x ∈ insert a t' := hst hx
          have hxne : x ≠ a := by
            intro hxa
            exact has (hxa ▸ hx)
          simpa [hxne] using hx'
        have hih := ih s hsub' hfg (by
          intro x hx
          exact hg1 x (Finset.mem_insert_of_mem hx))
        have hga : 1 ≤ g a := hg1 a (by simp)
        have hmul : t'.prod g ≤ g a * t'.prod g := by
          calc
            t'.prod g = 1 * t'.prod g := (one_mul _).symm
            _ ≤ g a * t'.prod g := Nat.mul_le_mul_right _ hga
        rw [Finset.prod_insert ha]
        exact le_trans hih hmul

/-- The product of the distinct rational primes below the counted places is
bounded by the numerator-ideal norm.  This is the no-split-cancellation step. -/
theorem rationalPrimeBase_le_numeratorIdealNorm
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (S : Finset K.Place) (P : D.Point)
    (hcontact : ∀ w ∈ S, 1 ≤ D.localValuation w P) :
    rationalPrimeBase K S ≤ numeratorIdealNorm D P := by
  have hsub : S.image K.ratPrime ⊆ D.primeSupport P := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨w, hw, rfl⟩
    exact D.ratPrime_mem_support_of_numerator_pos w P
      (numeratorExponent_pos_of_valuation_ge_one D (hcontact w hw))
  unfold rationalPrimeBase numeratorIdealNorm
  refine prod_le_prod_of_subset_of_le_of_one_le
    (S.image K.ratPrime) (D.primeSupport P)
    (fun l => l) (fun p => p ^ D.primeExponent P p) hsub ?_ ?_
  · intro p hp
    have hp' : p ∈ D.primeSupport P := hsub hp
    have hprime := D.primeSupport_prime P p hp'
    have hp1 : 1 ≤ p := by
      have h2 : 2 ≤ p := hprime.two_le
      omega
    exact le_pow_of_one_le hp1 (D.primeExponent_pos P p hp')
  · intro p hp
    have hprime := D.primeSupport_prime P p hp
    have hp0 : 0 < p := by
      have h2 : 2 ≤ p := hprime.two_le
      omega
    exact Nat.succ_le_of_lt (pow_pos hp0 (D.primeExponent P p))

/-- `M(ξ) = ∏_ℓ ℓ^d` is bounded by `A(P')^d`. -/
theorem rationalPrimeProduct_le_numeratorIdealNorm_pow
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (S : Finset K.Place) (P : D.Point)
    (hcontact : ∀ w ∈ S, 1 ≤ D.localValuation w P) :
    rationalPrimeProduct K S K.deg ≤
      (numeratorIdealNorm D P) ^ K.deg := by
  unfold rationalPrimeProduct
  gcongr
  exact rationalPrimeBase_le_numeratorIdealNorm D S P hcontact

/-- The exponent comparison
`M(ξ)^κ ≤ (A^{d})^κ = A^{dκ} ≤ A^{d₁} = H`. -/
theorem exponent_comparison
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (S : Finset K.Place) (P : D.Point) (d1 : ℕ)
    (κ : ℝ) (hκ : 0 < κ)
    (hcontact : ∀ w ∈ S, 1 ≤ D.localValuation w P)
    (hExp : (K.deg : ℝ) * κ ≤ (d1 : ℝ)) :
    ((rationalPrimeProduct K S K.deg : ℝ) ^ κ) ≤
      (oneInputHeightBound D P d1 : ℝ) := by
  let M : ℕ := rationalPrimeProduct K S K.deg
  let A : ℕ := numeratorIdealNorm D P
  have hM_le_nat : M ≤ A ^ K.deg := by
    dsimp [M, A]
    exact rationalPrimeProduct_le_numeratorIdealNorm_pow D S P hcontact
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.zero_le M
  have hM_le_real : (M : ℝ) ≤ (A : ℝ) ^ K.deg := by
    have hcast : (M : ℝ) ≤ ((A ^ K.deg : ℕ) : ℝ) := by
      exact_mod_cast hM_le_nat
    simpa [Nat.cast_pow] using hcast
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by
    have hA : (1 : ℕ) ≤ A := by
      dsimp [A]
      exact one_le_numeratorIdealNorm D P
    exact_mod_cast hA
  have hpow1 : (M : ℝ) ^ κ ≤ (((A : ℝ) ^ K.deg) ^ κ) := by
    exact Real.rpow_le_rpow hM_nonneg hM_le_real (le_of_lt hκ)
  have hrewrite : (((A : ℝ) ^ K.deg) ^ κ) =
      (A : ℝ) ^ ((K.deg : ℝ) * κ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
  have hexp : (A : ℝ) ^ ((K.deg : ℝ) * κ) ≤
      (A : ℝ) ^ (d1 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le hA1 hExp
  have hfinal : (A : ℝ) ^ (d1 : ℝ) = ((A ^ d1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Nat.cast_pow]
  change (M : ℝ) ^ κ ≤ (oneInputHeightBound D P d1 : ℝ)
  calc
    (M : ℝ) ^ κ ≤ (((A : ℝ) ^ K.deg) ^ κ) := hpow1
    _ = (A : ℝ) ^ ((K.deg : ℝ) * κ) := hrewrite
    _ ≤ (A : ℝ) ^ (d1 : ℝ) := hexp
    _ = ((A ^ d1 : ℕ) : ℝ) := hfinal
    _ = (oneInputHeightBound D P d1 : ℝ) := by rfl

/-- The one-input height inequality
`h(ξ) ≤ C_H M(ξ)^κ ≤ C_H H`. -/
theorem height_pullback_one_input
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (S : Finset K.Place) (P : D.Point) (d1 : ℕ)
    (ξ : K.carrier) (κ C_H : ℝ)
    (hκ : 0 < κ) (hCH : 0 < C_H)
    (hcontact : ∀ w ∈ S, 1 ≤ D.localValuation w P)
    (hExp : (K.deg : ℝ) * κ ≤ (d1 : ℝ))
    (hheight : K.height ξ ≤
      C_H * ((rationalPrimeProduct K S K.deg : ℝ) ^ κ)) :
    K.height ξ ≤ C_H * (oneInputHeightBound D P d1 : ℝ) := by
  have hMκH := exponent_comparison D S P d1 κ hκ hcontact hExp
  calc
    K.height ξ ≤ C_H * ((rationalPrimeProduct K S K.deg : ℝ) ^ κ) :=
      hheight
    _ ≤ C_H * (oneInputHeightBound D P d1 : ℝ) :=
      mul_le_mul_of_nonneg_left hMκH (le_of_lt hCH)

/-- The same one-input estimate, starting from the audited height-tube bound
`h(ξ) ≤ C_H * oddContactNorm(ξ)^κ` and using `M(ξ) ≤ ∏ ℓ^d ≤ A^d`. -/
theorem height_bound_from_height_tube
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (T : HeightTube K) (S : Finset K.Place)
    (P : D.Point) (d1 : ℕ) (ξ : K.carrier)
    (hξ : T.inTube ξ)
    (hcontact : ∀ w ∈ S, 1 ≤ D.localValuation w P)
    (hExp : (K.deg : ℝ) * T.kappa ≤ (d1 : ℝ))
    (hDom : K.oddContactNorm T.badPlaces ξ ≤
      (rationalPrimeProduct K S K.deg : ℝ)) :
    K.height ξ ≤ T.C_H * (oneInputHeightBound D P d1 : ℝ) := by
  have hMκH := exponent_comparison D S P d1 T.kappa T.kappa_pos
    hcontact hExp
  have hodd_nonneg : 0 ≤ K.oddContactNorm T.badPlaces ξ := by
    linarith [K.oddContactNorm_ge_one T.badPlaces ξ]
  have hoddpow :
      (K.oddContactNorm T.badPlaces ξ) ^ T.kappa ≤
        (rationalPrimeProduct K S K.deg : ℝ) ^ T.kappa := by
    exact Real.rpow_le_rpow hodd_nonneg hDom (le_of_lt T.kappa_pos)
  calc
    K.height ξ ≤ T.C_H * (K.oddContactNorm T.badPlaces ξ) ^ T.kappa :=
      T.height_bound ξ hξ
    _ ≤ T.C_H * (oneInputHeightBound D P d1 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (le_trans hoddpow hMκH) (le_of_lt T.C_H_pos)

/-- The final two-input height inequality
`h(x) ≤ h(ξ₀+x) + h(ξ₀) + log 2 ≤ C₂ H`. -/
theorem height_pullback_two_inputs
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (P : D.Point) (d1 : ℕ) (x ξ0 : K.carrier) (C_H : ℝ)
    (hTriangle : K.height x ≤
      K.height (ξ0 + x) + K.height ξ0 + Real.log 2)
    (hξ : K.height ξ0 ≤ C_H * (oneInputHeightBound D P d1 : ℝ))
    (hξx : K.height (ξ0 + x) ≤
      C_H * (oneInputHeightBound D P d1 : ℝ)) :
    K.height x ≤ C2 C_H * (oneInputHeightBound D P d1 : ℝ) := by
  have hH1_nat : 1 ≤ oneInputHeightBound D P d1 := by
    unfold oneInputHeightBound
    exact Nat.succ_le_of_lt (pow_pos (numeratorIdealNorm_pos D P) d1)
  have hH1 : (1 : ℝ) ≤ (oneInputHeightBound D P d1 : ℝ) := by
    exact_mod_cast hH1_nat
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hlog_le : Real.log 2 ≤
      Real.log 2 * (oneInputHeightBound D P d1 : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hH1 hlog2
  have hsum : K.height (ξ0 + x) + K.height ξ0 ≤
      2 * (C_H * (oneInputHeightBound D P d1 : ℝ)) := by
    linarith [hξ, hξx]
  have hx_le : K.height x ≤
      2 * (C_H * (oneInputHeightBound D P d1 : ℝ)) + Real.log 2 := by
    linarith [hTriangle, hsum]
  have hx_le' : K.height x ≤
      2 * (C_H * (oneInputHeightBound D P d1 : ℝ)) +
        Real.log 2 * (oneInputHeightBound D P d1 : ℝ) := by
    linarith [hx_le, hlog_le]
  unfold C2
  calc
    K.height x ≤
        2 * (C_H * (oneInputHeightBound D P d1 : ℝ)) +
          Real.log 2 * (oneInputHeightBound D P d1 : ℝ) := hx_le'
    _ = (2 * C_H + Real.log 2) *
        (oneInputHeightBound D P d1 : ℝ) := by ring

/-- Combining the one-input estimates at `ξ₀` and `ξ₀+x` for the same
numerator data gives the two-input bound with `C₂ = 2 C_H + log 2`. -/
theorem two_input_height_bound_from_tube
    {K : TotallyRealField} (D : NumeratorIdealModel K)
    (T : HeightTube K) (S0 S1 : Finset K.Place)
    (P : D.Point) (d1 : ℕ) (x ξ0 : K.carrier)
    (hξ0 : T.inTube ξ0)
    (hξ0x : T.inTube (ξ0 + x))
    (hcontact0 : ∀ w ∈ S0, 1 ≤ D.localValuation w P)
    (hcontact1 : ∀ w ∈ S1, 1 ≤ D.localValuation w P)
    (hExp : (K.deg : ℝ) * T.kappa ≤ (d1 : ℝ))
    (hDom0 : K.oddContactNorm T.badPlaces ξ0 ≤
      (rationalPrimeProduct K S0 K.deg : ℝ))
    (hDom1 : K.oddContactNorm T.badPlaces (ξ0 + x) ≤
      (rationalPrimeProduct K S1 K.deg : ℝ))
    (hTriangle : K.height x ≤
      K.height (ξ0 + x) + K.height ξ0 + Real.log 2) :
    K.height x ≤ C2 T.C_H * (oneInputHeightBound D P d1 : ℝ) := by
  have h0 := height_bound_from_height_tube D T S0 P d1 ξ0
    hξ0 hcontact0 hExp hDom0
  have h1 := height_bound_from_height_tube D T S1 P d1 (ξ0 + x)
    hξ0x hcontact1 hExp hDom1
  exact height_pullback_two_inputs D P d1 x ξ0 T.C_H hTriangle h0 h1

end Stone1.Sec7_NumeratorNorm
