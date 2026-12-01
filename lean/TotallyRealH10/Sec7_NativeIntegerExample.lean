import TotallyRealH10.Sec7_NativeIntegerP0
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

set_option autoImplicit false

/-!
# A rational instance of the native-integer interface

This regression uses the usual logarithmic height on `ℚ`, every rational prime
as a finite-place label, and Mathlib's `padicValRat` valuations.  It establishes
that the hypotheses in the abstract §7 argument admit concrete arithmetic data.
The local certificates choose `t = 2^(4H)` and `g = 0`. Constructing a setup
from the global elliptic-curve data of the manuscript remains part of the
end-to-end formalization.
-/

namespace TotallyRealH10.Sec7_NativeIntegerExample

open Height Sec7_NativeIntegerP0 IsDedekindDomain

/-- The standard bijection from rational primes to finite prime ideals of `ℚ`. -/
noncomputable def rationalPlacesEquiv :
    Nat.Primes ≃ HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm

lemma rational_place_ideal (p : Nat.Primes) :
    (rationalPlacesEquiv p).asIdeal =
      Ideal.span {(p.val : NumberField.RingOfIntegers ℚ)} := by
  change Ideal.map (Rat.IsIntegralClosure.intEquiv (NumberField.RingOfIntegers ℚ)).symm
    (Ideal.span {(p.val : ℤ)}) = _
  rw [Ideal.map_span]
  simp

lemma rational_place_norm (p : Nat.Primes) :
    Ideal.absNorm (rationalPlacesEquiv p).asIdeal = p.val := by
  rw [rational_place_ideal, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  simp

lemma rational_place_uniformizer (p : Nat.Primes) :
    (rationalPlacesEquiv p).valuation ℚ (p.val : ℚ) = WithZero.exp (-1 : ℤ) := by
  have hn : (p.val : NumberField.RingOfIntegers ℚ) ≠ 0 := by
    exact_mod_cast p.property.ne_zero
  have he : (p.val : ℚ) = algebraMap (NumberField.RingOfIntegers ℚ) ℚ
      (p.val : NumberField.RingOfIntegers ℚ) := by simp
  rw [he, HeightOneSpectrum.valuation_of_algebraMap]
  exact (rationalPlacesEquiv p).intValuation_singleton hn (rational_place_ideal p)

lemma rational_place_valuation (p : Nat.Primes) (x : ℚ) (hx : x ≠ 0) :
    (rationalPlacesEquiv p).valuation ℚ x = WithZero.exp (-padicValRat p.val x) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hpne : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hequiv : ((rationalPlacesEquiv p).valuation ℚ).IsEquiv
      (Rat.padicValuation p.val) := by
    simpa [rationalPlacesEquiv] using
      Rat.HeightOneSpectrum.valuation_equiv_padicValuation (rationalPlacesEquiv p)
  let k := padicValRat p.val x
  have hu : Rat.padicValuation p.val (x / (p.val : ℚ) ^ k) = 1 := by
    change (if x / (p.val : ℚ) ^ k = 0 then 0
      else WithZero.exp (-padicValRat p.val (x / (p.val : ℚ) ^ k))) = 1
    rw [ite_eq_right (div_ne_zero hx (zpow_ne_zero k hpne))]
    rw [padicValRat.div hx (zpow_ne_zero k hpne), padicValRat.zpow,
      padicValRat.self p.property.one_lt]
    simp [k]
  have hv : (rationalPlacesEquiv p).valuation ℚ (x / (p.val : ℚ) ^ k) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr hu
  rw [map_div₀, map_zpow₀, rational_place_uniformizer] at hv
  have hv' := (div_eq_one_iff_eq
    (zpow_ne_zero k (by simp : WithZero.exp (-1 : ℤ) ≠ 0))).mp hv
  rw [hv']
  simp [← WithZero.exp_zsmul, k]

noncomputable abbrev rationalField : TotallyRealField where
  carrier := ℚ
  deg := 1
  deg_pos := by decide
  hasSqrtThree := false
  height := logHeight₁
  height_nonneg := zero_le_logHeight₁
  Place := Nat.Primes
  normPlace p := p.val
  normPlace_ge_two p := p.property.two_le
  val p := padicValRat p.val
  ratPrime p := p.val
  ratPrime_prime p := p.property
  oddContactNorm S y :=
    genuineOddContactNorm ℚ (S.map rationalPlacesEquiv.toEmbedding) y
  oddContactNorm_ge_one S y := by
    classical
    unfold genuineOddContactNorm
    split_ifs
    · rfl
    · apply one_le_finprod
      intro w
      dsimp only
      split_ifs
      · have hn : 0 < Ideal.absNorm w.asIdeal := by
          exact Nat.pos_of_ne_zero (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact_mod_cast hn
      · rfl

/-- This rational field interface has its canonical number-field arithmetic,
including the standard absolute height and normalized finite valuations. -/
theorem rationalField_genuine : GenuineTotallyReal rationalField where
  isNumberField := inferInstance
  totallyReal := NumberField.IsTotallyReal.isReal
  deg_eq := by simp [rationalField]
  hasSqrtThree_iff := by
    simp only [rationalField, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr⟩
    have hv := congrArg (padicValRat 3) hr
    have hv3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (p := 3) (by decide)
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.pow, hv3] at hv
    omega
  height_eq_weil := by
    intro x
    simp [rationalField, genuineWeilHeight]
  val_zero := by intro w; simp
  placeEquiv := by
    refine ⟨rationalPlacesEquiv, ?_, ?_, ?_, ?_⟩
    · intro p
      exact (rational_place_norm p).symm
    · intro p
      rw [rational_place_ideal]
      simp
    · intro p x hx
      exact rational_place_valuation p x hx
    · intro S y
      rfl

private def twoPlace : Nat.Primes := ⟨2, Nat.prime_two⟩

private instance two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma padic_integral_sub (p : ℕ) [Fact p.Prime] (a b : ℚ)
    (ha : 0 ≤ padicValRat p a) (hb : 0 ≤ padicValRat p b) :
    0 ≤ padicValRat p (a - b) := by
  by_cases hab : a - b = 0
  · simp [hab]
  · have h := padicValRat.min_le_padicValRat_add (p := p)
      (q := a) (r := -b) (by simpa [sub_eq_add_neg] using hab)
    simpa [sub_eq_add_neg] using le_trans (le_min ha (by simpa using hb)) h

lemma integer_height_bound (n : ℤ) (H : ℕ)
    (hn : max 1 (Int.natAbs n) ≤ 2 ^ H) :
    logHeight₁ (n : ℚ) ≤ (H : ℝ) * Real.log 2 := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have hn' : max (Int.natAbs n) 1 ≤ 2 ^ H := by simpa [max_comm] using hn
  have h := Real.log_le_log (show (0 : ℝ) < (max (Int.natAbs n) 1 : ℕ) by positivity)
      (show ((max (Int.natAbs n) 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ H by exact_mod_cast hn')
  simpa [Real.log_pow] using h

lemma padic_height_bound (y : ℚ) (hy : y ≠ 0) (k : ℕ)
    (hk : (k : ℤ) ≤ padicValRat 2 y) :
    (k : ℝ) * Real.log 2 ≤ logHeight₁ y := by
  have hnum : y.num.natAbs ≠ 0 := by simpa using hy
  have hk' : k ≤ padicValNat 2 y.num.natAbs := by
    change (k : ℤ) ≤ (padicValNat 2 y.num.natAbs : ℤ) - (padicValNat 2 y.den : ℤ) at hk
    omega
  have hpow : 2 ^ k ≤ y.num.natAbs :=
    le_trans (Nat.pow_le_pow_right (by decide) hk')
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hnum) pow_padicValNat_dvd)
  have hmax : (2 : ℝ) ^ k ≤ ((max y.num.natAbs y.den : ℕ) : ℝ) := by
    exact_mod_cast le_trans hpow (le_max_left y.num.natAbs y.den)
  rw [Rat.logHeight₁_eq_log_max]
  have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ) ^ k by positivity) hmax
  simpa [Real.log_pow] using h

noncomputable def rationalSetup : NativeIntegerSetup rationalField where
  p0 := 2
  p0_prime := Nat.prime_two
  p0Places := {twoPlace}
  p0Places_card := by simp [rationalField]
  t0 := 4
  t0_pos := by decide
  c2 := Real.log 2
  c2_nonneg := Real.log_nonneg (by norm_num)
  logP0 := Real.log 2
  logP0_pos := Real.log_pos (by norm_num)
  t0_large := by
    have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    norm_num
    linarith
  height_triangle a b := by
    have h := logHeight₁_add_le a b
    have hw : totalWeight ℚ = 1 := by
      rw [NumberField.totalWeight_eq_finrank]
      simp
    rw [hw] at h
    simpa [rationalField, add_comm, add_left_comm, add_assoc] using h
  height_neg := logHeight₁_neg
  height_int_le := integer_height_bound
  integer_certificate n := by
    let H := max 1 n.natAbs
    have hH : 1 ≤ H := le_max_left _ _
    have hpow : ∀ k : ℕ, k ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega
    have hn : max 1 n.natAbs ≤ 2 ^ H := hpow H
    refine ⟨H, hH, hn, ?_, ?_⟩
    · simpa [rationalField, mul_comm] using integer_height_bound n H hn
    · intro w hw
      refine ⟨ℚ, inferInstance, inferInstance, padicValRat 2, ?_, ?_, ?_,
        (2 : ℚ) ^ (4 * H), 0, by positivity, by simp, ?_, ?_⟩
      · exact padic_integral_sub 2
      · intro a b ha hb
        exact padicValRat.div ha hb
      · exact padicValRat.neg
      · have hv : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p := 2) (by decide)
        rw [padicValRat.pow, hv]
        simp
      · simp [rationalField]
  product_formula H y hy hval := by
    have h := hval twoPlace (by simp)
    change ((4 * H : ℕ) : ℤ) ≤ padicValRat 2 y at h
    simpa [rationalField, Nat.cast_mul, mul_assoc] using padic_height_bound y hy (4 * H) h

theorem rationalSetup_nonempty : Nonempty (NativeIntegerSetup rationalField) :=
  ⟨rationalSetup⟩

theorem rational_zero_recognized : NatK rationalSetup (0 : ℚ) := by
  simpa using natK_complete rationalSetup 0

theorem rational_one_recognized : NatK rationalSetup (1 : ℚ) := by
  simpa using natK_complete rationalSetup 1

theorem rational_half_rejected : ¬ NatK rationalSetup (1 / 2 : ℚ) := by
  intro h
  obtain ⟨n, hn⟩ := natK_sound h
  have hn' : (2 : ℚ) * (n : ℚ) = 1 := by linarith
  have hn'' : (2 : ℤ) * n = 1 := by exact_mod_cast hn'
  omega

end TotallyRealH10.Sec7_NativeIntegerExample
