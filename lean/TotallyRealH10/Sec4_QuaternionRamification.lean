import TotallyRealH10.External
import Mathlib

/-!
# The local symbol `(-1, b)_w` at an unramified place above `p ≡ 3 (mod 4)`

Let `w` be a finite place of a number field `K` with `N(w) = p`, unramified over a prime
`p ≡ 3 (mod 4)`, and let `v_p(b) = 1`. Then `[-1/2, b)_K ≅ (-1, b)_K` does not split over
`K_w = w.adicCompletion K`: `b = x² + xy + y²/2` is impossible there.

Proof. Such `x, y` give `2b = u² + t²` with `u = x`, `t = x + y`. Since `w(2b) = 1` is odd it
suffices that `w(u² + t²)` is always even. Assume `w(u) ≥ w(t)` and put `r = u / t`. Then
`w(1 + r²) = 0`: otherwise approximate `r` by `q ∈ K` (density of `K` in `K_w`) and `q` by
`a ∈ 𝓞 K` (`exists_valuation_sub_lt_of_integer`), so that `a² + 1 ∈ w`. Then `-1` is a square
in the residue field `𝓞 K ⧸ w`, a finite field with `p ≡ 3 (mod 4)` elements, which
contradicts `FiniteField.isSquare_neg_one_iff`.

This proves `negOneQuaternionRamified_proved`, which is the statement
`Wave3_TubeAndGate.NegOneQuaternionRamified` written out word for word.

No `sorry`, no custom axioms.
-/

set_option autoImplicit false

namespace TotallyRealH10.Sec4_QuaternionRamification

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField
open External
open scoped WithZero Multiplicative

variable {K : Type} [Field K] [NumberField K]

/-- `ℤᵐ⁰` has no square root of the element of additive value `-1`. -/
theorem mul_self_ne_ofAdd_neg_one (g : ℤᵐ⁰) :
    g * g ≠ WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  induction g using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    intro h
    rw [← WithZero.coe_mul, WithZero.coe_inj] at h
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_mul, toAdd_ofAdd] at h'
    omega

/-- In the residue field `𝓞 K ⧸ w` of order `p ≡ 3 (mod 4)`, `-1` is not a square. -/
theorem sq_add_one_notMem (w : Place K) (p : ℕ) (hcard : Ideal.absNorm w.asIdeal = p)
    (hp4 : p % 4 = 3) (a : 𝓞 K) : a ^ 2 + 1 ∉ w.asIdeal := by
  intro ha
  classical
  have := w.isMaximal
  let _ : Field (𝓞 K ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hNat : Nat.card (𝓞 K ⧸ w.asIdeal) = p := by
    rw [← hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (𝓞 K ⧸ w.asIdeal) := Fintype.ofFinite _
  have hcardF : Fintype.card (𝓞 K ⧸ w.asIdeal) = p := by rw [Fintype.card_eq_nat_card, hNat]
  have hsq : IsSquare (-1 : 𝓞 K ⧸ w.asIdeal) := by
    refine ⟨Ideal.Quotient.mk w.asIdeal a, ?_⟩
    have h0 : Ideal.Quotient.mk w.asIdeal (a ^ 2 + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    rw [map_add, map_pow, map_one] at h0
    linear_combination -h0
  rw [FiniteField.isSquare_neg_one_iff, hcardF] at hsq
  exact hsq hp4

/-- The valuation of the completion agrees with that of `K` on `algebraMap K K_w`. -/
theorem v_algebraMap (w : Place K) (k : K) :
    Valued.v (algebraMap K (w.adicCompletion K) k) = w.valuation K k := by
  rw [← valuedAdicCompletion_eq_valuation' (v := w) k]
  rfl

/-- **No cancellation in `1 + r²`.** For `r ∈ 𝓞_w` with `1 + r² ≠ 0`, `|1 + r²|_w = 1`. -/
theorem v_one_add_sq (w : Place K) (p : ℕ) (hcard : Ideal.absNorm w.asIdeal = p)
    (hp4 : p % 4 = 3) (r : w.adicCompletion K) (hr : Valued.v r ≤ 1) (h0 : 1 + r ^ 2 ≠ 0) :
    Valued.v (1 + r ^ 2) = 1 := by
  by_contra hne
  have hle : Valued.v (1 + r ^ 2) ≤ 1 := by
    refine (Valued.v.map_add _ _).trans (max_le (by simp) ?_)
    rw [map_pow]; exact pow_le_one' hr 2
  have hlt : Valued.v (1 + r ^ 2) < 1 := lt_of_le_of_ne hle hne
  by_cases hr0 : r = 0
  · simp [hr0] at hlt
  have hvr : Valued.v r ≠ 0 := by simpa using hr0
  have hv1 : Valued.v (1 + r ^ 2) ≠ 0 := by simpa using h0
  -- a neighbourhood of `r` on which `v y = v r` and `v (1 + y²) = v (1 + r²)`
  have hs : {y : w.adicCompletion K | Valued.v y = Valued.v r} ∩
      ((fun y => 1 + y ^ 2) ⁻¹' {z | Valued.v z = Valued.v (1 + r ^ 2)}) ∈ nhds r := by
    refine Filter.inter_mem (Valued.locally_const hvr) ?_
    exact ((continuous_const.add (continuous_pow 2)).continuousAt).preimage_mem_nhds
      (Valued.locally_const hv1)
  obtain ⟨_, ⟨hq1, hq2⟩, q, rfl⟩ :=
    mem_closure_iff_nhds.1 (denseRange_algebraMap (R := 𝓞 K) (K := K) w r) _ hs
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hq1 hq2
  rw [v_algebraMap] at hq1
  have hq2' : w.valuation K (1 + q ^ 2) < 1 := by
    rw [← v_algebraMap w, map_add, map_one, map_pow, hq2]; exact hlt
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) w (x := q)
    (by rw [hq1]; exact hr) 1
  have hq1' : w.valuation K q ≤ 1 := by rw [hq1]; exact hr
  set a' : K := algebraMap (𝓞 K) K a with ha'
  have hda : w.valuation K (a' - q) < 1 := by simpa using ha
  have hsa : w.valuation K (a' + q) ≤ 1 :=
    (Valuation.map_add _ _ _).trans (max_le (valuation_le_one w a) hq1')
  have hprod : w.valuation K ((a' - q) * (a' + q)) < 1 := by
    rw [map_mul]
    calc w.valuation K (a' - q) * w.valuation K (a' + q)
        ≤ w.valuation K (a' - q) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hda
  have hlt' : w.valuation K (algebraMap (𝓞 K) K (a ^ 2 + 1)) < 1 := by
    have : algebraMap (𝓞 K) K (a ^ 2 + 1) = (1 + q ^ 2) + (a' - q) * (a' + q) := by
      rw [map_add, map_pow, map_one, ha']; ring
    rw [this]; exact Valuation.map_add_lt _ hq2' hprod
  exact sq_add_one_notMem w p hcard hp4 a ((valuation_lt_one_iff_mem w _).1 hlt')

/-- An integer in `w` is divisible by the rational prime `p` below `w`. -/
theorem intCast_mem_dvd (w : Place K) (p : ℕ) (hp : p.Prime) (hw : LiesAbove w p) (n : ℤ)
    (hn : ((n : ℤ) : 𝓞 K) ∈ w.asIdeal) : (p : ℤ) ∣ n := by
  by_contra hnd
  have hcop : IsCoprime n (p : ℤ) :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by
      have := Int.gcd_dvd_right n (p : ℤ)
      rcases (Nat.dvd_prime hp).1 (by exact_mod_cast this) with h | h
      · exact h
      · exfalso; apply hnd
        have := Int.gcd_dvd_left n (p : ℤ)
        rw [h] at this; exact_mod_cast this)).symm.symm
  obtain ⟨c, d, hcd⟩ := hcop.intCast (R := 𝓞 K)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hcd]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hn) (Ideal.mul_mem_left _ _ hw)

/-- A rational integer prime to `p` has valuation `1` at `w`. -/
theorem valuation_intCast_eq_one (w : Place K) (p : ℕ) (hp : p.Prime) (hw : LiesAbove w p)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : w.valuation K (n : K) = 1 := by
  have h : (n : K) = algebraMap (𝓞 K) K (n : 𝓞 K) := by simp
  rw [h]
  refine le_antisymm (valuation_le_one w _) (not_lt.1 fun hlt => hn ?_)
  exact intCast_mem_dvd w p hp hw n ((valuation_lt_one_iff_mem w _).1 hlt)

/-- `v_p(c) = 1` gives `w(c) = 1` at an unramified `w` above `p`. -/
theorem valuation_ratCast (w : Place K) (p : ℕ) (hp : p.Prime) (hun : UnramifiedAbove w p)
    (c : ℚ) (hc : padicValRat p c = 1) :
    w.valuation K (c : K) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  have := Fact.mk hp
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hnum0 : c.num ≠ 0 := Rat.num_ne_zero.2 hc0
  have hdef : padicValRat p c = padicValInt p c.num - padicValNat p c.den := rfl
  have hint : padicValInt p c.num = 1 + padicValNat p c.den := by omega
  have hpnum : (p : ℤ) ∣ c.num := by
    have := (padicValInt_dvd_iff (p := p) 1 c.num).2 (Or.inr (by omega))
    simpa using this
  have hpden : ¬ p ∣ c.den := by
    intro hd
    have h1 : p ∣ c.num.natAbs := Int.natCast_dvd.1 hpnum
    have := Nat.dvd_gcd h1 hd
    rw [c.reduced] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hden0 : padicValNat p c.den = 0 := padicValNat.eq_zero_of_not_dvd hpden
  have hnotsq : ¬ (p : ℤ) ^ 2 ∣ c.num := by
    rw [padicValInt_dvd_iff]; omega
  obtain ⟨m, hm⟩ := hpnum
  have hpm : ¬ (p : ℤ) ∣ m := by
    rintro ⟨k, rfl⟩; exact hnotsq ⟨k, by rw [hm]; ring⟩
  have hcK : (c : K) = (p : K) * (m : K) / ((c.den : ℤ) : K) := by
    rw [Rat.cast_def]; push_cast; rw [hm]; push_cast; ring
  rw [hcK, map_div₀, map_mul, valuation_intCast_eq_one w p hp hun.1 m hpm,
    valuation_intCast_eq_one w p hp hun.1 _ (by exact_mod_cast hpden), mul_one, div_one]
  exact hun.2

/-- `w(u² + t²)` is never `1`. -/
theorem sq_add_sq_ne (w : Place K) (p : ℕ) (hcard : Ideal.absNorm w.asIdeal = p)
    (hp4 : p % 4 = 3) (u t C : w.adicCompletion K) (hvC : Valued.v C =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) (hle : Valued.v u ≤ Valued.v t)
    (h : u ^ 2 + t ^ 2 = C) : False := by
  have hC0 : C ≠ 0 := by rintro rfl; simp at hvC
  have ht0 : t ≠ 0 := by
    rintro rfl
    have hu : u = 0 := by simpa using hle
    apply hC0; rw [← h, hu]; ring
  have hvt : Valued.v t ≠ 0 := by simpa using ht0
  set r := u / t with hr
  have hvr : Valued.v r ≤ 1 := by
    rw [hr, map_div₀]; exact div_le_one_of_le₀ hle zero_le
  have hCr : C = (1 + r ^ 2) * t ^ 2 := by rw [hr, ← h]; field_simp; ring
  have h1 : 1 + r ^ 2 ≠ 0 := by intro h0; apply hC0; rw [hCr, h0, zero_mul]
  have := v_one_add_sq w p hcard hp4 r hvr h1
  rw [hCr, map_mul, this, one_mul, map_pow, pow_two] at hvC
  exact mul_self_ne_ofAdd_neg_one _ hvC

/-- **`(-1, b)_w = -1`.** The algebra `[-1/2, b)_K ≅ (-1, b)_K` is ramified at every place `w`
of absolute norm `p`, unramified over a prime `p ≡ 3 (mod 4)`, when `v_p(b) = 1`. This is
`Wave3_TubeAndGate.NegOneQuaternionRamified`, word for word. -/
theorem negOneQuaternionRamified_proved :
    ∀ (K : Type) [Field K] [NumberField K] (b : ℚ) (p : ℕ) (w : External.Place K),
      p.Prime → p % 4 = 3 → UnramifiedAbove w p → Ideal.absNorm w.asIdeal = p →
      padicValRat p b = 1 → DaansRamified (-1 / 2 : K) (b : K) w := by
  intro K _ _ b p w hp hp4 hun hcard hb
  rintro ⟨x, y, hxy⟩
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp4
  have h2b : padicValRat p (2 * b) = 1 := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    rw [padicValRat.mul (by norm_num) hb0, hb]
    have : padicValRat p 2 = 0 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
      have : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      simp [padicValNat.eq_zero_of_not_dvd this]
    omega
  set C := algebraMap K (w.adicCompletion K) (((2 * b : ℚ)) : K) with hC
  have hvC : Valued.v C = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [hC, v_algebraMap]; exact valuation_ratCast w p hp hun _ h2b
  have ha : algebraMap K (w.adicCompletion K) (-1 / 2 : K) * 2 = -1 := by
    rw [← map_ofNat (algebraMap K (w.adicCompletion K)) 2, ← map_mul]
    rw [div_mul_cancel₀ _ (two_ne_zero)]; simp
  have hsum : x ^ 2 + (x + y) ^ 2 = C := by
    have : C = 2 * algebraMap K (w.adicCompletion K) (b : K) := by
      rw [hC, Rat.cast_mul, Rat.cast_ofNat, map_mul, map_ofNat]
    rw [this, hxy]; linear_combination (y ^ 2) * ha
  rcases le_total (Valued.v x) (Valued.v (x + y)) with hle | hle
  · exact sq_add_sq_ne w p hcard hp4 x (x + y) C hvC hle hsum
  · exact sq_add_sq_ne w p hcard hp4 (x + y) x C hvC hle (by rw [← hsum]; ring)

/-- The same statement as a closed `Prop`, matching
`Wave3_TubeAndGate.NegOneQuaternionRamified` by `exact`. -/
def NegOneQuaternionRamified : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (b : ℚ) (p : ℕ) (w : External.Place K),
    p.Prime → p % 4 = 3 → UnramifiedAbove w p → Ideal.absNorm w.asIdeal = p →
    padicValRat p b = 1 → DaansRamified (-1 / 2 : K) (b : K) w

theorem negOneQuaternionRamified : NegOneQuaternionRamified :=
  negOneQuaternionRamified_proved

end TotallyRealH10.Sec4_QuaternionRamification

#print axioms TotallyRealH10.Sec4_QuaternionRamification.negOneQuaternionRamified_proved
#print axioms TotallyRealH10.Sec4_QuaternionRamification.negOneQuaternionRamified
