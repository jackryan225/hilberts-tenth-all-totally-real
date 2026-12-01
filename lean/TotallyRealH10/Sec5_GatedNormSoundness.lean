import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Soundness of the gated determinant-norm test

This file formalizes the local valuation contradiction behind the gated test
`u = N_{A/K}(1 - Z)`.  The decisive point is that an odd valuation of `D`
cannot be cancelled by the square `u^2`, so the gate stays integral, and any
putative solution of

`(1 - c) * (s^4 - c^2) * (t^4 - c^2) = z^2`

with `c = 2D / (D + u^2)^2` is impossible at the place in question.
-/

namespace TotallyRealH10.Sec5_GatedNormSoundness

/-- An integer-valued nonarchimedean valuation, with the convention `v 0 = 0`.
All multiplicative and additive axioms are required only away from zero. -/
structure IntValuation (K : Type*) [Field K] where
  v : K → ℤ
  v_zero : v 0 = 0
  v_one : v 1 = 0
  v_mul : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  v_inv : ∀ {x : K}, x ≠ 0 → v x⁻¹ = -v x
  v_neg : ∀ x : K, v (-x) = v x
  v_add_eq_min : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v x ≠ v y →
    v (x + y) = min (v x) (v y)

/-- Integer parity predicate used for the exact valuation contradiction. -/
def IsEvenInt (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k

/-- Integer oddness predicate.  The odd valuation `A` is the source of the
non-cancellation in the local argument. -/
def IsOddInt (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k + 1

lemma evenInt_min {a b : ℤ} (ha : IsEvenInt a) (hb : IsEvenInt b) :
    IsEvenInt (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact ha
  · rw [min_eq_right h]
    exact hb

lemma oddInt_neg {n : ℤ} (h : IsOddInt n) : IsOddInt (-n) := by
  rcases h with ⟨k, hk⟩
  refine ⟨-k - 1, ?_⟩
  rw [hk]
  ring

lemma oddInt_add_even {a b : ℤ} (ha : IsOddInt a) (hb : IsEvenInt b) :
    IsOddInt (a + b) := by
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  refine ⟨k + l, ?_⟩
  rw [hk, hl]
  ring

lemma oddInt_ne_zero {n : ℤ} (h : IsOddInt n) : n ≠ 0 := by
  rcases h with ⟨k, hk⟩
  rw [hk]
  omega

lemma not_evenInt_oddInt (n : ℤ) : ¬ (IsEvenInt n ∧ IsOddInt n) := by
  rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  omega

variable {K : Type*} [Field K]

lemma val_pow (V : IntValuation K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    V.v (x ^ n) = (n : ℤ) * V.v x := by
  induction n with
  | zero =>
      simp [V.v_one]
  | succ n ih =>
      rw [pow_succ, V.v_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

lemma val_mul3 (V : IntValuation K) {x y z : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    V.v (x * y * z) = V.v x + V.v y + V.v z := by
  calc
    V.v (x * y * z) = V.v (x * y) + V.v z :=
      V.v_mul (mul_ne_zero hx hy) hz
    _ = (V.v x + V.v y) + V.v z := by
      rw [V.v_mul hx hy]
    _ = V.v x + V.v y + V.v z := rfl

lemma val_div (V : IntValuation K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    V.v (x / y) = V.v x - V.v y := by
  rw [div_eq_mul_inv, V.v_mul hx (inv_ne_zero hy), V.v_inv hy]
  ring

lemma val_sub_eq_min (V : IntValuation K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : V.v x ≠ V.v y) :
    V.v (x - y) = min (V.v x) (V.v y) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [sub_eq_add_neg,
    V.v_add_eq_min hx hny (by simpa [V.v_neg y] using hxy),
    V.v_neg y]

/-- The denominator `D + u^2` has the same odd valuation as `D`, because
`v(u^2)` is either `+∞` (the case `u = 0` here) or an even integer at least
`2A`, while `A` is positive. -/
theorem val_add_sq_gate
    (V : IntValuation K) (D u : K) (A : ℤ)
    (hD : V.v D = A) (hApos : 0 < A)
    (hu : u = 0 ∨ A ≤ V.v u) (hDne : D ≠ 0) :
    V.v (D + u ^ 2) = A ∧ D + u ^ 2 ≠ 0 := by
  rcases hu with hu0 | hu_ge
  · subst u
    constructor
    · simpa using hD
    · simpa using hDne
  · have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, V.v_zero] at hu_ge
      omega
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_ne
    have hu2_val : V.v (u ^ 2) = (2 : ℤ) * V.v u := val_pow V hu_ne 2
    have hdist : V.v D ≠ V.v (u ^ 2) := by
      rw [hD, hu2_val]
      intro h
      omega
    have hsum : V.v (D + u ^ 2) = A := by
      rw [V.v_add_eq_min hDne hu2_ne hdist, hD, hu2_val]
      have hle : A ≤ (2 : ℤ) * V.v u := by omega
      rw [min_eq_left hle]
    constructor
    · exact hsum
    · intro hzero
      have hvzero : V.v (D + u ^ 2) = 0 := by rw [hzero, V.v_zero]
      rw [hsum] at hvzero
      omega

/-- Exact valuation of the gate parameter
`c = 2D / (D + u^2)^2`:

`v(c) = -A` and hence also `v(1 - c) = -A`.

The hypothesis `v(2) = 0` is the odd-residue hypothesis used at the place. -/
theorem val_gated_c
    (V : IntValuation K) (D u : K) (A : ℤ)
    (hD : V.v D = A)
    (hApos : 0 < A)
    (_hAodd : IsOddInt A)
    (hu : u = 0 ∨ A ≤ V.v u)
    (h2 : V.v (2 : K) = 0)
    (h2ne : (2 : K) ≠ 0)
    (hDne : D ≠ 0)
    (c : K) (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    V.v c = -A ∧ V.v (1 - c) = -A := by
  have hgate := val_add_sq_gate V D u A hD hApos hu hDne
  have hDpu : V.v (D + u ^ 2) = A := hgate.1
  have hDpu_ne : D + u ^ 2 ≠ 0 := hgate.2
  have hden_ne : (D + u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hDpu_ne
  have hden_val : V.v ((D + u ^ 2) ^ 2) = 2 * A := by
    simpa [hDpu] using val_pow V hDpu_ne 2
  have hc_val : V.v c = -A := by
    rw [hc]
    rw [val_div V (mul_ne_zero h2ne hDne) hden_ne]
    rw [V.v_mul h2ne hDne, h2, hD, hden_val]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, V.v_zero] at hc_val
    omega
  have hnc_ne : -c ≠ 0 := neg_ne_zero.mpr hc_ne
  have hdist1c : V.v (1 : K) ≠ V.v (-c) := by
    rw [V.v_one, V.v_neg, hc_val]
    omega
  have h1c_val : V.v (1 - c) = -A := by
    rw [sub_eq_add_neg, V.v_add_eq_min one_ne_zero hnc_ne hdist1c]
    rw [V.v_one, V.v_neg, hc_val]
    rw [min_eq_right (by omega : -A ≤ (0 : ℤ))]
  exact ⟨hc_val, h1c_val⟩

/-- The gate `W = D / (D + Y^2)`. -/
def gatedW (D Y : K) : K := D / (D + Y ^ 2)

/-- For every lift `Y` with `Y ≠ 0`, the gate `D/(D + Y^2)` is integral at the
place: `v(W) ≥ 0`.  This is the `W_i, 1-W_i ∈ O_J` statement, including the
fact that the oddness of `A = v(D)` prevents cancellation with `v(Y^2)`. -/
theorem gatedW_val_nonneg
    (V : IntValuation K) (D Y : K) (A : ℤ)
    (hD : V.v D = A)
    (_hApos : 0 < A)
    (hAodd : IsOddInt A)
    (hDne : D ≠ 0)
    (hDYne : D + Y ^ 2 ≠ 0) :
    0 ≤ V.v (gatedW D Y) := by
  classical
  by_cases hY : Y = 0
  · subst Y
    have hW : gatedW D 0 = 1 := by
      rw [gatedW]
      simp only [pow_two, mul_zero, add_zero]
      exact div_self hDne
    simp [hW, V.v_one]
  · have hY2_ne : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
    have hY2_val : V.v (Y ^ 2) = (2 : ℤ) * V.v Y := val_pow V hY 2
    have hdist : V.v D ≠ V.v (Y ^ 2) := by
      rw [hD, hY2_val]
      intro h
      rcases hAodd with ⟨k, hk⟩
      omega
    have hsum : V.v (D + Y ^ 2) = min A ((2 : ℤ) * V.v Y) := by
      rw [V.v_add_eq_min hDne hY2_ne hdist, hD, hY2_val]
    have hwval : V.v (gatedW D Y) = A - min A ((2 : ℤ) * V.v Y) := by
      rw [gatedW, val_div V hDne hDYne, hD, hsum]
    rw [hwval]
    have hminle : min A ((2 : ℤ) * V.v Y) ≤ A :=
      min_le_left A ((2 : ℤ) * V.v Y)
    omega

/-- In the failing local component, where some lift has `v(Y) ≤ 0` and `Y ≠ 0`,
the gate satisfies the stronger bound `v(W) ≥ A`.  This is the key local
divisibility `W_i ∈ ϖ_w^A O_{J_0}`. -/
theorem gatedW_val_ge_of_nonpos
    (V : IntValuation K) (D Y : K) (A : ℤ)
    (hD : V.v D = A)
    (hApos : 0 < A)
    (hAodd : IsOddInt A)
    (hDne : D ≠ 0)
    (hDYne : D + Y ^ 2 ≠ 0)
    (hYne : Y ≠ 0)
    (hYle : V.v Y ≤ 0) :
    A ≤ V.v (gatedW D Y) := by
  have hY2_ne : Y ^ 2 ≠ 0 := pow_ne_zero 2 hYne
  have hY2_val : V.v (Y ^ 2) = (2 : ℤ) * V.v Y := val_pow V hYne 2
  have hdist : V.v D ≠ V.v (Y ^ 2) := by
    rw [hD, hY2_val]
    intro h
    rcases hAodd with ⟨k, hk⟩
    omega
  have hsum : V.v (D + Y ^ 2) = min A ((2 : ℤ) * V.v Y) := by
    rw [V.v_add_eq_min hDne hY2_ne hdist, hD, hY2_val]
  have hwval : V.v (gatedW D Y) = A - min A ((2 : ℤ) * V.v Y) := by
    rw [gatedW, val_div V hDne hDYne, hD, hsum]
  rw [hwval]
  have hmin : min A ((2 : ℤ) * V.v Y) = (2 : ℤ) * V.v Y :=
    min_eq_right (by omega)
  rw [hmin]
  omega

/-- Once the gate has valuation at least `A > 0`, its complement `1 - W` is a
unit, so `v(1 - W) = 0`.  This is the simultaneous integrality of `1 - W_i`. -/
theorem one_sub_gatedW_val_zero
    (V : IntValuation K) (D Y : K) (A : ℤ)
    (hApos : 0 < A)
    (hW : A ≤ V.v (gatedW D Y)) :
    V.v (1 - gatedW D Y) = 0 := by
  have hWpos : 0 < V.v (gatedW D Y) := by omega
  have hWne : gatedW D Y ≠ 0 := by
    intro hzero
    have hvzero : V.v (gatedW D Y) = 0 := by rw [hzero, V.v_zero]
    omega
  have hdist : V.v (1 : K) ≠ V.v (-(gatedW D Y)) := by
    rw [V.v_one, V.v_neg]
    omega
  rw [sub_eq_add_neg,
    V.v_add_eq_min one_ne_zero (neg_ne_zero.mpr hWne) hdist]
  rw [V.v_one, V.v_neg]
  rw [min_eq_left (by omega : (0 : ℤ) ≤ V.v (gatedW D Y))]

/-- Exact parity of `s^4 - c^2` when `v(c) = -A` and `A` is odd.

The valuation is always even and nonzero.  If `s = 0`, it equals `-2A`.
If `s ≠ 0`, then `v(s^4) ≡ 0 (mod 4)` while `v(c^2) = -2A ≡ 2 (mod 4)`,
so there is no cancellation and the valuation is `min(4v(s), -2A)`. -/
theorem val_fourth_sub_sq
    (V : IntValuation K) (c s : K) (A : ℤ)
    (hApos : 0 < A)
    (hAodd : IsOddInt A)
    (hc_val : V.v c = -A) :
    IsEvenInt (V.v (s ^ 4 - c ^ 2)) ∧ V.v (s ^ 4 - c ^ 2) ≠ 0 := by
  classical
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, V.v_zero] at hc_val
    omega
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hc2_val : V.v (c ^ 2) = (2 : ℤ) * V.v c := val_pow V hc_ne 2
  by_cases hs : s = 0
  · subst s
    have hz4 : (0 : K) ^ 4 = 0 := by norm_num
    have hcalc : V.v ((0 : K) ^ 4 - c ^ 2) = (2 : ℤ) * (-A) := by
      calc
        V.v ((0 : K) ^ 4 - c ^ 2) = V.v (-(c ^ 2)) := by
          rw [hz4, zero_sub]
        _ = V.v (c ^ 2) := V.v_neg (c ^ 2)
        _ = (2 : ℤ) * V.v c := val_pow V hc_ne 2
        _ = (2 : ℤ) * (-A) := by rw [hc_val]
    constructor
    · rw [hcalc]
      exact ⟨-A, rfl⟩
    · rw [hcalc]
      omega
  · have hs4_ne : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
    have hs4_val : V.v (s ^ 4) = (4 : ℤ) * V.v s := val_pow V hs 4
    have hdist : V.v (s ^ 4) ≠ V.v (c ^ 2) := by
      rw [hs4_val, hc2_val, hc_val]
      intro h
      rcases hAodd with ⟨k, hk⟩
      omega
    have hcalc : V.v (s ^ 4 - c ^ 2) =
        min ((4 : ℤ) * V.v s) ((2 : ℤ) * (-A)) := by
      rw [val_sub_eq_min V hs4_ne hc2_ne hdist, hs4_val, hc2_val, hc_val]
    constructor
    · rw [hcalc]
      apply evenInt_min
      · exact ⟨2 * V.v s, by ring⟩
      · exact ⟨-A, rfl⟩
    · rw [hcalc]
      have hneg : (2 : ℤ) * (-A) ≠ 0 := by omega
      by_cases hle : (4 : ℤ) * V.v s ≤ (2 : ℤ) * (-A)
      · rw [min_eq_left hle]
        intro hzero
        omega
      · have hge : (2 : ℤ) * (-A) ≤ (4 : ℤ) * V.v s :=
          le_of_lt (lt_of_not_ge hle)
        rw [min_eq_right hge]
        exact hneg

/-- Exact local valuation contradiction.

Assume `v(D) = A` is odd and positive, and that the gated determinant norm
satisfies `v(u) ≥ A` (or `u = 0`, the `+∞` case).  Then for
`c = 2D/(D + u^2)^2` there are no `s t z` with

`(1 - c)(s^4 - c^2)(t^4 - c^2) = z^2`.

Indeed the left side has odd valuation `-A`, while the right side is a square
and hence has even valuation (including valuation `0` when `z = 0`). -/
theorem no_local_rational_solution
    (V : IntValuation K) (D u : K) (A : ℤ)
    (hD : V.v D = A)
    (hApos : 0 < A)
    (hAodd : IsOddInt A)
    (hu : u = 0 ∨ A ≤ V.v u)
    (h2 : V.v (2 : K) = 0)
    (h2ne : (2 : K) ≠ 0)
    (hDne : D ≠ 0)
    (c : K) (hc : c = 2 * D / (D + u ^ 2) ^ 2)
    (s t z : K)
    (hEq : (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2) :
    False := by
  have hcvals :=
    val_gated_c V D u A hD hApos hAodd hu h2 h2ne hDne c hc
  have hc_val : V.v c = -A := hcvals.1
  have h1c_val : V.v (1 - c) = -A := hcvals.2
  have hcs := val_fourth_sub_sq V c s A hApos hAodd hc_val
  have hct := val_fourth_sub_sq V c t A hApos hAodd hc_val
  have h1c_ne : 1 - c ≠ 0 := by
    intro hzero
    have hvzero : V.v (1 - c) = 0 := by rw [hzero, V.v_zero]
    rw [h1c_val] at hvzero
    omega
  have hs_ne : s ^ 4 - c ^ 2 ≠ 0 := by
    intro hzero
    have hvzero : V.v (s ^ 4 - c ^ 2) = 0 := by rw [hzero, V.v_zero]
    exact hcs.2 hvzero
  have ht_ne : t ^ 4 - c ^ 2 ≠ 0 := by
    intro hzero
    have hvzero : V.v (t ^ 4 - c ^ 2) = 0 := by rw [hzero, V.v_zero]
    exact hct.2 hvzero
  have hprodval : V.v ((1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2)) =
      V.v (1 - c) + V.v (s ^ 4 - c ^ 2) + V.v (t ^ 4 - c ^ 2) := by
    rw [V.v_mul (mul_ne_zero h1c_ne hs_ne) ht_ne,
      V.v_mul h1c_ne hs_ne]
  have hzv : V.v (z ^ 2) =
      V.v (1 - c) + V.v (s ^ 4 - c ^ 2) + V.v (t ^ 4 - c ^ 2) := by
    rw [← hEq]
    exact hprodval
  have hodd1c : IsOddInt (V.v (1 - c)) := by
    rw [h1c_val]
    exact oddInt_neg hAodd
  have hoddprod : IsOddInt
      (V.v (1 - c) + V.v (s ^ 4 - c ^ 2) + V.v (t ^ 4 - c ^ 2)) :=
    oddInt_add_even (oddInt_add_even hodd1c hcs.1) hct.1
  have hright_ne :
      V.v (1 - c) + V.v (s ^ 4 - c ^ 2) + V.v (t ^ 4 - c ^ 2) ≠ 0 :=
    oddInt_ne_zero hoddprod
  have hz2_ne : z ^ 2 ≠ 0 := by
    intro hzero
    have hvzero : V.v (z ^ 2) = 0 := by rw [hzero, V.v_zero]
    rw [hzv] at hvzero
    exact hright_ne hvzero
  have hz_ne : z ≠ 0 := by
    intro hz
    apply hz2_ne
    rw [hz]
    norm_num
  have hz_even : IsEvenInt (V.v (z ^ 2)) := by
    rw [val_pow V hz_ne 2]
    exact ⟨V.v z, rfl⟩
  have hright_even : IsEvenInt
      (V.v (1 - c) + V.v (s ^ 4 - c ^ 2) + V.v (t ^ 4 - c ^ 2)) := by
    rw [← hzv]
    exact hz_even
  exact (not_evenInt_oddInt _) ⟨hright_even, hoddprod⟩

/-- Soundness of the gated determinant-norm test at one local component.

The hypothesis `hu : u = 0 ∨ A ≤ V.v u` is precisely the output of the
determinant-norm divisibility argument for `u = N_{A/K}(1 - Z)` obtained from
the failing input.  The theorem shows that no rational witnesses can satisfy
the Bhargava--Burungale equation at that place. -/
theorem gated_determinant_norm_test_sound
    (V : IntValuation K) (D u : K) (A : ℤ)
    (hD : V.v D = A)
    (hApos : 0 < A)
    (hAodd : IsOddInt A)
    (hu : u = 0 ∨ A ≤ V.v u)
    (h2 : V.v (2 : K) = 0)
    (h2ne : (2 : K) ≠ 0)
    (hDne : D ≠ 0)
    (c : K) (hc : c = 2 * D / (D + u ^ 2) ^ 2) :
    ¬ ∃ (s t z : K),
      (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2 := by
  rintro ⟨s, t, z, hEq⟩
  exact no_local_rational_solution
    V D u A hD hApos hAodd hu h2 h2ne hDne c hc s t z hEq

end TotallyRealH10.Sec5_GatedNormSoundness
