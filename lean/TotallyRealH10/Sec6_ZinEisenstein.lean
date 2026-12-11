import TotallyRealH10.ExternalInputs
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Section 6 — Proposition 6.3: `ℤ` is positive-existentially definable in `ℤ[ζ₃]`

Unconditional, pure-Mathlib formalization of Proposition `prop:denef-lipshitz` of
`paper/totally-real-h10.tex` (Hasse unit index and Pell integrality over `R = ℤ[ζ₃]`),
items (2) and (3).

* `pell_unit_in_Z`: every solution `(x, y) ∈ R²` of `x² - 2y² = 1` lies in `ℤ²`.
  Proof: writing `x = (A + b√-3)/2`, `y = (C + d√-3)/2` and `N := b² - 2d²`, the Pell
  equation becomes `A² - 2C² = 4 + 3N`, `Ab = 2Cd`; multiplicativity of the norm of
  `ℤ[√2]` gives `(4 + 3N)·N = -2(Ad - Cb)² ≤ 0`, so `N ∈ {-1, 0}`; `N = -1` is
  impossible by parity and `N = 0` forces `b = d = 0` (irrationality of `√2`).
  This is the elementary shadow of the Hasse unit index `Q(ℚ(√2, √-3)) = 1`.
* `IsRationalIntPE`: an explicit positive-existential ring formula over `R`
  (only `+`, `*`, `=`, integer constants, `∃` over `R`, `∨`, `∧`).
  The non-vanishing `y ≠ 0` of the paper is expressed positively by Denef's trick
  `∃ a b c, y·a = (2b - 1)(3c - 1)`.
* `isRationalIntPE_iff`: `IsRationalIntPE z ↔ ∃ n : ℤ, z = n` (soundness and completeness,
  including the congruence `v_k ≡ k (mod 4y²)` for the Pell sequence
  `(1 + 4y² + 2xy√2)^k = u_k + 2xy v_k √2`, proved by induction from the recurrence
  `u_{k+1} = A u_k + D v_k`, `v_{k+1} = u_k + A v_k` with `A ≡ 1`, `D ≡ 0 (mod 4y²)`,
  and the norm bound `¾ b² ≤ N(z) ≤ y²`). Completeness obtains the first Pell solution with
  `z ∣ y`, `y ≠ 0` from Mathlib's `Pell.exists_of_not_isSquare` applied to `d = 2z²`.
-/

namespace TotallyRealH10.Sec6_ZinEisenstein

open TotallyRealH10 TotallyRealH10.EisensteinInt

local notation "R" => EisensteinInt

/-! ## Coordinate lemmas -/

lemma two_re : (2 : R).re = 2 := rfl
lemma two_im : (2 : R).im = 0 := rfl
lemma three_re : (3 : R).re = 3 := rfl
lemma three_im : (3 : R).im = 0 := rfl

lemma intCast_re' (n : ℤ) : ((n : R)).re = n := rfl
lemma intCast_im' (n : ℤ) : ((n : R)).im = 0 := rfl

lemma eq_intCast_iff (z : R) (n : ℤ) : z = (n : R) ↔ z.re = n ∧ z.im = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]

lemma exists_intCast_iff (z : R) : (∃ n : ℤ, z = (n : R)) ↔ z.im = 0 := by
  constructor
  · rintro ⟨n, rfl⟩; rfl
  · intro h; exact ⟨z.re, (eq_intCast_iff z z.re).2 ⟨rfl, h⟩⟩

lemma sq_re (x : R) : (x ^ 2).re = x.re * x.re - x.im * x.im := by
  rw [pow_two]; rfl
lemma sq_im (x : R) : (x ^ 2).im = x.re * x.im + x.im * x.re - x.im * x.im := by
  rw [pow_two]; rfl

lemma intCast_mul_re (n : ℤ) (w : R) : ((n : R) * w).re = n * w.re := by
  simp [mul_re]
lemma intCast_mul_im (n : ℤ) (w : R) : ((n : R) * w).im = n * w.im := by
  simp [mul_im]

/-- The integer cast into `R` is a ring hom; we use `Int.cast` lemmas through it. -/
lemma cast_eq (n : ℤ) : (Int.castRingHom R n) = (n : R) := rfl

/-! ## The Eisenstein norm -/

/-- `N(a + bω) = a² - ab + b²`. -/
def nrm (z : R) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

lemma nrm_mul (z w : R) : nrm (z * w) = nrm z * nrm w := by
  simp only [nrm, mul_re, mul_im]; ring

lemma four_nrm (z : R) : 4 * nrm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  unfold nrm; ring

lemma nrm_nonneg (z : R) : 0 ≤ nrm z := by
  have := four_nrm z; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma eq_zero_of_nrm_eq_zero (z : R) (h : nrm z = 0) : z = 0 := by
  have h4 := four_nrm z
  have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have hre : z.re = 0 := by
    rw [him] at h4; nlinarith [sq_nonneg (2 * z.re)]
  ext <;> simp [hre, him]

lemma nrm_intCast (n : ℤ) : nrm (n : R) = n ^ 2 := by
  simp [nrm]

/-! ## Irrationality of `√2` in the form `r² = 2s² ⇒ s = 0` -/

lemma eq_zero_of_sq_eq_two_mul_sq_aux :
    ∀ (n : ℕ) (r s : ℤ), s.natAbs ≤ n → r ^ 2 = 2 * s ^ 2 → s = 0 := by
  intro n
  induction n with
  | zero => intro r s hs _; omega
  | succ n ih =>
    intro r s hs h
    have hr : Even r := by
      have : Even (r ^ 2) := ⟨s ^ 2, by rw [h]; ring⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨r', rfl⟩ := hr
    have h' : s ^ 2 = 2 * r' ^ 2 := by nlinarith
    have hs2 : Even s := by
      have : Even (s ^ 2) := ⟨r' ^ 2, by rw [h']; ring⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨s', rfl⟩ := hs2
    have h'' : r' ^ 2 = 2 * s' ^ 2 := by nlinarith
    have : s' = 0 := ih r' s' (by omega) h''
    omega

lemma eq_zero_of_sq_eq_two_mul_sq {r s : ℤ} (h : r ^ 2 = 2 * s ^ 2) : s = 0 :=
  eq_zero_of_sq_eq_two_mul_sq_aux _ r s le_rfl h

lemma not_isSquare_two_mul_sq {n : ℤ} (hn : n ≠ 0) : ¬ IsSquare (2 * n ^ 2) := by
  rintro ⟨r, hr⟩
  exact hn (eq_zero_of_sq_eq_two_mul_sq (r := r) (by rw [hr]; ring))

/-! ## Proposition 6.3 (2): Pell integrality over `ℤ[ζ₃]` -/

/-- The integer core of Pell integrality: if `x = a + bω`, `y = c + dω` solve
`x² - 2y² = 1` coordinatewise, then `b = d = 0`. -/
lemma pell_coords (a b c d : ℤ)
    (h1 : a * a - b * b - 2 * (c * c - d * d) = 1)
    (h2 : a * b + b * a - b * b - 2 * (c * d + d * c - d * d) = 0) :
    b = 0 ∧ d = 0 := by
  set N := b ^ 2 - 2 * d ^ 2 with hN
  set T := (2 * a - b) * d - (2 * c - d) * b with hT
  have key : (4 + 3 * N) * N = -2 * T ^ 2 := by
    rw [hN, hT]
    linear_combination (-4 * (b ^ 2 - 2 * d ^ 2)) * h1
      + (2 * a * b - b ^ 2 - 4 * c * d + 2 * d ^ 2 + 2 * (b ^ 2 - 2 * d ^ 2)) * h2
  have hle : (4 + 3 * N) * N ≤ 0 := by rw [key]; nlinarith [sq_nonneg T]
  have hN0 : N = 0 ∨ N = -1 := by
    rcases lt_trichotomy N 0 with h | h | h
    · right
      by_contra hne
      have : N ≤ -2 := by omega
      nlinarith
    · left; exact h
    · exfalso; nlinarith
  rcases hN0 with h0 | h0
  · have hd : d = 0 := eq_zero_of_sq_eq_two_mul_sq (r := b) (by rw [hN] at h0; linarith)
    subst hd
    have : b ^ 2 = 0 := by rw [hN] at h0; linarith
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this, rfl⟩
  · exfalso
    rw [h0] at key
    have : 2 * T ^ 2 = 1 := by linarith
    omega

/-- **Proposition 6.3 (2).** Every solution `(x, y) ∈ ℤ[ζ₃]²` of `x² - 2y² = 1`
lies in `ℤ²`. -/
theorem pell_unit_in_Z (x y : EisensteinInt) (h : x ^ 2 - 2 * y ^ 2 = 1) :
    (∃ a : ℤ, x = (a : EisensteinInt)) ∧ (∃ b : ℤ, y = (b : EisensteinInt)) := by
  have hre := congrArg EisensteinInt.re h
  have him := congrArg EisensteinInt.im h
  simp only [sub_re, sub_im, mul_re, mul_im, sq_re, sq_im, two_re, two_im, one_re,
    one_im] at hre him
  have h1 : x.re * x.re - x.im * x.im - 2 * (y.re * y.re - y.im * y.im) = 1 := by
    linarith
  have h2 : x.re * x.im + x.im * x.re - x.im * x.im
      - 2 * (y.re * y.im + y.im * y.re - y.im * y.im) = 0 := by linarith
  obtain ⟨hb, hd⟩ := pell_coords _ _ _ _ h1 h2
  exact ⟨(exists_intCast_iff x).2 hb, (exists_intCast_iff y).2 hd⟩

/-! ## Positive-existential non-vanishing (Denef's trick) -/

lemma two_mul_sub_one_ne_zero (b : R) : 2 * b - 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [sub_re, mul_re, two_re, two_im, one_re, zero_re] at this
  omega

lemma three_mul_sub_one_ne_zero (c : R) : 3 * c - 1 ≠ 0 := by
  intro h
  have := congrArg EisensteinInt.re h
  simp only [sub_re, mul_re, three_re, three_im, one_re, zero_re] at this
  omega

lemma ne_zero_of_denef {y a b c : R} (h : y * a = (2 * b - 1) * (3 * c - 1)) : y ≠ 0 := by
  rintro rfl
  rw [zero_mul] at h
  have hn := congrArg nrm h.symm
  rw [nrm_mul] at hn
  have h0 : nrm (0 : R) = 0 := by simp [nrm]
  rw [h0] at hn
  rcases mul_eq_zero.mp hn with h' | h'
  · exact two_mul_sub_one_ne_zero b (eq_zero_of_nrm_eq_zero _ h')
  · exact three_mul_sub_one_ne_zero c (eq_zero_of_nrm_eq_zero _ h')

/-- Every nonzero integer divides some `(2b - 1)(3c - 1)` with `b, c ∈ ℤ`. -/
lemma denef_int {Y : ℤ} (hY : Y ≠ 0) :
    ∃ a b c : ℤ, Y * a = (2 * b - 1) * (3 * c - 1) := by
  obtain ⟨k, m, ⟨j, hj⟩, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hY)
  obtain ⟨t, ht⟩ : (3 : ℤ) ∣ 4 ^ k - 1 := by
    have := sub_dvd_pow_sub_pow (4 : ℤ) 1 k
    simpa using this
  have h4 : (4 : ℤ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hcast : (Y.natAbs : ℤ) = 2 ^ k * (2 * j + 1) := by
    rw [hkm, hj]; push_cast; ring
  rcases Int.natAbs_eq Y with hY' | hY'
  · refine ⟨-(2 ^ k), j + 1, -t, ?_⟩
    rw [hY', hcast]
    linear_combination (2 * (j : ℤ) + 1) * h4 - (2 * (j : ℤ) + 1) * ht
  · refine ⟨2 ^ k, j + 1, -t, ?_⟩
    rw [hY', hcast]
    linear_combination (2 * (j : ℤ) + 1) * h4 - (2 * (j : ℤ) + 1) * ht

/-! ## Pell sequence and the congruence `v_k ≡ k (mod A - 1)` -/

/-- `(A + B√2)^k = u_k + B v_k √2`, encoded with `D = 2B²`:
`u_{k+1} = A u_k + D v_k`, `v_{k+1} = u_k + A v_k`. -/
def pellSeq (A D : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (A * (pellSeq A D k).1 + D * (pellSeq A D k).2,
              (pellSeq A D k).1 + A * (pellSeq A D k).2)

lemma pellSeq_norm (A D : ℤ) (hAD : A ^ 2 - D = 1) (k : ℕ) :
    (pellSeq A D k).1 ^ 2 - D * (pellSeq A D k).2 ^ 2 = 1 := by
  induction k with
  | zero => simp [pellSeq]
  | succ k ih =>
    simp only [pellSeq]
    set u := (pellSeq A D k).1
    set v := (pellSeq A D k).2
    linear_combination ih + (u ^ 2 - D * v ^ 2) * hAD

lemma pellSeq_cong (A D : ℤ) (hAD : A ^ 2 - D = 1) (k : ℕ) :
    (A - 1) ∣ (pellSeq A D k).1 - 1 ∧ (A - 1) ∣ (pellSeq A D k).2 - k := by
  induction k with
  | zero => simp [pellSeq]
  | succ k ih =>
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih
    simp only [pellSeq]
    set u := (pellSeq A D k).1
    set v := (pellSeq A D k).2
    have hD : D = (A - 1) * (A + 1) := by linear_combination -hAD
    constructor
    · exact ⟨A * p + 1 + (A + 1) * v, by rw [hD]; linear_combination A * hp⟩
    · exact ⟨p + v + q, by push_cast; linear_combination hp + hq⟩

/-! ## Proposition 6.3 (3): positive-existential definition of `ℤ` in `ℤ[ζ₃]` -/

/-- **Genuine positive-existential definition of `ℤ ⊂ ℤ[ζ₃]`** (ring language only):
`z = 0`, or there are `x y q u v w a b c ∈ R` with
`x² - 2y² = 1`, `y·a = (2b - 1)(3c - 1)` (i.e. `y ≠ 0`), `y = z q`,
`u² - 2(2xyv)² = 1`, and `z - v = 4y²w`. -/
def IsRationalIntPE (z : EisensteinInt) : Prop :=
  z = 0 ∨
  ∃ x y q u v w a b c : EisensteinInt,
    x ^ 2 - 2 * y ^ 2 = 1 ∧
    y * a = (2 * b - 1) * (3 * c - 1) ∧
    y = z * q ∧
    u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1 ∧
    z - v = 4 * y ^ 2 * w

/-- Soundness of the second branch. -/
lemma sound {z x y q u v w a b c : R}
    (hP : x ^ 2 - 2 * y ^ 2 = 1) (hD : y * a = (2 * b - 1) * (3 * c - 1))
    (hq : y = z * q) (hP2 : u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1)
    (hw : z - v = 4 * y ^ 2 * w) : z.im = 0 := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := pell_unit_in_Z x y hP
  have hY : Y ≠ 0 := by
    rintro rfl; exact ne_zero_of_denef hD rfl
  have hXY : X ^ 2 = 1 + 2 * Y ^ 2 := by
    have := congrArg EisensteinInt.re hP
    simp only [sub_re, mul_re, sq_re, two_re, two_im, intCast_re', intCast_im',
      one_re] at this
    linarith
  have hX : X ≠ 0 := by rintro rfl; nlinarith [sq_nonneg Y]
  -- `v` is an integer
  obtain ⟨_, ⟨T, hT⟩⟩ := pell_unit_in_Z u _ hP2
  have hv : v.im = 0 := by
    have h2 : (2 * (X : R) * (Y : R) * v) = ((2 * X * Y : ℤ) : R) * v := by
      push_cast; ring
    have := congrArg EisensteinInt.im hT
    rw [h2, intCast_mul_im, intCast_im'] at this
    have h2XY : 2 * X * Y ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left h2XY
  -- norm bound
  have hnrm : nrm z ≤ Y ^ 2 := by
    have := congrArg nrm hq
    rw [nrm_mul, nrm_intCast] at this
    have hq0 : nrm q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact hY (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    have hq1 : 1 ≤ nrm q := by have := nrm_nonneg q; omega
    nlinarith [nrm_nonneg z]
  have h34 : 3 * z.im ^ 2 ≤ 4 * Y ^ 2 := by
    have := four_nrm z; nlinarith [sq_nonneg (2 * z.re - z.im)]
  -- divisibility of the `ω`-coordinate by `4Y²`
  have hdiv : z.im = 4 * Y ^ 2 * w.im := by
    have h4 : (4 * (Y : R) ^ 2 * w) = ((4 * Y ^ 2 : ℤ) : R) * w := by push_cast; ring
    have := congrArg EisensteinInt.im hw
    rw [h4, intCast_mul_im, sub_im, hv, sub_zero] at this
    exact this
  rw [hdiv] at h34 ⊢
  have hY1 : 1 ≤ Y ^ 2 := by
    have : 0 < Y ^ 2 := by positivity
    omega
  by_contra hne
  have hk : w.im ≠ 0 := by
    intro h0; apply hne; rw [h0, mul_zero]
  have hk1 : 1 ≤ w.im ^ 2 := by
    have : 0 < w.im ^ 2 := by positivity
    omega
  nlinarith [mul_le_mul hY1 hk1 (by norm_num) (by positivity)]

/-- Completeness for a nonzero integer: integer witnesses. -/
lemma complete_int {n : ℤ} (hn : n ≠ 0) :
    ∃ X Y W U V w a b c : ℤ,
      X ^ 2 - 2 * Y ^ 2 = 1 ∧
      Y * a = (2 * b - 1) * (3 * c - 1) ∧
      Y = n * W ∧
      U ^ 2 - 2 * (2 * X * Y * V) ^ 2 = 1 ∧
      n - V = 4 * Y ^ 2 * w := by
  -- first Pell solution with `n ∣ y`, `y ≠ 0`
  obtain ⟨X, W, hXW, hW⟩ :=
    Pell.exists_of_not_isSquare (d := 2 * n ^ 2) (by positivity) (not_isSquare_two_mul_sq hn)
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = n * W := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by rw [hYdef]; exact mul_ne_zero hn hW
  have hXY : X ^ 2 - 2 * Y ^ 2 = 1 := by rw [hYdef]; linear_combination hXW
  obtain ⟨a, b, c, hden⟩ := denef_int hY
  -- second Pell sequence with `A = 1 + 4Y²`, `D = 2(2XY)²`
  have hAD : (1 + 4 * Y ^ 2) ^ 2 - 2 * (2 * X * Y) ^ 2 = 1 := by
    linear_combination (-8 * Y ^ 2) * hXY
  have hU := pellSeq_norm _ _ hAD n.natAbs
  obtain ⟨-, ⟨r, hr⟩⟩ := pellSeq_cong _ _ hAD n.natAbs
  set U := (pellSeq (1 + 4 * Y ^ 2) (2 * (2 * X * Y) ^ 2) n.natAbs).1
  set V0 := (pellSeq (1 + 4 * Y ^ 2) (2 * (2 * X * Y) ^ 2) n.natAbs).2
  rcases Int.natAbs_eq n with hn' | hn'
  · refine ⟨X, Y, W, U, V0, -r, a, b, c, hXY, hden, hYdef, ?_, ?_⟩
    · linear_combination hU
    · rw [hn']; linear_combination -hr
  · refine ⟨X, Y, W, U, -V0, r, a, b, c, hXY, hden, hYdef, ?_, ?_⟩
    · linear_combination hU
    · rw [hn']; linear_combination hr

/-- **Proposition 6.3 (3).** The positive-existential formula `IsRationalIntPE`
defines exactly `ℤ ⊂ ℤ[ζ₃]`. -/
theorem isRationalIntPE_iff (z : EisensteinInt) :
    IsRationalIntPE z ↔ ∃ n : ℤ, z = (n : EisensteinInt) := by
  constructor
  · rintro (rfl | ⟨x, y, q, u, v, w, a, b, c, h1, h2, h3, h4, h5⟩)
    · exact ⟨0, by ext <;> rfl⟩
    · exact (exists_intCast_iff z).2 (sound h1 h2 h3 h4 h5)
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0
    · left; subst hn; ext <;> rfl
    · right
      obtain ⟨X, Y, W, U, V, w, a, b, c, h1, h2, h3, h4, h5⟩ := complete_int hn
      refine ⟨X, Y, W, U, V, w, a, b, c, ?_, ?_, ?_, ?_, ?_⟩
      · have := congrArg (Int.cast : ℤ → R) h1; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h2; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h3; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h4; push_cast at this; exact this
      · have := congrArg (Int.cast : ℤ → R) h5; push_cast at this; exact this

end TotallyRealH10.Sec6_ZinEisenstein

