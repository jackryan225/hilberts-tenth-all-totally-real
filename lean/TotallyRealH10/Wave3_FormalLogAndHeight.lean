import TotallyRealH10.External
import TotallyRealH10.Sec2_CMAction
import TotallyRealH10.Sec2_SelmerLinearAlgebra
import TotallyRealH10.Sec5_MahlerLiftGenuine
import TotallyRealH10.Sec6_TruncatedLog
import TotallyRealH10.Sec6_SquaringSoundness
import TotallyRealH10.Sec7_NumeratorIdealNorm

set_option autoImplicit false

/-!
# Wave 3 (L3b): formal logarithm and Néron–Tate height bridges

Everything here is proved from the frozen interface `External.ExternalInputs` and Mathlib,
with no proof holes and no custom axioms.

1. **CM canonical height.** From `X.classical.neronTate` on `y² + By = x³` over a number
   field `F` with `ζ² + ζ + 1 = 0`:
   * `genuineWeilHeight F (ζ * x) = genuineWeilHeight F x` (`weilHeight_mul_cube_root_of_unity`);
   * any parallelogram-law function within bounded distance of `½ h(x)` is `[ζ]`-invariant
     (`cm_invariant_of_parallelogram`, the uniqueness argument `g(2ⁿP) = 4ⁿ g(P)`);
   * `ĥ(a P + b [ζ]P) = (a² - ab + b²) ĥ(P)` (`cm_neronTate_norm_scaling`);
   * the Theorem 6.2 height contradiction `delta_eq_zero_of_neronTate_and_mahler`.
2. **Formal-group depth (Theorem 7.1).** From `X.classical.formalLog`:
   soundness (`formal_mul_soundness`: integrality of `(t(nW) - x t(W))/t(W)²` forces
   `ord_w(x - n) ≥ ord_w(t(W))`), completeness at `x = n` (`formal_mul_completeness`), and
   the assembled squeeze `formal_mul_depth_and_completeness`.
3. **Truncated formal-log ratio.** `formalLog_zsmul` (the formal logarithm is `ℤ`-linear on
   the kernel of reduction) and `formal_log_ratio_congruence`
   (`f_e(t(aW)) / f_e(t(W)) ≡ a (mod π^e)`, via `Sec6_TruncatedLog`).
-/

namespace TotallyRealH10.Wave3_FormalLogAndHeight

open WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open TotallyRealH10.External
open TotallyRealH10.Sec2_MarkedCurvePoints (model scale scale_some model_isElliptic)
open TotallyRealH10.Sec2_SelmerLinearAlgebra (eisensteinNorm)

/-! ## 0. Quadratic functions from the parallelogram law -/

section Quadratic

/-- A two-step linear recurrence `u(n+1) + u(n-1) = 2u(n) + 2k` on `ℤ` has the quadratic
solution determined by `u 0` and `u 1`. -/
theorem int_recurrence (u : ℤ → ℝ) (k : ℝ)
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) = 2 * u n + 2 * k) (n : ℤ) :
    u n = u 0 + (u 1 - u 0 - k) * n + k * n ^ 2 := by
  let Q : ℤ → ℝ := fun n => u 0 + (u 1 - u 0 - k) * n + k * n ^ 2
  have hQ : ∀ n : ℤ, Q (n + 1) + Q (n - 1) = 2 * Q n + 2 * k := by
    intro n; simp only [Q]; push_cast; ring
  let w : ℤ → ℝ := fun n => u n - Q n
  have hw : ∀ n, w (n + 1) = 2 * w n - w (n - 1) := by
    intro n; simp only [w]; linarith [hrec n, hQ n]
  have hw0 : w 0 = 0 := by simp only [w, Q]; push_cast; ring
  have hw1 : w 1 = 0 := by simp only [w, Q]; push_cast; ring
  have hpos : ∀ m : ℕ, w m = 0 ∧ w (m + 1) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hw0, by simpa using hw1⟩
    | succ m ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have h := hw ((m : ℤ) + 1)
      push_cast
      rw [h, show (m : ℤ) + 1 - 1 = m by ring, ih.1, ih.2]
      ring
  have hneg : ∀ m : ℕ, w (-(m : ℤ)) = 0 ∧ w (-(m : ℤ) + 1) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hw0, by simpa using hw1⟩
    | succ m ih =>
      have h := hw (-(m : ℤ))
      refine ⟨?_, ?_⟩
      · push_cast
        rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]
        linarith [ih.1, ih.2]
      · push_cast
        rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring]
        exact ih.1
  have hn : w n = 0 := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact (hpos m).1
    · exact (hneg m).1
  simp only [w, Q] at hn
  linarith

variable {G : Type*} [AddCommGroup G]

/-- A real function on an abelian group satisfying the parallelogram law. -/
def ParallelogramLaw (f : G → ℝ) : Prop :=
  ∀ P Q : G, f (P + Q) + f (P - Q) = 2 * f P + 2 * f Q

theorem ParallelogramLaw.map_zero {f : G → ℝ} (hf : ParallelogramLaw f) : f 0 = 0 := by
  have h := hf 0 0
  simp only [add_zero, sub_zero] at h
  linarith

/-- One-variable expansion `f(P + bQ) = f(P) + b(f(P+Q) - f(P) - f(Q)) + b² f(Q)`. -/
theorem ParallelogramLaw.expand_add_zsmul {f : G → ℝ} (hf : ParallelogramLaw f) (P Q : G) (b : ℤ) :
    f (P + b • Q) = f P + (f (P + Q) - f P - f Q) * b + f Q * b ^ 2 := by
  have h := int_recurrence (fun b : ℤ => f (P + b • Q)) (f Q) (fun n => by
    have h := hf (P + n • Q) Q
    rw [show P + n • Q + Q = P + (n + 1) • Q by rw [add_zsmul, one_zsmul]; abel,
      show P + n • Q - Q = P + (n - 1) • Q by rw [sub_zsmul, one_zsmul]; abel] at h
    exact h) b
  simp only [zero_smul, add_zero, one_smul] at h
  linarith [h]

/-- `f(bQ) = b² f(Q)`. -/
theorem ParallelogramLaw.expand_zsmul {f : G → ℝ} (hf : ParallelogramLaw f) (Q : G) (b : ℤ) :
    f (b • Q) = (b : ℝ) ^ 2 * f Q := by
  have h := hf.expand_add_zsmul 0 Q b
  simp only [zero_add, hf.map_zero] at h
  rw [h]
  ring

theorem ParallelogramLaw.neg {f : G → ℝ} (hf : ParallelogramLaw f) (Q : G) : f (-Q) = f Q := by
  have h := hf.expand_zsmul Q (-1)
  simpa using h

/-- Two-variable expansion of a parallelogram-law function:
`f(aP + bQ) = a² f(P) + b² f(Q) + ab (f(P+Q) - f(P) - f(Q))`. -/
theorem ParallelogramLaw.expand_two {f : G → ℝ} (hf : ParallelogramLaw f) (P Q : G)
    (a b : ℤ) :
    f (a • P + b • Q) =
      (a : ℝ) ^ 2 * f P + (b : ℝ) ^ 2 * f Q + a * b * (f (P + Q) - f P - f Q) := by
  have h := int_recurrence (fun a : ℤ => f (a • P + b • Q)) (f P) (fun n => by
    have h := hf (n • P + b • Q) P
    rw [show n • P + b • Q + P = (n + 1) • P + b • Q by rw [add_zsmul, one_zsmul]; abel,
      show n • P + b • Q - P = (n - 1) • P + b • Q by rw [sub_zsmul, one_zsmul]; abel] at h
    exact h) a
  simp only [zero_smul, zero_add, one_smul] at h
  rw [h, hf.expand_zsmul Q b, hf.expand_add_zsmul P Q b]
  ring

end Quadratic

/-! ## 1. Weil height of `ζ x` -/

section WeilHeight

variable {F : Type} [Field F] [NumberField F]

theorem logHeight₁_eq_zero_of_pow_eq_one {ζ : F} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    Height.logHeight₁ ζ = 0 := by
  have h := Height.logHeight₁_pow ζ n
  rw [hζ, Height.logHeight₁_one] at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exact absurd h0 hn'
  · exact h0

/-- **`ζ` has modulus one at every place**, so multiplying by a cube root of unity does not
change the absolute logarithmic Weil height. -/
theorem weilHeight_mul_cube_root_of_unity {ζ : F} (hζ : ζ ^ 3 = 1) (x : F) :
    genuineWeilHeight F (ζ * x) = genuineWeilHeight F x := by
  unfold genuineWeilHeight
  congr 1
  have h1 : Height.logHeight₁ ζ = 0 := logHeight₁_eq_zero_of_pow_eq_one (by norm_num) hζ
  have h2 : Height.logHeight₁ (ζ ^ 2) = 0 := by
    rw [Height.logHeight₁_pow, h1, mul_zero]
  apply le_antisymm
  · have := Height.logHeight₁_mul_le ζ x
    linarith
  · have hx : x = ζ ^ 2 * (ζ * x) := by
      rw [← mul_assoc, ← pow_succ, hζ, one_mul]
    have := Height.logHeight₁_mul_le (ζ ^ 2) (ζ * x)
    rw [← hx] at this
    linarith

end WeilHeight

/-! ## 2. The CM endomorphism `[ζ](x, y) = (ζ x, y)` of `y² + By = x³` -/

section CM

variable {F : Type} [Field F]

theorem zeta_ne_zero {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 0 := by
  rintro rfl
  simp at hζ

theorem zeta_cube {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

theorem zeta_ne_one [CharZero F] {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ≠ 1 := by
  rintro rfl
  norm_num at hζ

private theorem zeta_cube' {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = (1 : F) ^ 2 := by
  rw [one_pow]; exact zeta_cube hζ

variable [DecidableEq F]

/-- The scaling `(x, y) ↦ (ζ x, y)` into the curve with coefficient `C = 1 * B`. -/
noncomputable def cmTo (B C ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (hC : 1 * B = C) :
    (model B).toAffine.Point →+ (model C).toAffine.Point :=
  hC ▸ scale B ζ 1 (zeta_ne_zero hζ) one_ne_zero (zeta_cube' hζ)

/-- **The CM endomorphism** `[ζ]` of the actual Mathlib point group of `y² + By = x³`. -/
noncomputable def cm (B ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (model B).toAffine.Point →+ (model B).toAffine.Point :=
  cmTo B B ζ hζ (one_mul B)

theorem cmTo_some (B C ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (hC : 1 * B = C) (x y : F)
    (h : (model B).toAffine.Nonsingular x y) :
    ∃ h' : (model C).toAffine.Nonsingular (ζ * x) y,
      cmTo B C ζ hζ hC (.some x y h) = .some (ζ * x) y h' := by
  subst hC
  change ∃ h', scale B ζ 1 (zeta_ne_zero hζ) one_ne_zero (zeta_cube' hζ) (.some x y h) = _
  rw [scale_some]
  have key : ∀ (y' : F) (_ : y' = y) (H : (model (1 * B)).toAffine.Nonsingular (ζ * x) y'),
      ∃ h' : (model (1 * B)).toAffine.Nonsingular (ζ * x) y,
        (Point.some (ζ * x) y' H : (model (1 * B)).toAffine.Point) = .some (ζ * x) y h' := by
    rintro y' rfl H
    exact ⟨H, rfl⟩
  exact key _ (one_mul y) _

theorem cm_some (B ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (x y : F)
    (h : (model B).toAffine.Nonsingular x y) :
    ∃ h' : (model B).toAffine.Nonsingular (ζ * x) y,
      cm B ζ hζ (.some x y h) = .some (ζ * x) y h' :=
  cmTo_some B B ζ hζ (one_mul B) x y h

/-- `P + [ζ]P + [ζ]²P = O`: the three points `(x, y), (ζx, y), (ζ²x, y)` lie on the
horizontal line through `P`. -/
theorem add_cm_add_cm_cm [CharZero F] (B ζ : F) (hB : B ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (P : (model B).toAffine.Point) : P + cm B ζ hζ P + cm B ζ hζ (cm B ζ hζ P) = 0 := by
  cases P with
  | zero =>
    rw [← Point.zero_def, map_zero, map_zero, add_zero, add_zero]
  | some x y h =>
    obtain ⟨h1, e1⟩ := cm_some B ζ hζ x y h
    obtain ⟨h2, e2⟩ := cm_some B ζ hζ (ζ * x) y h1
    rw [e1, e2]
    have hnegY : ∀ u v : F, (model B).toAffine.negY u v = -v - B := by
      intro u v
      simp [model, negY]
    have hz1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (zeta_ne_one hζ)
    have hxx : x = ζ * x → x = 0 := fun hx =>
      (mul_eq_zero.mp (show (ζ - 1) * x = 0 by linear_combination -hx)).resolve_left hz1
    have hv : ¬ (x = ζ * x ∧ y = (model B).toAffine.negY (ζ * x) y) := by
      rintro ⟨hx, hy⟩
      rw [hnegY] at hy
      have hx0 := hxx hx
      subst hx0
      have hc := h.1
      rw [Sec2_MarkedCurvePoints.model_equation] at hc
      have hc' : y * (y + B) = 0 := by rw [hc]; ring
      rcases mul_eq_zero.mp hc' with hy0 | hyB
      · subst hy0
        exact hB (by linear_combination hy)
      · have : y = -B := by linear_combination hyB
        subst this
        exact hB (by linear_combination -hy)
    rw [Point.add_some hv]
    have hL : (model B).toAffine.slope x (ζ * x) y y = 0 := by
      by_cases hx : x = ζ * x
      · have hy : y ≠ (model B).toAffine.negY (ζ * x) y := fun hy => hv ⟨hx, hy⟩
        rw [slope_of_Y_ne hx hy]
        have hx0 := hxx hx
        subst hx0
        simp [model]
      · rw [slope_of_X_ne hx, sub_self, zero_div]
    apply Point.add_of_Y_eq
    · rw [hL]
      simp only [addX, model]
      linear_combination (-x) * hζ
    · rw [hL, hnegY]
      simp only [addY, negAddY, hnegY, zero_mul, zero_add]

end CM

/-! ## 3. The CM Néron–Tate height -/

section NeronTate

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

/-- Bounded distance from `½ h(x)` for every point (with `O` handled by `max`). -/
private theorem abs_sub_le_of_bounded (B : F) (hhat : (model B).toAffine.Point → ℝ)
    (hpar : ParallelogramLaw hhat) (C : ℝ)
    (hC : ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
      |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C) (Q : (model B).toAffine.Point) :
    -|C| ≤ hhat Q := by
  cases Q with
  | zero =>
    rw [← Point.zero_def, hpar.map_zero]
    exact neg_nonpos.mpr (abs_nonneg C)
  | some x y h =>
    have h1 := hC x y h
    have h2 : 0 ≤ genuineWeilHeight F x :=
      div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
    have := neg_abs_le (hhat (.some x y h) - genuineWeilHeight F x / 2)
    linarith [le_abs_self C]

/-- `(2ⁿ)² = 4ⁿ` in `ℝ`. -/
private theorem two_pow_sq (n : ℕ) : (((2 : ℤ) ^ n : ℤ) : ℝ) ^ 2 = (4 : ℝ) ^ n := by
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- If `4ⁿ |a| ≤ c` for all `n`, then `a = 0`. -/
private theorem eq_zero_of_four_pow_le (a c : ℝ) (h : ∀ n : ℕ, (4 : ℝ) ^ n * |a| ≤ c) :
    a = 0 := by
  by_contra hne
  have hpos : 0 < |a| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / |a|) (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hpos] at hn
  linarith [h n]

/-- **Canonical heights are nonnegative**: `ĥ(2ⁿP) = 4ⁿ ĥ(P) ≥ -|C|`. -/
theorem neronTate_nonneg (B : F) (hhat : (model B).toAffine.Point → ℝ)
    (hpar : ParallelogramLaw hhat) (C : ℝ)
    (hC : ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
      |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C) (P : (model B).toAffine.Point) :
    0 ≤ hhat P := by
  by_contra hneg
  have hpos : 0 < -hhat P := neg_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| / -hhat P) (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hpos] at hn
  have h := abs_sub_le_of_bounded B hhat hpar C hC (((2 : ℤ) ^ n) • P)
  rw [hpar.expand_zsmul, two_pow_sq] at h
  linarith

/-- **Uniqueness of the canonical height, applied to `[ζ]`.** A parallelogram-law function
within bounded distance of `½ h(x)` is `[ζ]`-invariant: `g = ĥ ∘ [ζ] - ĥ` is bounded (as
`h(ζ x) = h(x)`) and satisfies `g(2ⁿ P) = 4ⁿ g(P)`, hence vanishes. -/
theorem cm_invariant_of_parallelogram [CharZero F] (B ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hhat : (model B).toAffine.Point → ℝ) (hpar : ParallelogramLaw hhat) (C : ℝ)
    (hC : ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
      |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C)
    (P : (model B).toAffine.Point) : hhat (cm B ζ hζ P) = hhat P := by
  let g : (model B).toAffine.Point → ℝ := fun Q => hhat (cm B ζ hζ Q) - hhat Q
  have hbound : ∀ Q, |g Q| ≤ 2 * |C| := by
    intro Q
    cases Q with
    | zero =>
      simp only [g, ← Point.zero_def, map_zero, sub_self, abs_zero]
      positivity
    | some x y h =>
      obtain ⟨h', e⟩ := cm_some B ζ hζ x y h
      have h1 := hC (ζ * x) y h'
      have h2 := hC x y h
      rw [weilHeight_mul_cube_root_of_unity (zeta_cube hζ)] at h1
      simp only [g, e]
      have : hhat (.some (ζ * x) y h') - hhat (.some x y h) =
          (hhat (.some (ζ * x) y h') - genuineWeilHeight F x / 2) -
            (hhat (.some x y h) - genuineWeilHeight F x / 2) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      linarith [le_abs_self C]
  have hscale : ∀ n : ℕ, g (((2 : ℤ) ^ n) • P) = (4 : ℝ) ^ n * g P := by
    intro n
    simp only [g, map_zsmul, hpar.expand_zsmul, two_pow_sq]
    ring
  have h0 : g P = 0 := eq_zero_of_four_pow_le (g P) (2 * |C|) (fun n => by
    have := hbound (((2 : ℤ) ^ n) • P)
    rwa [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)] at this)
  exact sub_eq_zero.mp h0

/-- **CM Néron–Tate canonical height on `y² + By = x³`.** The canonical height `ĥ` supplied
by `X.classical.neronTate` is `[ζ]`-invariant and scales by the Eisenstein norm:
`ĥ(a P + b [ζ]P) = (a² - ab + b²) ĥ(P)`. -/
theorem cm_neronTate_norm_scaling (X : ExternalInputs) (B ζ : F) (hB : B ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ hhat : (model B).toAffine.Point → ℝ,
      ParallelogramLaw hhat ∧
      (∀ P, hhat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧
      (∃ C : ℝ, ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
        |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C) ∧
      (∀ P, 0 ≤ hhat P) ∧
      (∀ P, hhat (cm B ζ hζ P) = hhat P) ∧
      (∀ (z : EisensteinInt) (P : (model B).toAffine.Point),
        hhat (z.re • P + z.im • cm B ζ hζ P) = (eisensteinNorm z : ℝ) * hhat P) := by
  have : NeZero (3 : F) := ⟨three_ne_zero⟩
  have := model_isElliptic hB
  obtain ⟨hhat, hpar', htors, C, hC⟩ := X.classical.neronTate F (model B)
  have hpar : ParallelogramLaw hhat := hpar'
  have hinv := cm_invariant_of_parallelogram B ζ hζ hhat hpar C hC
  refine ⟨hhat, hpar, htors, ⟨C, hC⟩, neronTate_nonneg B hhat hpar C hC, hinv, ?_⟩
  intro z P
  have hsum : hhat (P + cm B ζ hζ P) = hhat P := by
    have h0 := add_cm_add_cm_cm B ζ hB hζ P
    rw [eq_neg_of_add_eq_zero_left h0, hpar.neg, hinv, hinv]
  rw [hpar.expand_two, hinv, hsum]
  simp only [eisensteinNorm]
  push_cast
  ring

end NeronTate

/-! ## 4. The Theorem 6.2 height contradiction -/

section HeightContradiction

open scoped TensorProduct

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

/-- The point `z · P = re(z) P + im(z) [ζ]P` for an Eisenstein integer `z`. -/
noncomputable def eisSmul (B ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) (z : EisensteinInt)
    (P : (model B).toAffine.Point) : (model B).toAffine.Point :=
  z.re • P + z.im • cm B ζ hζ P

/-- The Eisenstein integer `M z`. -/
def eisScale (M : ℤ) (z : EisensteinInt) : EisensteinInt := ⟨M * z.re, M * z.im⟩

theorem eisensteinNorm_eisScale (M : ℤ) (z : EisensteinInt) :
    eisensteinNorm (eisScale M z) = M ^ 2 * eisensteinNorm z := by
  simp only [eisensteinNorm, eisScale]
  ring

theorem one_le_eisensteinNorm {z : EisensteinInt} (hz : z ≠ 0) : 1 ≤ eisensteinNorm z := by
  have h0 := Sec2_SelmerLinearAlgebra.eisensteinNorm_nonneg z
  have h1 : eisensteinNorm z ≠ 0 :=
    fun h => hz ((Sec2_SelmerLinearAlgebra.eisensteinNorm_eq_zero_iff z).mp h)
  omega

/-- **Theorem 6.2, height contradiction (genuine Néron–Tate form).** Let `P₀` be a
non-torsion point of `y² + By = x³`. There is `M₀ ≥ 1` such that for all Eisenstein integers
`z₁, z₂` with `z₂ ≠ 0` and every `Δ` with `|Δ| ≤ N(z₁) + N(z₂)`: if a nonzero `Δ` makes the
tube/norm descent bound `h(x([M₀ z_j] P₀)) ≤ C_H |Δ|` hold for `j = 1, 2`, then `Δ = 0`.
The constant `M₀` depends only on the curve, `P₀` and `C_H`. -/
theorem delta_eq_zero_of_neronTate (X : ExternalInputs) (B ζ : F) (hB : B ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P₀ : (model B).toAffine.Point)
    (hP₀ : ∀ n : ℕ, 0 < n → n • P₀ ≠ 0) (C_H : ℝ) (hCH : 0 ≤ C_H) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ (z₁ z₂ : EisensteinInt) (Δ : ℝ), z₂ ≠ 0 →
        |Δ| ≤ (eisensteinNorm z₁ : ℝ) + (eisensteinNorm z₂ : ℝ) →
        (Δ ≠ 0 → ∀ z, (z = z₁ ∨ z = z₂) → ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
          eisSmul B ζ hζ (eisScale M₀ z) P₀ = .some x y h →
            genuineWeilHeight F x ≤ C_H * |Δ|) →
        Δ = 0 := by
  obtain ⟨hhat, hpar, htors, ⟨C, hC⟩, hnonneg, -, hscale⟩ :=
    cm_neronTate_norm_scaling X B ζ hB hζ
  have hP0pos : 0 < hhat P₀ := by
    refine lt_of_le_of_ne (hnonneg P₀) (fun h => ?_)
    obtain ⟨n, hn, hn0⟩ := (htors P₀).mp h.symm
    exact hP₀ n hn hn0
  obtain ⟨M, hM⟩ := exists_nat_gt ((C_H + 2 * |C|) / hhat P₀)
  refine ⟨M + 1, Nat.succ_pos M, ?_⟩
  intro z₁ z₂ Δ hz₂ hAbs hdesc
  set M₀ : ℝ := ((M + 1 : ℕ) : ℝ) with hM₀
  have hM₀pos : 0 < M₀ := by positivity
  have hLarge : C_H + 2 * |C| < M₀ ^ 2 * hhat P₀ := by
    rw [div_lt_iff₀ hP0pos] at hM
    have h1 : (M : ℝ) < M₀ := by rw [hM₀]; push_cast; linarith
    have h2 : M₀ ≤ M₀ ^ 2 := by
      have : (1 : ℝ) ≤ M₀ := by rw [hM₀]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      nlinarith
    nlinarith
  have hval : ∀ z, hhat (eisSmul B ζ hζ (eisScale (M + 1 : ℕ) z) P₀) =
      M₀ ^ 2 * (eisensteinNorm z : ℝ) * hhat P₀ := by
    intro z
    rw [eisSmul, hscale, eisensteinNorm_eisScale, hM₀]
    push_cast
    ring
  refine Sec6_SquaringSoundness.delta_eq_zero_of_height_tube M₀ (hhat P₀) C_H (2 * |C|) Δ
    (eisensteinNorm z₁) (eisensteinNorm z₂) hM₀pos hP0pos hCH (by positivity)
    (by exact_mod_cast Sec2_SelmerLinearAlgebra.eisensteinNorm_nonneg z₁)
    (by exact_mod_cast one_le_eisensteinNorm hz₂) hAbs hLarge ?_
  intro hΔ
  have hbound : ∀ z, (z = z₁ ∨ z = z₂) →
      hhat (eisSmul B ζ hζ (eisScale (M + 1 : ℕ) z) P₀) ≤ C_H * |Δ| / 2 + |C| := by
    intro z hz
    generalize hQ : eisSmul B ζ hζ (eisScale (M + 1 : ℕ) z) P₀ = Q
    cases Q with
    | zero =>
      rw [← Point.zero_def, hpar.map_zero]
      have : 0 ≤ C_H * |Δ| := mul_nonneg hCH (abs_nonneg Δ)
      linarith [abs_nonneg C]
    | some x y h =>
      have h1 := hdesc hΔ z hz x y h (by exact_mod_cast hQ)
      have h2 := hC x y h
      have h3 := le_abs_self (hhat (.some x y h) - genuineWeilHeight F x / 2)
      linarith [le_abs_self C]
  refine ⟨_, _, hval z₁, hval z₂, ?_⟩
  have b1 := hbound z₁ (Or.inl rfl)
  have b2 := hbound z₂ (Or.inr rfl)
  linarith

/-- **Theorem 6.2 with the Mahler/Landau lift bound wired in.** As
`delta_eq_zero_of_neronTate`, but the descent hypothesis is stated on an arbitrary lift
`Xl ∈ K ⊗[ℚ] F` of `x([M₀ z_j] P₀)`: the projective height of the coefficients of
`det(U - mult_{Xl})` plus `½ log([F:ℚ] + 1)` is at most `C_H |Δ|`. Lemma 5.1
(`MahlerLiftGenuine.arbitraryLift_height_bound`) turns this into the Weil-height bound. -/
theorem delta_eq_zero_of_neronTate_and_mahler (X : ExternalInputs) {K : Type} [Field K]
    [NumberField K] [Algebra K F] (B ζ : F) (hB : B ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P₀ : (model B).toAffine.Point)
    (hP₀ : ∀ n : ℕ, 0 < n → n • P₀ ≠ 0) (C_H : ℝ) (hCH : 0 ≤ C_H) :
    ∃ M₀ : ℕ, 0 < M₀ ∧
      ∀ (z₁ z₂ : EisensteinInt) (Δ : ℝ), z₂ ≠ 0 →
        |Δ| ≤ (eisensteinNorm z₁ : ℝ) + (eisensteinNorm z₂ : ℝ) →
        (Δ ≠ 0 → ∀ z, (z = z₁ ∨ z = z₂) → ∀ (x y : F) (h : (model B).toAffine.Nonsingular x y),
          eisSmul B ζ hζ (eisScale M₀ z) P₀ = .some x y h →
            ∃ Xl : K ⊗[ℚ] F, MahlerLiftGenuine.piMul K F Xl = x ∧
              MahlerLiftGenuine.genuineProjHeight K
                  (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) Xl).charpoly.natDegree + 1) =>
                    (Algebra.lmul K (K ⊗[ℚ] F) Xl).charpoly.coeff i) +
                (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) ≤ C_H * |Δ|) →
        Δ = 0 := by
  obtain ⟨M₀, hM₀, hmain⟩ := delta_eq_zero_of_neronTate X B ζ hB hζ P₀ hP₀ C_H hCH
  refine ⟨M₀, hM₀, fun z₁ z₂ Δ hz₂ hAbs hdesc => hmain z₁ z₂ Δ hz₂ hAbs ?_⟩
  intro hΔ z hz x y h hQ
  obtain ⟨Xl, hXl, hbd⟩ := hdesc hΔ z hz x y h hQ
  have := (MahlerLiftGenuine.arbitraryLift_height_bound Xl).1
  rw [hXl] at this
  linarith

end HeightContradiction

/-! ## 5. Formal-group depth and completeness (Theorem 7.1) -/

section FormalDepth

open TotallyRealH10.Sec7_NumberFieldRecognition (ord valuation_eq_of_ne_zero)

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

omit [DecidableEq K] in
/-- A nonzero point in the kernel of reduction has nonzero formal parameter. -/
theorem formalParam_ne_zero (B : K) (w : Place K) (W : (markedCurve B).toAffine.Point)
    (hW : InKernelOfReduction w B W) (hW0 : W ≠ 0) : formalParam B W ≠ 0 := by
  cases W with
  | zero => exact absurd Point.zero_def.symm hW0
  | some x y h =>
    change 1 < w.valuation K x at hW
    have hx : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hW
      exact absurd hW (not_lt.mpr zero_le)
    have hy : y ≠ 0 := by
      rintro rfl
      have hc := h.1
      change (model B).toAffine.Equation x 0 at hc
      rw [Sec2_MarkedCurvePoints.model_equation] at hc
      exact hx (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [← hc]; ring))
    exact div_ne_zero (neg_ne_zero.mpr hx) hy

omit [DecidableEq K] in
private theorem val_le_sq_of_div (w : Place K) (D t : K) (ht : t ≠ 0)
    (h : w.valuation K (D / t ^ 2) ≤ 1) : w.valuation K D ≤ w.valuation K t ^ 2 := by
  have hD : D = D / t ^ 2 * t ^ 2 := by field_simp
  rw [hD, map_mul, map_pow]
  calc w.valuation K (D / t ^ 2) * w.valuation K t ^ 2 ≤ 1 * w.valuation K t ^ 2 :=
        mul_le_mul_left h _
    _ = w.valuation K t ^ 2 := one_mul _

/-- **Soundness step of Theorem 7.1.** Let `w` be a good place (`v_w(B) = 0`, `w ∤ 3`) and `W`
a nonzero point in the kernel of reduction at `w`. If `(t(nW) - x t(W)) / t(W)²` is
`w`-integral, then `x = n` or `ord_w(x - n) ≥ ord_w(t(W))`. -/
theorem formal_mul_soundness (X : ExternalInputs) (B : K) (w : Place K)
    (hB : w.valuation K B = 1) (h3 : w.valuation K (3 : K) = 1)
    (W : (markedCurve B).toAffine.Point) (hW : InKernelOfReduction w B W) (hW0 : W ≠ 0)
    (n : ℤ) (x : K)
    (hint : w.valuation K ((formalParam B (n • W) - x * formalParam B W) /
      formalParam B W ^ 2) ≤ 1) :
    x ≠ (n : K) → ord w (formalParam B W) ≤ ord w (x - n) := by
  intro hxn
  set t := formalParam B W with ht_def
  have ht : t ≠ 0 := formalParam_ne_zero B w W hW hW0
  have hA := (X.classical.formalLog K B w hB h3).2.2.2 n W hW
  have hD := val_le_sq_of_div w _ t ht hint
  have hkey : (x - n) * t =
      (formalParam B (n • W) - n * t) - (formalParam B (n • W) - x * t) := by ring
  have hle : w.valuation K ((x - n) * t) ≤ w.valuation K t ^ 2 := by
    rw [hkey]
    exact (Valuation.map_sub _ _ _).trans (max_le hA hD)
  rw [map_mul, valuation_eq_of_ne_zero w (sub_ne_zero.mpr hxn), valuation_eq_of_ne_zero w ht,
    ← WithZero.exp_add, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at hle
  simp only [nsmul_eq_mul] at hle
  push_cast at hle
  linarith

/-- **Completeness step of Theorem 7.1 at `x = n`.** For every `n ∈ ℤ` and every point `W` in
the kernel of reduction at a good place `w`, `(t(nW) - n t(W)) / t(W)²` is `w`-integral
(trivially so when `t(W) = 0`, e.g. `W = O`). -/
theorem formal_mul_completeness (X : ExternalInputs) (B : K) (w : Place K)
    (hB : w.valuation K B = 1) (h3 : w.valuation K (3 : K) = 1)
    (W : (markedCurve B).toAffine.Point) (hW : InKernelOfReduction w B W) (n : ℤ) :
    w.valuation K ((formalParam B (n • W) - n * formalParam B W) /
      formalParam B W ^ 2) ≤ 1 := by
  set t := formalParam B W with ht_def
  set A := formalParam B (n • W) - n * t with hA_def
  have hA : w.valuation K A ≤ w.valuation K t ^ 2 :=
    (X.classical.formalLog K B w hB h3).2.2.2 n W hW
  by_cases ht : t = 0
  · simp [ht]
  by_cases hA0 : A = 0
  · simp [hA0]
  have hq : A / t ^ 2 ≠ 0 := div_ne_zero hA0 (pow_ne_zero _ ht)
  rw [valuation_eq_of_ne_zero w hA0, valuation_eq_of_ne_zero w ht, ← WithZero.exp_nsmul,
    WithZero.exp_le_exp] at hA
  have hval : w.valuation K (A / t ^ 2) =
      WithZero.exp (-ord w A - 2 • (-ord w t)) := by
    rw [map_div₀, map_pow, valuation_eq_of_ne_zero w hA0, valuation_eq_of_ne_zero w ht,
      ← WithZero.exp_nsmul, ← WithZero.exp_sub]
  rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul] at hA ⊢
  linarith

/-- **Theorem 7.1, formal-group depth and completeness, assembled with the split-prime height
squeeze.**

* *Completeness:* for all `n ∈ ℤ` and all `W` in the kernel of reduction at every `w ∈ S`,
  the quotient `(t(nW) - n t(W)) / t(W)²` is integral at every `w ∈ S`.
* *Soundness:* if `W ≠ O` lies in the kernel of reduction with `ord_w(t(W)) ≥ t₀ H` at every
  `w ∈ S` (the `[K:ℚ]` degree-one places above `p₀`, all good), the quotient
  `(t(nW) - x t(W)) / t(W)²` is integral at every `w ∈ S`, `h(x) ≤ C₂ H`,
  `max(1, |n|) ≤ 2^H` and `t₀ log p₀ > C₂ + 2 log 2`, then `x = n`. -/
theorem formal_mul_depth_and_completeness (X : ExternalInputs) (B : K)
    (S : Finset (Place K)) (hgood : ∀ w ∈ S, w.valuation K B = 1 ∧ w.valuation K (3 : K) = 1) :
    (∀ (n : ℤ) (W : (markedCurve B).toAffine.Point), (∀ w ∈ S, InKernelOfReduction w B W) →
      ∀ w ∈ S, w.valuation K ((formalParam B (n • W) - n * formalParam B W) /
        formalParam B W ^ 2) ≤ 1) ∧
    (∀ (p0 t0 H : ℕ) (C2 : ℝ), S.card = Module.finrank ℚ K →
      (∀ w ∈ S, w.asIdeal.absNorm = p0) → 1 ≤ p0 → 1 ≤ H →
      C2 + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ) →
      ∀ (x : K) (n : ℤ), genuineWeilHeight K x ≤ C2 * H → max 1 n.natAbs ≤ 2 ^ H →
      ∀ W : (markedCurve B).toAffine.Point, W ≠ 0 →
        (∀ w ∈ S, InKernelOfReduction w B W ∧
          ((t0 * H : ℕ) : ℤ) ≤ ord w (formalParam B W) ∧
          w.valuation K ((formalParam B (n • W) - x * formalParam B W) /
            formalParam B W ^ 2) ≤ 1) →
        x = (n : K)) := by
  refine ⟨fun n W hW w hw => formal_mul_completeness X B w (hgood w hw).1 (hgood w hw).2 W
    (hW w hw) n, ?_⟩
  intro p0 t0 H C2 hS hNorm hp0 hH ht0 x n hx hn W hW0 hW
  refine Sec7_NumeratorIdealNorm.split_prime_height_squeeze S p0 t0 H C2 hS hNorm hp0 hH ht0
    x n hx hn ?_
  intro hxn w hw
  obtain ⟨hker, hdepth, hint⟩ := hW w hw
  exact hdepth.trans (formal_mul_soundness X B w (hgood w hw).1 (hgood w hw).2 W hker hW0 n x
    hint hxn)

end FormalDepth

/-! ## 6. The formal logarithm is `ℤ`-linear; truncated-log ratio congruence -/

section FormalLogRatio

open TotallyRealH10.Sec6_TruncatedLog

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

omit [DecidableEq K] in
/-- `K_w` has characteristic zero. -/
instance adicCompletion_charZero (w : Place K) : CharZero (w.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective

/-- The `w`-adic formal logarithm `log_Ê(t(P)) = ∑ₖ C(2k,k) B^k t^{3k+1}/(3k+1)` in `K_w`. -/
noncomputable def formalLogAt (B : K) (w : Place K) (P : (markedCurve B).toAffine.Point) :
    w.adicCompletion K :=
  ∑' k : ℕ, formalLogTerm (algebraMap K (w.adicCompletion K) B)
    (algebraMap K (w.adicCompletion K) (formalParam B P)) k

omit [DecidableEq K] in
theorem formalLogAt_zero (B : K) (w : Place K) :
    formalLogAt B w (.zero : (markedCurve B).toAffine.Point) = 0 := by
  have h : ∀ k : ℕ, formalLogTerm (algebraMap K (w.adicCompletion K) B)
      (algebraMap K (w.adicCompletion K) (formalParam B
        (.zero : (markedCurve B).toAffine.Point))) k = 0 := by
    intro k
    simp [formalLogTerm, formalParam]
  simp only [formalLogAt, h, tsum_zero]

omit [DecidableEq K] in
theorem inKernel_neg (B : K) (w : Place K) (P : (markedCurve B).toAffine.Point)
    (hP : InKernelOfReduction w B P) : InKernelOfReduction w B (-P) := by
  cases P with
  | zero => trivial
  | some x y h =>
    rw [Point.neg_some]
    exact hP

/-- **The formal logarithm is `ℤ`-linear on the kernel of reduction**, from the additivity in
`X.classical.formalLog`: `log(t(nP)) = n log(t(P))`, and `nP` stays in the kernel. -/
theorem formalLog_zsmul (X : ExternalInputs) (B : K) (w : Place K)
    (hB : w.valuation K B = 1) (h3 : w.valuation K (3 : K) = 1)
    (P : (markedCurve B).toAffine.Point) (hP : InKernelOfReduction w B P) (n : ℤ) :
    InKernelOfReduction w B (n • P) ∧ formalLogAt B w (n • P) = n * formalLogAt B w P := by
  obtain ⟨hadd, -, hlog, -⟩ := X.classical.formalLog K B w hB h3
  have hnat : ∀ m : ℕ, InKernelOfReduction w B (m • P) ∧
      formalLogAt B w (m • P) = m * formalLogAt B w P := by
    intro m
    induction m with
    | zero =>
      refine ⟨by rw [zero_smul, Point.zero_def]; trivial, ?_⟩
      rw [zero_smul, Point.zero_def, formalLogAt_zero, Nat.cast_zero, zero_mul]
    | succ m ih =>
      rw [succ_nsmul]
      refine ⟨hadd _ _ ih.1 hP, ?_⟩
      rw [formalLogAt, hlog _ _ ih.1 hP, ← formalLogAt, ← formalLogAt, ih.2]
      push_cast
      ring
  have hneg : ∀ Q : (markedCurve B).toAffine.Point, InKernelOfReduction w B Q →
      formalLogAt B w (-Q) = -formalLogAt B w Q := by
    intro Q hQ
    have h := hlog Q (-Q) hQ (inKernel_neg B w Q hQ)
    rw [add_neg_cancel, Point.zero_def] at h
    change formalLogAt B w .zero = formalLogAt B w Q + formalLogAt B w (-Q) at h
    rw [formalLogAt_zero] at h
    linear_combination -h
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul]
    exact_mod_cast hnat m
  · rw [neg_smul, natCast_zsmul]
    refine ⟨inKernel_neg B w _ (hnat m).1, ?_⟩
    rw [hneg _ (hnat m).1, (hnat m).2]
    push_cast
    ring

variable {L : Type*} [Field L] [CharZero L]

/-- Integers are integral for any integer-valued nonarchimedean valuation. -/
theorem vge_intCast (V : IntValuation L) (n : ℤ) : V.VGe 0 (n : L) := by
  have hnat : ∀ m : ℕ, V.VGe 0 (m : L) := by
    intro m
    induction m with
    | zero => simpa using V.vge_zero 0
    | succ m ih =>
      have h1 : V.VGe 0 (1 : L) := Or.inr (by rw [V.map_one])
      have := V.vge_add ih h1
      simpa using this
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast hnat m
  · have := V.vge_neg (hnat m)
    simpa using this

/-- `1 + ε` is a unit when `v(ε) ≥ e ≥ 1`. -/
theorem one_add_unit (V : IntValuation L) {e : ℤ} (he : 1 ≤ e) {ε : L} (hε : V.VGe e ε) :
    1 + ε ≠ 0 ∧ V.v (1 + ε) = 0 := by
  rcases hε with h0 | hv
  · subst h0
    simp [V.map_one]
  · have hε0 : ε ≠ 0 := by
      rintro rfl
      rw [V.map_zero] at hv
      omega
    have hne : 1 + ε ≠ 0 := by
      intro h
      have : ε = -1 := by linear_combination h
      rw [this, V.map_neg, V.map_one] at hv
      omega
    refine ⟨hne, ?_⟩
    rw [V.map_add_eq_of_lt 1 ε one_ne_zero hε0 hne (by rw [V.map_one]; omega), V.map_one]

/-- **Algebraic ratio congruence.** If `L_a = a L_1`, and each logarithm factors as
`L = f_e(t)(1 + ε)` with `v(ε) ≥ e ≥ 1` and `f_e(t_1) ≠ 0`, then
`f_e(t_a) / f_e(t_1) ≡ a (mod π^e)`. -/
theorem ratio_congruence_of_factorizations (V : IntValuation L) (e : ℕ) (he : 1 ≤ e)
    (a : ℤ) (La L1 fa f1 εa ε1 : L) (hf1 : f1 ≠ 0)
    (hlin : La = a * L1) (ha : La = fa * (1 + εa)) (h1 : L1 = f1 * (1 + ε1))
    (hεa : V.VGe e εa) (hε1 : V.VGe e ε1) :
    V.VGe e (fa / f1 - a) := by
  obtain ⟨hne, hv⟩ := one_add_unit V (by exact_mod_cast he) hεa
  have hkey : fa / f1 - a = a * ((ε1 - εa) / (1 + εa)) := by
    have hfa : fa * (1 + εa) = a * f1 * (1 + ε1) := by rw [← ha, hlin, h1]; ring
    field_simp
    linear_combination hfa
  rw [hkey]
  have hdiff : V.VGe e (ε1 - εa) := by
    have := V.vge_add hε1 (V.vge_neg hεa)
    simpa [sub_eq_add_neg] using this
  have hq := V.vge_div hdiff hne hv
  have hm := V.vge_mul (vge_intCast V a) hq
  simpa using hm

/-- **Truncated formal-log ratio congruence.** Let `w` be a good place of `K`, `V` an
integer-valued valuation on `K_w`, and `W` in the kernel of reduction at `w`. Suppose the
formal logarithms of `t₁ = t(W)` and `t_a = t(aW)` split as `f_e(t) + T` with tail
`v(T) ≥ v(t) + e`, `v(t) ≥ 1` and `f_e` with integral coefficients (the relative truncation
setting of `Sec6_TruncatedLog`). Then `f_e(t(aW)) / f_e(t(W)) ≡ a (mod π^e)`. The identity
`log(t(aW)) = a log(t(W))` comes from `X.classical.formalLog`. -/
theorem formal_log_ratio_congruence (X : ExternalInputs) (B : K) (w : Place K)
    (hB : w.valuation K B = 1) (h3 : w.valuation K (3 : K) = 1)
    (V : IntValuation (w.adicCompletion K))
    (c : ℕ → w.adicCompletion K) (e : ℕ) (he : 1 ≤ e)
    (hc : ∀ j, 2 ≤ j → j ≤ e → V.VGe 0 (c j))
    (W : (markedCurve B).toAffine.Point) (hW : InKernelOfReduction w B W) (a : ℤ)
    (k1 ka : ℤ) (T1 Ta : w.adicCompletion K)
    (ht1 : algebraMap K (w.adicCompletion K) (formalParam B W) ≠ 0)
    (hv1 : V.v (algebraMap K (w.adicCompletion K) (formalParam B W)) = k1) (hk1 : 1 ≤ k1)
    (hT1 : V.VGe (k1 + e) T1)
    (hL1 : formalLogAt B w W =
      truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B W)) + T1)
    (hta : algebraMap K (w.adicCompletion K) (formalParam B (a • W)) ≠ 0)
    (hva : V.v (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) = ka) (hka : 1 ≤ ka)
    (hTa : V.VGe (ka + e) Ta)
    (hLa : formalLogAt B w (a • W) =
      truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) + Ta) :
    V.VGe e (truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) /
        truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B W)) - a) := by
  obtain ⟨ε1, h1, hε1⟩ := relative_truncation_bound_of_tail V c e _ _ T1 k1 ht1 hv1 hk1 hc hT1 hL1
  obtain ⟨εa, ha, hεa⟩ := relative_truncation_bound_of_tail V c e _ _ Ta ka hta hva hka hc hTa hLa
  have hf1 : truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B W)) ≠ 0 := by
    intro h0
    have := truncLog_valuation V c e _ k1 ht1 hv1 hk1 hc
    rw [h0, V.map_zero] at this
    omega
  exact ratio_congruence_of_factorizations V e he a _ _ _ _ εa ε1 hf1
    (formalLog_zsmul X B w hB h3 W hW a).2 ha h1 hεa hε1

end FormalLogRatio

/-! ## 7. The genuine `w`-adic integer valuation on `K_w` -/

section AdicIntValuation

open TotallyRealH10.Sec6_TruncatedLog

variable {L : Type*} [Field L]

private theorem exp_inj {a b : ℤ} (h : WithZero.exp a = WithZero.exp b) : a = b :=
  le_antisymm (WithZero.exp_le_exp.mp h.le) (WithZero.exp_le_exp.mp h.ge)

open Classical in
/-- The additive integer valuation `ord(x)` attached to a `ℤᵐ⁰`-valued valuation, with
`ord 0 = 0`. -/
noncomputable def intOrd (v : Valuation L (WithZero (Multiplicative ℤ))) (x : L) : ℤ :=
  if hx : x = 0 then 0 else -(Multiplicative.toAdd (WithZero.unzero (v.ne_zero_iff.mpr hx)))

theorem valuation_eq_exp_intOrd (v : Valuation L (WithZero (Multiplicative ℤ))) {x : L} (hx : x ≠ 0) :
    v x = WithZero.exp (-intOrd v x) := by
  rw [intOrd, dite_eq_right hx, neg_neg]
  exact (WithZero.coe_unzero _).symm

/-- A `ℤᵐ⁰`-valued valuation as an `IntValuation` in the sense of `Sec6_TruncatedLog`. -/
noncomputable def toIntValuation [CharZero L] (v : Valuation L (WithZero (Multiplicative ℤ))) : IntValuation L where
  v := intOrd v
  map_zero := by simp [intOrd]
  map_one := by
    have h := valuation_eq_exp_intOrd v (one_ne_zero : (1 : L) ≠ 0)
    rw [v.map_one, ← WithZero.exp_zero] at h
    have := exp_inj h
    omega
  map_neg := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have h1 := valuation_eq_exp_intOrd v hx
    have h2 := valuation_eq_exp_intOrd v (neg_ne_zero.mpr hx)
    rw [v.map_neg, h1] at h2
    have := exp_inj h2
    omega
  map_inv := by
    intro x hx
    have h1 := valuation_eq_exp_intOrd v hx
    have h2 := valuation_eq_exp_intOrd v (inv_ne_zero hx)
    rw [map_inv₀, h1, ← WithZero.exp_neg] at h2
    have := exp_inj h2
    omega
  map_mul := by
    intro x y hx hy
    have h1 := valuation_eq_exp_intOrd v hx
    have h2 := valuation_eq_exp_intOrd v hy
    have h3 := valuation_eq_exp_intOrd v (mul_ne_zero hx hy)
    rw [v.map_mul, h1, h2, ← WithZero.exp_add] at h3
    have := exp_inj h3
    omega
  map_add_min := by
    intro x y hx hy hxy
    have h1 := valuation_eq_exp_intOrd v hx
    have h2 := valuation_eq_exp_intOrd v hy
    have h3 := valuation_eq_exp_intOrd v hxy
    have hle := v.map_add x y
    rw [h1, h2, h3] at hle
    rcases le_total (-intOrd v x) (-intOrd v y) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.mpr h), WithZero.exp_le_exp] at hle
      omega
    · rw [max_eq_left (WithZero.exp_le_exp.mpr h), WithZero.exp_le_exp] at hle
      omega
  map_add_eq_of_lt := by
    intro x y hx hy hxy hlt
    have h1 := valuation_eq_exp_intOrd v hx
    have h2 := valuation_eq_exp_intOrd v hy
    have h3 := valuation_eq_exp_intOrd v hxy
    have hvlt : v y < v x := by
      rw [h1, h2]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have := v.map_add_eq_of_lt_right hvlt
    rw [add_comm y x, h3, h1] at this
    have := exp_inj this
    omega

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

/-- The normalized `w`-adic integer valuation `ord_w` on the completion `K_w`. -/
noncomputable def adicIntValuation (w : Place K) : IntValuation (w.adicCompletion K) :=
  toIntValuation Valued.v

/-- **Truncated formal-log ratio congruence for the genuine `w`-adic valuation.**
`formal_log_ratio_congruence` with `V = ord_w` on `K_w`. -/
theorem formal_log_ratio_congruence_adic (X : ExternalInputs) (B : K) (w : Place K)
    (hB : w.valuation K B = 1) (h3 : w.valuation K (3 : K) = 1)
    (c : ℕ → w.adicCompletion K) (e : ℕ) (he : 1 ≤ e)
    (hc : ∀ j, 2 ≤ j → j ≤ e → (adicIntValuation w).VGe 0 (c j))
    (W : (markedCurve B).toAffine.Point) (hW : InKernelOfReduction w B W) (a : ℤ)
    (k1 ka : ℤ) (T1 Ta : w.adicCompletion K)
    (ht1 : algebraMap K (w.adicCompletion K) (formalParam B W) ≠ 0)
    (hv1 : (adicIntValuation w).v (algebraMap K (w.adicCompletion K) (formalParam B W)) = k1)
    (hk1 : 1 ≤ k1) (hT1 : (adicIntValuation w).VGe (k1 + e) T1)
    (hL1 : formalLogAt B w W =
      truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B W)) + T1)
    (hta : algebraMap K (w.adicCompletion K) (formalParam B (a • W)) ≠ 0)
    (hva : (adicIntValuation w).v
      (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) = ka) (hka : 1 ≤ ka)
    (hTa : (adicIntValuation w).VGe (ka + e) Ta)
    (hLa : formalLogAt B w (a • W) =
      truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) + Ta) :
    (adicIntValuation w).VGe e
      (truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B (a • W))) /
        truncLog c e (algebraMap K (w.adicCompletion K) (formalParam B W)) - a) :=
  formal_log_ratio_congruence X B w hB h3 (adicIntValuation w) c e he hc W hW a k1 ka T1 Ta ht1 hv1 hk1 hT1 hL1 hta hva hka hTa hLa

end AdicIntValuation

/-! ## Axiom audit -/

#print axioms int_recurrence
#print axioms ParallelogramLaw.expand_two
#print axioms weilHeight_mul_cube_root_of_unity
#print axioms add_cm_add_cm_cm
#print axioms neronTate_nonneg
#print axioms cm_invariant_of_parallelogram
#print axioms cm_neronTate_norm_scaling
#print axioms delta_eq_zero_of_neronTate
#print axioms delta_eq_zero_of_neronTate_and_mahler
#print axioms formal_mul_soundness
#print axioms formal_mul_completeness
#print axioms formal_mul_depth_and_completeness
#print axioms formalLog_zsmul
#print axioms ratio_congruence_of_factorizations
#print axioms formal_log_ratio_congruence
#print axioms toIntValuation
#print axioms formal_log_ratio_congruence_adic

end TotallyRealH10.Wave3_FormalLogAndHeight
