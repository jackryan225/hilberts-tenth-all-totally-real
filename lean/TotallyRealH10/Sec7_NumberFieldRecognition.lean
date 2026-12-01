import TotallyRealH10.Sec7_NativeIntegerP0

set_option autoImplicit false

namespace TotallyRealH10.Sec7_NumberFieldRecognition

open IsDedekindDomain NumberField
open scoped BigOperators NumberField

/-!
# The §7 height squeeze over number fields

All finite places below are prime ideals of the ring of integers. The absolute
Weil height is the height of Mathlib's system of absolute values, normalized
by the field degree. The height squeeze works over an arbitrary number field.
-/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The usual additive order, with the convention `ord w 0 = 0` used in the manuscript
formalization. Use the underlying multiplicative valuation for local integrality at zero. -/
noncomputable def ord (w : HeightOneSpectrum (𝓞 K)) (y : K) : ℤ :=
  if hy : y = 0 then 0
  else -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hy)))

@[simp] theorem ord_zero (w : HeightOneSpectrum (𝓞 K)) : ord w (0 : K) = 0 := by
  simp [ord]

theorem valuation_eq_of_ne_zero (w : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    w.valuation K y = WithZero.exp (-ord w y) := by
  rw [ord, dite_eq_right hy, neg_neg]
  exact (WithZero.coe_unzero _).symm

/-- The finite-place contribution of a zero of `y` is visible in the height of `y⁻¹`. -/
theorem log_finitePlace_inv (w : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    Real.log (FinitePlace.mk w y⁻¹) = (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) := by
  rw [map_inv₀, Real.log_inv, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _
      ((w.valuation K).ne_zero_iff.mpr hy), NNReal.coe_zpow, Real.log_zpow, ord, dite_eq_right hy,
    Int.cast_neg, neg_mul]
  norm_cast

private theorem sum_finitePlace_posLog_le (S : Finset (FinitePlace K)) (y : K) (hy : y ≠ 0) :
    ∑ w ∈ S, Real.posLog (w y) ≤ Height.logHeight₁ y := by
  classical
  let f : FinitePlace K → ℝ := fun w => Real.posLog (w y)
  have hfinite : (Function.mulSupport (fun w : FinitePlace K => w y)).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  let B := S ∪ hfinite.toFinset
  have hsupport : Function.support f ⊆ (B : Set (FinitePlace K)) := by
    intro w hw
    apply Finset.mem_union_right
    rw [Set.Finite.mem_toFinset]
    intro hw'
    exact hw (by change Real.posLog (w y) = 0; simp [hw'])
  have hle : ∑ w ∈ S, f w ≤ ∑ᶠ w, f w := by
    rw [finsum_eq_sum_of_support_subset f hsupport]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg))

/-- Weighted finite-place lower bound for the unnormalized logarithmic height.
This is the §7 product-formula argument with arbitrary finite sets of places. -/
theorem finite_order_sum_le_logHeight (S : Finset (HeightOneSpectrum (𝓞 K))) {y : K}
    (hy : y ≠ 0) :
    ∑ w ∈ S, (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) ≤ Height.logHeight₁ y := by
  let e := (FinitePlace.equivHeightOneSpectrum (K := K)).symm.toEmbedding
  rw [← Height.logHeight₁_inv y]
  calc
    _ = ∑ w ∈ S, Real.log (FinitePlace.mk w y⁻¹) :=
      Finset.sum_congr rfl (fun w _ => (log_finitePlace_inv w hy).symm)
    _ ≤ ∑ w ∈ S, Real.posLog (FinitePlace.mk w y⁻¹) :=
      Finset.sum_le_sum (fun _ _ => by rw [Real.posLog_apply]; exact le_max_right _ _)
    _ = ∑ w ∈ S.map e, Real.posLog (w y⁻¹) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ Height.logHeight₁ y⁻¹ := sum_finitePlace_posLog_le _ _ (inv_ne_zero hy)

/-- At a completely split fibre, every residue norm is `p₀` and there are `[K:ℚ]`
places. Their common order bound therefore loses no factor of the degree. -/
theorem split_fibre_order_le_height (S : Finset (HeightOneSpectrum (𝓞 K))) (p depth : ℕ)
    (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p)
    (hp : 1 ≤ p) {y : K} (hy : y ≠ 0) (hDepth : ∀ w ∈ S, (depth : ℤ) ≤ ord w y) :
    (depth : ℝ) * Real.log (p : ℝ) ≤ genuineWeilHeight K y := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [genuineWeilHeight, le_div_iff₀ hd, mul_comm (_ * _)]
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  calc
    _ = ∑ _w ∈ S, (depth : ℝ) * Real.log (p : ℝ) := by simp [hS]
    _ ≤ ∑ w ∈ S, (ord w y : ℝ) * Real.log (w.asIdeal.absNorm : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      rw [hNorm w hw]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDepth w hw) hlog
    _ ≤ _ := finite_order_sum_le_logHeight S hy

theorem weilHeight_sub_le (x y : K) :
    genuineWeilHeight K (x - y) ≤ genuineWeilHeight K x + genuineWeilHeight K y + Real.log 2 := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [genuineWeilHeight]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ _ := h
    _ = _ := by field_simp [hd.ne']; ring

theorem weilHeight_intCast (n : ℤ) :
    genuineWeilHeight K (n : K) = Real.log ((max 1 n.natAbs : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [genuineWeilHeight, div_eq_iff hd.ne', NumberField.logHeight₁_eq]
  have hfinite (w : FinitePlace K) : Real.posLog (w (n : K)) = 0 := by
    apply (Real.posLog_eq_zero_iff _).2
    rw [abs_of_nonneg (apply_nonneg w _)]
    have hw : IsNonarchimedean (w ·) := FinitePlace.add_le w
    exact hw.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)
  have hinfinite (w : InfinitePlace K) : w (n : K) = (n.natAbs : ℝ) := by
    rw [← w.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rfl
  simp_rw [hfinite, finsum_zero, add_zero, hinfinite, Real.posLog_eq_log_max_one (Nat.cast_nonneg _),
    ← Nat.cast_one (R := ℝ), ← Nat.cast_max, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, mul_comm]

theorem weilHeight_intCast_le (n : ℤ) (H : ℕ) (hn : max 1 n.natAbs ≤ 2 ^ H) :
    genuineWeilHeight K (n : K) ≤ (H : ℝ) * Real.log 2 := by
  rw [weilHeight_intCast, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hn)

/-- At the selected split fibre, sufficiently deep agreement with an integer
forces equality under the manuscript's two global height bounds. The order
hypothesis is used only for a nonzero difference. -/
theorem eq_integer_of_split_fibre (S : Finset (HeightOneSpectrum (𝓞 K))) (p t H : ℕ)
    (C : ℝ) (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p)
    (hp : 1 ≤ p) (hH : 1 ≤ H) (ht : C + 2 * Real.log 2 < (t : ℝ) * Real.log (p : ℝ))
    (x : K) (n : ℤ) (hx : genuineWeilHeight K x ≤ C * H)
    (hn : max 1 n.natAbs ≤ 2 ^ H)
    (hDepth : x ≠ (n : K) → ∀ w ∈ S, ((t * H : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) := by
  by_contra hne
  have hl := split_fibre_order_le_height S p (t * H) hS hNorm hp
    (sub_ne_zero.mpr hne) (hDepth hne)
  have hu := weilHeight_sub_le x (n : K)
  have hi := weilHeight_intCast_le (K := K) n H hn
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hstrict := mul_lt_mul_of_pos_right ht (lt_of_lt_of_le zero_lt_one hHr)
  have hlog := mul_le_mul_of_nonneg_left hHr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  push_cast at hl
  linarith [show ((t : ℝ) * H) * Real.log (p : ℝ) = ((t : ℝ) * Real.log (p : ℝ)) * H by ring]

end NumberField

end TotallyRealH10.Sec7_NumberFieldRecognition
