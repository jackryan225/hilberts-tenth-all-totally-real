import EtaleNorm
import TotallyRealH10.Sec5_GatedNormSoundness

/-! # §5.3. The gated determinant norm at a finite place

The local roots of the gate denominators cannot cancel an odd valuation of
`D`. At a component where every group has a nonpositive input, `D` itself
divides the complementary product in the local integer ring. The determinant
transfers this divisibility to the base field, where the square equation gives
the contradiction.
-/

open scoped BigOperators TensorProduct WithZero
open ValuativeRel

namespace TotallyRealH10.Sec5_LocalGate

open Sec5_GatedNormSoundness

section AlgebraicGate

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [Fintype I] [Fintype J]

/-- The element `1 - Z` whose determinant is tested. Each `B i j` is an
inverse witness for the corresponding `D + Y i j ^ 2`. -/
def gateComplement (D : K) (B : I → J → A) : A :=
  1 - ∏ i, (1 - ∏ j, (algebraMap K A D * B i j))

/-- The determinant norm in the test, formed in the global algebra. -/
noncomputable def gatedNorm [Module.Finite K A] (D : K) (B : I → J → A) : K :=
  Algebra.norm K (gateComplement D B)

/-- Evaluation in a field turns each inverse witness in the possibly split
algebra into the reciprocal of its evaluated denominator. -/
theorem map_gateComplement {L : Type*} [Field L] (f : A →+* L) (D : K)
    (Y B : I → J → A) (hB : ∀ i j, (algebraMap K A D + Y i j ^ 2) * B i j = 1) :
    f (gateComplement D B) =
      1 - ∏ i, (1 - ∏ j, gatedW (f (algebraMap K A D)) (f (Y i j))) := by
  have hi (i : I) (j : J) :
      f (B i j) = (f (algebraMap K A D) + f (Y i j) ^ 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa using congrArg f (hB i j)
  simp [gateComplement, gatedW, map_prod, hi, div_eq_mul_inv]

end AlgebraicGate

/-- The parameter of the Bhargava–Burungale square equation. -/
def gateParameter {K : Type*} [Field K] (D u : K) : K :=
  2 * D / (D + u ^ 2) ^ 2

section NormalizedValuation

variable {L : Type*} [Field L]

/-- Additive order of a multiplicative discrete valuation. At zero the order
is represented by 0, so inequalities including zero use the original valuation. -/
def additiveOrder (v : Valuation L ℤᵐ⁰) (x : L) : ℤ :=
  -WithZero.log (v x)

private theorem val_le_val_iff_order_ge (v : Valuation L ℤᵐ⁰) {x y : L}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ additiveOrder v y ≤ additiveOrder v x := by
  rw [additiveOrder, additiveOrder, neg_le_neg_iff,
    WithZero.log_le_log (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]

private theorem val_lt_one_iff_order_pos (v : Valuation L ℤᵐ⁰) {x : L}
    (hx : x ≠ 0) :
    v x < 1 ↔ 0 < additiveOrder v x := by
  rw [← not_le, ← map_one v, val_le_val_iff_order_ge v one_ne_zero hx]
  simp [additiveOrder]

private def intValuationOf (v : Valuation L ℤᵐ⁰) : IntValuation L := by
  refine
    { v := additiveOrder v
      v_zero := by simp [additiveOrder]
      v_one := by simp [additiveOrder]
      v_mul := ?_
      v_inv := ?_
      v_neg := ?_
      v_add_eq_min := ?_ }
  · intro x y hx hy
    simp [additiveOrder, WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy),
      add_comm]
  · intro x hx
    simp [additiveOrder, WithZero.log_inv]
  · intro x
    simp [additiveOrder]
  · intro x y hx hy hxy
    have hvxy : v x ≠ v y := fun h ↦ hxy (by simp [additiveOrder, h])
    change additiveOrder v (x + y) = min (additiveOrder v x) (additiveOrder v y)
    unfold additiveOrder
    rw [v.map_add_of_distinct_val hvxy]
    rcases le_total (v x) (v y) with h | h
    · exact (congrArg (fun i : ℤᵐ⁰ ↦ -WithZero.log i) (max_eq_right h)).trans
        (min_eq_right ((val_le_val_iff_order_ge v hx hy).mp h)).symm
    · exact (congrArg (fun i : ℤᵐ⁰ ↦ -WithZero.log i) (max_eq_left h)).trans
        (min_eq_left ((val_le_val_iff_order_ge v hy hx).mp h)).symm

private theorem additiveOrder_two_ne_zero (v : Valuation L ℤᵐ⁰)
    (h₂ : v (2 : L) = 1) : (2 : L) ≠ 0 := by
  intro h
  simp [h] at h₂

end NormalizedValuation

section LocalIntegralGate

variable {L : Type*} [Field L] [ValuativeRel L]

private theorem mem_integers_iff (v : Valuation L ℤᵐ⁰) [v.Compatible] (x : L) :
    x ∈ 𝒪[L] ↔ v x ≤ 1 := by
  change valuation L x ≤ 1 ↔ v x ≤ 1
  rw [← (valuation L).vle_one_iff, v.vle_one_iff]

private theorem integer_dvd_of_valuation_le (v : Valuation L ℤᵐ⁰) [v.Compatible]
    (q b : 𝒪[L]) (hq : (q : L) ≠ 0) (h : v (b : L) ≤ v (q : L)) :
    q ∣ b := by
  let a : 𝒪[L] := ⟨(b : L) / (q : L), (mem_integers_iff v _).mpr <| by
    rw [map_div₀, div_le_one₀ (by exact zero_lt_iff.mpr (v.ne_zero_iff.mpr hq))]
    exact h⟩
  refine ⟨a, Subtype.ext ?_⟩
  change (b : L) = (q : L) * ((b : L) / (q : L))
  rw [mul_comm, div_mul_cancel₀ _ hq]

private theorem dvd_one_sub_prod {R I : Type*} [CommRing R] [Fintype I]
    (q : R) (w : I → R) (hw : ∀ i, q ∣ w i) :
    q ∣ 1 - ∏ i, (1 - w i) := by
  let Q := Ideal.span {q}
  let f := Ideal.Quotient.mk Q
  have hzero (i : I) : f (w i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hw i))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (1 - ∏ i, (1 - w i)) = 0
  simp [map_prod, hzero]

theorem localComplementIntegral {I J : Type*} [Fintype I] [Fintype J]
    (v : Valuation L ℤᵐ⁰) [v.Compatible] (q : 𝒪[L]) (Y : I → J → L)
    (hpos : 0 < additiveOrder v (q : L))
    (hodd : IsOddInt (additiveOrder v (q : L)))
    (hden : ∀ i j, (q : L) + Y i j ^ 2 ≠ 0) :
    ∃ b : 𝒪[L], (b : L) = 1 - ∏ i, (1 - ∏ j, gatedW (q : L) (Y i j)) ∧
      ((∀ i, ∃ j, 1 ≤ v (Y i j)) → q ∣ b) := by
  classical
  let V := intValuationOf v
  let A := additiveOrder v (q : L)
  have hq : (q : L) ≠ 0 := by
    intro h
    simp [h, additiveOrder] at hpos
  have hw_ne (i : I) (j : J) : gatedW (q : L) (Y i j) ≠ 0 :=
    div_ne_zero hq (hden i j)
  let w (i : I) (j : J) : 𝒪[L] := ⟨gatedW (q : L) (Y i j), by
    apply (mem_integers_iff v _).mpr
    rw [← map_one v, val_le_val_iff_order_ge v (hw_ne i j) one_ne_zero]
    simp only [additiveOrder, map_one, WithZero.log_one, neg_zero]
    exact gatedW_val_nonneg V (q : L) (Y i j) A rfl hpos hodd hq (hden i j)⟩
  refine ⟨1 - ∏ i, (1 - ∏ j, w i j), ?_, ?_⟩
  · change (algebraMap 𝒪[L] L (1 - ∏ i, (1 - ∏ j, w i j))) = _
    simp [map_prod, w]
    rfl
  · intro hfail
    apply dvd_one_sub_prod
    intro i
    obtain ⟨j, hj⟩ := hfail i
    have hY : Y i j ≠ 0 := by
      intro h
      simp [h] at hj
    have hYle : V.v (Y i j) ≤ 0 := by
      rw [← map_one v, val_le_val_iff_order_ge v one_ne_zero hY] at hj
      simpa [V, intValuationOf, additiveOrder] using hj
    have hw : A ≤ V.v (gatedW (q : L) (Y i j)) :=
      gatedW_val_ge_of_nonpos V (q : L) (Y i j) A rfl hpos hodd hq
        (hden i j) hY hYle
    have hq_div_w : q ∣ w i j := integer_dvd_of_valuation_le v q (w i j) hq
      ((val_le_val_iff_order_ge v (hw_ne i j) hq).mpr hw)
    exact hq_div_w.trans (Finset.dvd_prod_of_mem (w i) (Finset.mem_univ j))

/-- A nonzero modulus of positive odd order cannot pass the square test
when the norm is an integral multiple of it, including when the norm is zero. -/
theorem no_square_witness_of_integral_multiple (v : Valuation L ℤᵐ⁰) [v.Compatible]
    (q : 𝒪[L]) (u : L) (hdiv : ∃ b : 𝒪[L], u = (q : L) * (b : L))
    (hpos : 0 < additiveOrder v (q : L)) (hodd : IsOddInt (additiveOrder v (q : L)))
    (h2 : additiveOrder v (2 : L) = 0) (h2ne : (2 : L) ≠ 0) :
    ¬ ∃ s t z : L, (1 - gateParameter (q : L) u) *
        (s ^ 4 - gateParameter (q : L) u ^ 2) *
        (t ^ 4 - gateParameter (q : L) u ^ 2) = z ^ 2 := by
  let V := intValuationOf v
  have hq : (q : L) ≠ 0 := by
    intro h
    simp [h, additiveOrder] at hpos
  apply gated_determinant_norm_test_sound V (q : L) u (additiveOrder v (q : L))
    rfl hpos hodd _ h2 h2ne hq _ rfl
  obtain ⟨b, rfl⟩ := hdiv
  by_cases hb : (b : L) = 0
  · exact Or.inl (by rw [hb, mul_zero])
  · right
    rw [V.v_mul hq hb]
    have h := (mem_integers_iff v (b : L)).mp b.property
    have hh := (val_le_val_iff_order_ge v hb one_ne_zero).mp (by simpa using h)
    change additiveOrder v (q : L) ≤ additiveOrder v (q : L) + additiveOrder v (b : L)
    simpa [additiveOrder] using hh

end LocalIntegralGate

end TotallyRealH10.Sec5_LocalGate
