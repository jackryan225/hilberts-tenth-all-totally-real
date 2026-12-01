import TotallyRealH10.Sec2_CMAction
import TotallyRealH10.Sec2_MordellWeilDescent

/-! # The degree-three isogeny and the Mordell–Weil rank test -/

namespace TotallyRealH10.Sec2_MarkedCurvePoints

open WeierstrassCurve.Affine Classical

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F]
  (hz : E.zeta ^ 2 + E.zeta + 1 = 0)

include hz in
private theorem rotated_nonsingular {x y : E.F} (h : E.curve.toAffine.Nonsingular x y) :
    E.curve.toAffine.Nonsingular (E.zeta * x) y := by
  apply model_nonsingular E.B_ne_zero
  rw [mul_pow, show E.zeta ^ 3 = 1 by linear_combination (E.zeta - 1) * hz, one_mul]
  exact (model_equation E.B x y).mp h.1

private theorem cm_some {x y : E.F} (h : E.curve.toAffine.Nonsingular x y) :
    cm E hz (Point.some x y h) = Point.some (E.zeta*x) y (rotated_nonsingular E hz h) :=
by
  symm
  apply (cm_coordinates_iff E hz _ _).mp
  exact ⟨rfl, rfl⟩

/-- Three successive CM rotations lie on one horizontal line. At x=0 the
horizontal tangent gives the same relation on the exceptional points. -/
theorem cm_add_rotate (P : E.points) :
    P + cm E hz P = -(cm E hz (cm E hz P)) := by
  cases P with
  | zero => change (0 : E.points) + _ = _; simp [← Point.zero_def]
  | some x y h =>
    simp only [cm_some, Point.neg_some]
    have hz1 : E.zeta ≠ 1 := by intro h1; rw [h1] at hz; norm_num at hz
    have hx0 : x = E.zeta * x → x = 0 := by
      intro he
      exact (mul_eq_zero.mp (show (E.zeta - 1) * x = 0 by linear_combination -he)).resolve_left
        (sub_ne_zero.mpr hz1)
    have hn : ¬(x = E.zeta*x ∧ y = E.curve.toAffine.negY (E.zeta*x) y) := by
      rintro ⟨he,hy⟩
      have hx := hx0 he
      subst x
      have hc := (model_equation E.B 0 y).mp h.1
      simp only [zero_pow (by decide : 3 ≠ 0), mul_eq_zero] at hc
      change y = -y - 0 * (E.zeta * 0) - E.B at hy
      rcases hc with h0 | h0
      · exact E.B_ne_zero (by linear_combination hy - 2*h0)
      · exact E.B_ne_zero (by linear_combination -hy + 2*h0)
    have hs : E.curve.toAffine.slope x (E.zeta * x) y y = 0 := by
      by_cases he : x = E.zeta*x
      · rw [slope_of_Y_ne he fun hy => hn ⟨he,hy⟩]
        simp [hx0 he, MarkedCarrier.curve]
      · rw [slope_of_X_ne he]
        simp
    rw [Point.add_some hn, Point.some.injEq]
    constructor
    · simp only [addX, hs]
      simp [MarkedCarrier.curve]
      linear_combination -x * hz
    · simp only [addY, negY, negAddY, hs]
      simp [MarkedCarrier.curve]

/-- On the point group, the third power of the coordinate rotation is the identity. -/
theorem cm_cube (P : E.points) : cm E hz (cm E hz (cm E hz P)) = P := by
  have h1 := cm_add_rotate E hz P
  have h2 := cm_add_rotate E hz (cm E hz P)
  abel_nf at *
  grind

/-- The Eisenstein-integer action on the point group, using the actual
coordinate rotation for the image of the ring generator. -/
noncomputable abbrev eisensteinModule (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : Module EisensteinInt E.points where
  smul r P := r.re • P + r.im • cm E hz P
  one_smul P := by change (1 : ℤ) • P + (0 : ℤ) • cm E hz P = P; simp
  mul_smul r s P := by
    have hh : cm E hz (cm E hz P) = -(P + cm E hz P) := by
      rw [cm_add_rotate E hz, neg_neg]
    change (r*s).re • P + (r*s).im • cm E hz P =
      r.re • (s.re • P + s.im • cm E hz P) +
      r.im • cm E hz (s.re • P + s.im • cm E hz P)
    simp only [EisensteinInt.mul_re, EisensteinInt.mul_im, map_add, map_zsmul, hh]
    module
  smul_add r P Q := by
    change r.re • (P+Q) + r.im • cm E hz (P+Q) =
      (r.re • P + r.im • cm E hz P) + (r.re • Q + r.im • cm E hz Q)
    simp [smul_add]
    abel
  smul_zero r := by change r.re • (0 : E.points) + r.im • cm E hz 0 = 0; simp
  add_smul r s P := by
    change (r.re+s.re) • P + (r.im+s.im) • cm E hz P =
      (r.re • P + r.im • cm E hz P) + (s.re • P + s.im • cm E hz P)
    simp [add_smul]
    abel
  zero_smul P := by change (0 : ℤ) • P + (0 : ℤ) • cm E hz P = 0; simp

theorem eisenstein_generator_action (P : E.points) :
    let _ := eisensteinModule E hz
    EisensteinInt.omega • P = cm E hz P := by
  change (0 : ℤ) • P + (1 : ℤ) • cm E hz P = _
  simp

/-- For this curve an actual nine-element isogeny quotient suffices for
additive Mordell–Weil rank two. The kernel and square of the isogeny are
computed here directly from the group law. -/
theorem rank_two_of_phi_index [Module.Finite ℤ E.points]
    (hIndex : (phi E hz).range.index = 9) : Module.finrank ℤ E.points = 2 := by
  let c := cm E hz
  let u : E.points ≃+ E.points :=
    { (-c) with
      invFun := fun P => -c (c P)
      left_inv := fun P => by simp [c, cm_cube]
      right_inv := fun P => by simp [c, cm_cube] }
  apply Sec2_MordellWeilDescent.rank_of_index_nine (phi E hz) u _ (phi_kernel_card E hz) hIndex
  intro P
  change (P - c P) - c (P - c P) = -(c (3 • P))
  rw [map_sub, map_nsmul]
  have h : P + c P = -c (c P) := cm_add_rotate E hz P
  rw [show c (c P) = -(P + c P) by rw [h, neg_neg]]
  abel

/-- The first two terminal valuations in §2.4 distinguish all nine possible
pairs. The two points with valuation vectors (1,1) and (1,2) suffice. -/
private theorem terminal_evaluation_surjective {M : Type*} [AddCommGroup M]
    (v : M →+ ZMod 3 × ZMod 3) (t u : M) (ht : v t = (1,1)) (hu : v u = (1,2)) :
    Function.Surjective v := by
  rintro ⟨a,b⟩
  refine ⟨(2*a-b).val • t + (b-a).val • u, ?_⟩
  rw [map_add, map_nsmul, map_nsmul, ht, hu]
  ext <;> simp [nsmul_eq_mul] <;> ring

/-- A Selmer upper bound and the two terminal valuation vectors imply the
rank calculation on the actual point group. The construction of the descent
map and the verification of the local evaluations are arithmetic inputs. -/
theorem rank_two_of_terminal_evaluations [Module.Finite ℤ E.points]
    {S : Type*} [AddCommGroup S] [Module (ZMod 3) S] [FiniteDimensional (ZMod 3) S]
    (desc : E.points ⧸ (phi E hz).range → S) (hd : Function.Injective desc)
    (hSel : Module.finrank (ZMod 3) S ≤ 2)
    (v : (E.points ⧸ (phi E hz).range) →+ ZMod 3 × ZMod 3)
    (T P : E.points)
    (ht : v (QuotientAddGroup.mk T) = (1,1)) (hp : v (QuotientAddGroup.mk P) = (1,2)) :
    Module.finrank ℤ E.points = 2 := by
  classical
  let _ : Finite S := Module.finite_of_finite (ZMod 3)
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofInjective desc hd
  apply rank_two_of_phi_index E hz
  change Nat.card (E.points ⧸ (phi E hz).range) = 9
  rw [Nat.card_eq_fintype_card]
  apply Nat.le_antisymm
  · calc
      _ ≤ Fintype.card S := Fintype.card_le_of_injective desc hd
      _ = 3 ^ Module.finrank (ZMod 3) S := by rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
      _ ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hSel
  · have hl := Fintype.card_le_of_surjective v (terminal_evaluation_surjective v _ _ ht hp)
    simpa [Fintype.card_prod, ZMod.card] using hl

end TotallyRealH10.Sec2_MarkedCurvePoints
