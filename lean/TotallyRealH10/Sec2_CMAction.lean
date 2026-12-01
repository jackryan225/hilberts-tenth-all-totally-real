import TotallyRealH10.Sec2_MarkedCurvePoints

namespace TotallyRealH10.Sec2_MarkedCurvePoints

open Classical

private def ScalingGraph {F : Type*} [Field F] {B C : F} (a b : F) :
    (model B).toAffine.Point → (model C).toAffine.Point → Prop
  | .zero, .zero => True
  | .some x y _, .some x' y' _ => x' = a*x ∧ y' = b*y
  | _, _ => False

private noncomputable def scaleTo {F : Type*} [Field F] (B C a b : F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) (hC : b * B = C) :
    (model B).toAffine.Point →+ (model C).toAffine.Point :=
  hC ▸ scale B a b ha hb hab

private theorem scaleTo_graph {F : Type*} [Field F] (B C a b : F) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ^ 3 = b ^ 2) (hC : b * B = C) (P : (model B).toAffine.Point) :
    ScalingGraph a b P (scaleTo B C a b ha hb hab hC P) := by
  subst C
  cases P with
  | zero => trivial
  | some => exact ⟨rfl, rfl⟩

variable {K : TotallyRealField} (E : MarkedCarrier K)

private theorem zeta_ne_zero (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.zeta ≠ 0 := by
  intro h
  simp [h] at hz

private theorem cube_zeta (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.zeta ^ 3 = (1 : E.F)^2 := by
  linear_combination (E.zeta - 1) * hz

/-- The actual CM endomorphism of the point group induced by the coordinate scaling. -/
noncomputable def cm (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.points →+ E.points :=
  scaleTo E.B E.B E.zeta 1 (zeta_ne_zero E hz) one_ne_zero (cube_zeta E hz) (one_mul _)

theorem cm_coordinates (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) :
    E.CMCoordinates P (cm E hz P) := by
  have h : ScalingGraph E.zeta 1 P (cm E hz P) := scaleTo_graph _ _ _ _ _ _ _ _ _
  generalize cm E hz P = Q at h ⊢
  cases P <;> cases Q <;> simp_all [ScalingGraph, MarkedCarrier.CMCoordinates]

/-- The CM coordinates determine the image point uniquely, including at infinity. -/
theorem cm_coordinates_iff (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P Q : E.points) :
    E.CMCoordinates P Q ↔ Q = cm E hz P := by
  refine ⟨fun h => ?_, fun h => h ▸ cm_coordinates E hz P⟩
  have h' := cm_coordinates E hz P
  generalize cm E hz P = R at h' ⊢
  cases P <;> cases Q <;> cases R <;> simp_all [MarkedCarrier.CMCoordinates]

/-- The descent isogeny on the actual marked group. -/
noncomputable def phi (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.points →+ E.points :=
  AddMonoidHom.id _ - cm E hz

private theorem phi_ker_mem (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) :
    P ∈ (phi E hz).ker ↔ E.CMCoordinates P P := by
  change P - cm E hz P = 0 ↔ _
  rw [sub_eq_zero, cm_coordinates_iff]

def kernelPointZeroY [CharZero E.F] : E.points :=
  .some 0 0 (model_nonsingular E.B_ne_zero (by simp))

def kernelPointNegB [CharZero E.F] : E.points :=
  .some 0 (-E.B) (model_nonsingular E.B_ne_zero (by simp))

theorem phi_ker_iff [CharZero E.F] (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) :
    P ∈ (phi E hz).ker ↔ P = 0 ∨ P = kernelPointZeroY E ∨ P = kernelPointNegB E := by
  rw [phi_ker_mem]
  have hz1 : E.zeta ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
  | some x y h =>
    change (x = E.zeta * x ∧ y = y) ↔ _
    have hxiff : x = E.zeta * x ↔ x = 0 := by
      constructor
      · intro hh
        have hm : (E.zeta - 1) * x = 0 := by linear_combination -hh
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hz1)
      · rintro rfl
        simp
    rw [hxiff]
    constructor
    · rintro ⟨rfl, _⟩
      have he := (model_equation E.B 0 y).mp h.1
      simp only [zero_pow (by decide : 3 ≠ 0), mul_eq_zero] at he
      rcases he with rfl | hy
      · exact Or.inr (Or.inl rfl)
      · have : y = -E.B := eq_neg_of_add_eq_zero_left hy
        subst y
        exact Or.inr (Or.inr rfl)
    · rintro (h0 | h1 | h2)
      · cases h0
      · cases h1
        exact ⟨rfl, rfl⟩
      · cases h2
        exact ⟨rfl, rfl⟩

theorem phi_kernel_card [CharZero E.F] (hz : E.zeta ^ 2 + E.zeta + 1 = 0) :
    Nat.card (phi E hz).ker = 3 := by
  let points : Fin 3 → (phi E hz).ker :=
    ![⟨0, (phi E hz).ker.zero_mem⟩,
      ⟨kernelPointZeroY E, (phi_ker_iff E hz _).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨kernelPointNegB E, (phi_ker_iff E hz _).mpr (Or.inr (Or.inr rfl))⟩]
  have hfind : Function.Bijective points := by
    constructor
    · intro i j h
      have hval := congrArg Subtype.val h
      let yCoord : E.points → E.F
        | .zero => 0
        | .some _ y _ => y
      have hd : kernelPointZeroY E ≠ kernelPointNegB E := by
        intro hEq
        have hy : (0 : E.F) = -E.B := congrArg yCoord hEq
        exact E.B_ne_zero (neg_eq_zero.mp hy.symm)
      have hfirst : kernelPointZeroY E ≠ 0 := fun hEq => by cases hEq
      have hsecond : kernelPointNegB E ≠ 0 := fun hEq => by cases hEq
      fin_cases i <;> fin_cases j <;> simp_all [points, eq_comm]
    · rintro ⟨P, hp⟩
      rcases (phi_ker_iff E hz P).mp hp with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective points hfind)).symm

end TotallyRealH10.Sec2_MarkedCurvePoints
