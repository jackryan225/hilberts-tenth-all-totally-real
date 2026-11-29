import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Norm.Basic

/-! # Determinant norms after scalar extension and reduction

We put the new scalar ring on the left of the tensor product, so its algebra
structure is the standard one in mathlib.
-/

open scoped TensorProduct

namespace EtaleNorm

variable (R : Type*) {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable [Module.Free R B] [Module.Finite R B]

/-- Formation of the determinant norm commutes with any change of scalars. -/
theorem norm_baseChange (A : Type*) [CommRing A] [Algebra R A] (b : B) :
    Algebra.norm A ((1 : A) ⊗ₜ[R] b) = algebraMap R A (Algebra.norm R b) := by
  rw [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange,
    Algebra.norm_apply]

/-- All characteristic-polynomial coefficients of the distinguished lift descend
from the starting ring, including when the tensor product splits. -/
theorem charpoly_baseChange (A : Type*) [CommRing A] [Algebra R A] (b : B) :
    (Algebra.lmul A (A ⊗[R] B) ((1 : A) ⊗ₜ[R] b)).charpoly =
      (Algebra.lmul R B b).charpoly.map (algebraMap R A) := by
  rw [← Algebra.baseChange_lmul, LinearMap.charpoly_baseChange]

/-- The same identity in any algebra model of the *whole* scalar extension. -/
theorem norm_baseChange_equiv {A D : Type*} [CommRing A] [Algebra R A]
    [CommRing D] [Algebra A D] (e : A ⊗[R] B ≃ₐ[A] D) (b : B) :
    Algebra.norm A (e ((1 : A) ⊗ₜ[R] b)) = algebraMap R A (Algebra.norm R b) := by
  rw [Algebra.norm_eq_of_algEquiv, norm_baseChange]

variable {R}

/-- Congruent elements of a finite free algebra have congruent norms. -/
theorem norm_sub_mem (I : Ideal R) (b c : B)
    (h : b - c ∈ I.map (algebraMap R B)) :
    Algebra.norm R b - Algebra.norm R c ∈ I := by
  let g : B →ₐ[R] (R ⧸ I) ⊗[R] B := Algebra.TensorProduct.includeRight
  have hker : I.map (algebraMap R B) ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change g (algebraMap R B r) = 0
    rw [g.commutes, IsScalarTower.algebraMap_apply R (R ⧸ I) ((R ⧸ I) ⊗[R] B)]
    exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.mpr hr)).trans (map_zero _)
  have hg : g b = g c := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hker h
  apply Ideal.Quotient.eq.mp
  change algebraMap R (R ⧸ I) _ = algebraMap R (R ⧸ I) _
  rw [← norm_baseChange, ← norm_baseChange]
  exact congrArg (Algebra.norm (R ⧸ I)) hg

/-- In particular, the determinant norm sends 1 modulo the extended ideal to 1 modulo I. -/
theorem norm_sub_one_mem (I : Ideal R) (b : B) (h : b - 1 ∈ I.map (algebraMap R B)) :
    Algebra.norm R b - 1 ∈ I := by
  simpa only [map_one] using norm_sub_mem I b 1 h

/-- The norm of a pair is the product of the two determinant norms. -/
theorem norm_pair {C : Type*} [CommRing C] [Algebra R C]
    [Module.Free R C] [Module.Finite R C] (b : B) (c : C) :
    Algebra.norm R (b, c) = Algebra.norm R b * Algebra.norm R c := by
  exact LinearMap.det_prodMap (Algebra.lmul R B b) (Algebra.lmul R C c)

/-- The factors of a finite product may have different ranks and different scalar actions. -/
theorem norm_pi (R : Type*) [CommRing R] : ∀ {ι : Type*} [Fintype ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)] (b : ∀ i, C i),
    Algebra.norm R b = ∏ i, Algebra.norm R (b i) := by
  classical
  apply Fintype.induction_empty_option
  · intro α β _ e ih C _ _ _ _ b
    let _ : Fintype α := .ofEquiv β e.symm
    calc
      Algebra.norm R b =
          Algebra.norm R ((AlgEquiv.piCongrLeft R C e).symm b) :=
        (Algebra.norm_eq_of_algEquiv _ _).symm
      _ = ∏ i : α, Algebra.norm R (b (e i)) := ih _
      _ = ∏ i : β, Algebra.norm R (b i) := e.prod_comp (fun i ↦ Algebra.norm R (b i))
  · intro C _ _ _ _ b
    rw [Subsingleton.elim b 1, map_one, Fintype.prod_empty]
  · intro α _ ih C _ _ _ _ b
    let e : (∀ i, C i) ≃ₐ[R] C none × (∀ i : α, C (some i)) :=
      { RingEquiv.piOptionEquivProd with commutes' := fun _ ↦ rfl }
    calc
      Algebra.norm R b = Algebra.norm R (e b) := (Algebra.norm_eq_of_algEquiv _ _).symm
      _ = Algebra.norm R (b none) * Algebra.norm R (fun i : α ↦ b (some i)) := norm_pair _ _
      _ = ∏ i, Algebra.norm R (b i) := by rw [ih, Fintype.prod_option]

/-- A single component divisible by a base scalar supplies that scalar to the
power of the component rank in the norm of the whole tuple. -/
theorem pow_dvd_prod_norm_of_factor {ι : Type*} [Finite ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (q : R) (b : ∀ i, C i) (j : ι) (h : algebraMap R (C j) q ∣ b j) :
    q ^ Module.finrank R (C j) ∣ Algebra.norm R b := by
  classical
  let _ := Fintype.ofFinite ι
  rw [norm_pi R]
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i ↦ Algebra.norm R (b i)) (Finset.mem_univ j))
  obtain ⟨c, hc⟩ := h
  exact ⟨Algebra.norm R c, by rw [hc, map_mul, Algebra.norm_algebraMap]⟩

/-- Over a local base a nonunit in the algebra forces the norm into the maximal ideal. -/
theorem norm_mem_maximalIdeal_iff [IsLocalRing R] (b : B) :
    Algebra.norm R b ∈ IsLocalRing.maximalIdeal R ↔ ¬ IsUnit b := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Algebra.norm_apply,
    ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]

/-- Componentwise divisibility by a base scalar gives divisibility of the product algebra norm. -/
theorem prod_norm_dvd_sub_one {ι : Type*} [Finite ι] {C : ι → Type*}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)]
    (q : R) (b : ∀ i, C i) (h : ∀ i, algebraMap R (C i) q ∣ b i - 1) :
    q ∣ Algebra.norm R b - 1 := by
  classical
  let _ := Fintype.ofFinite ι
  choose y hy using h
  apply Ideal.mem_span_singleton.mp
  apply norm_sub_one_mem (Ideal.span {q})
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact ⟨y, funext hy⟩

/-- Vanishing of the reduced norm of an integral tuple can be tested at any one factor. -/
theorem prod_norm_mem_maximalIdeal_iff {ι : Type*} [Finite ι] {C : ι → Type*}
    [IsLocalRing R] [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)]
    [∀ i, Module.Free R (C i)] [∀ i, Module.Finite R (C i)] (b : ∀ i, C i) :
    Algebra.norm R b ∈ IsLocalRing.maximalIdeal R ↔ ∃ i, ¬ IsUnit (b i) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [norm_mem_maximalIdeal_iff, Pi.isUnit_iff, Classical.not_forall]

/-- The rational witness in a base change of a number field. -/
theorem rational_norm {H K : Type*} [Field H] [NumberField H] [CommRing K] [Algebra ℚ K]
    (x : H) : Algebra.norm K ((1 : K) ⊗ₜ[ℚ] x) = algebraMap ℚ K (Algebra.norm ℚ x) :=
  norm_baseChange ℚ K x

end EtaleNorm
