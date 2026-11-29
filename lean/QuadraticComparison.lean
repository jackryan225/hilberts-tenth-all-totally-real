import NormBaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A tensor product split by two embeddings of a quadratic field

If two embeddings of a quadratic extension land in the same field, the
comparison algebra has two factors. Its scalar map remembers both embeddings.
-/

open scoped TensorProduct

namespace EtaleNorm

variable {F K H : Type*} [Field F] [Field K] [Field H] [Algebra F K] [Algebra F H]
    [FiniteDimensional F K]

/-- The action of a quadratic field on the product through its two embeddings. -/
abbrev comparisonAlgebra (s t : K →ₐ[F] H) : Algebra K (H × H) :=
  (s.prod t).toRingHom.toAlgebra

/-- Evaluation in the two embeddings, first using the coefficient field H as scalars. -/
private noncomputable def evaluationEquiv (hd : Module.finrank F K = 2)
    (s t : K →ₐ[F] H) (hne : s ≠ t) : H ⊗[F] K ≃ₐ[H] H × H := by
  let f := AlgHom.liftEquiv F H K (H × H) (s.prod t)
  have pure (u : H) (a : K) : f (u ⊗ₜ[F] a) = (u * s a, u * t a) := rfl
  have surj : Function.Surjective f := by
    obtain ⟨z, hz⟩ : ∃ z, s z ≠ t z := by
      by_contra! h
      exact hne (AlgHom.ext h)
    rintro ⟨x, y⟩
    let v := (x - y) / (s z - t z)
    let u := x - v * s z
    refine ⟨u ⊗ₜ[F] 1 + v ⊗ₜ[F] z, ?_⟩
    rw [map_add, pure, pure, map_one, map_one]
    apply Prod.ext
    · change u * 1 + v * s z = x
      simp [u]
    · change u * 1 + v * t z = y
      dsimp [u, v]
      field_simp [sub_ne_zero.mpr hz]
      ring
  have dim_eq : Module.finrank H (H ⊗[F] K) = Module.finrank H (H × H) := by
    rw [Module.finrank_baseChange, hd, Module.finrank_prod, Module.finrank_self]
  exact AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim_eq).mpr surj, surj⟩

/-- The tensor product as a K-algebra, with its actual K-action on each factor. -/
noncomputable def quadraticComparison (hd : Module.finrank F K = 2)
    (s t : K →ₐ[F] H) (hne : s ≠ t) :
    letI := comparisonAlgebra s t
    K ⊗[F] H ≃ₐ[K] H × H := by
  let e := (Algebra.TensorProduct.comm F K H).toRingEquiv.trans
    (evaluationEquiv hd s t hne).toRingEquiv
  letI := comparisonAlgebra s t
  exact AlgEquiv.ofRingEquiv (f := e) fun a ↦ by
    change (1 * s a, 1 * t a) = (s a, t a)
    simp

theorem quadraticComparison_tmul (hd : Module.finrank F K = 2) (s t : K →ₐ[F] H)
    (hne : s ≠ t) (a : K) (h : H) :
    quadraticComparison hd s t hne (a ⊗ₜ[F] h) = (h * s a, h * t a) := rfl

/-- An element of H enters the product diagonally. Its norm for the displayed K-action
is its full norm to F, embedded in K. -/
theorem quadraticComparison_norm [FiniteDimensional F H] (hd : Module.finrank F K = 2)
    (s t : K →ₐ[F] H) (hne : s ≠ t) (h : H) :
    letI := comparisonAlgebra s t
    Algebra.norm K (h, h) = algebraMap F K (Algebra.norm F h) := by
  let _ := comparisonAlgebra s t
  have hn := norm_baseChange_equiv F (quadraticComparison hd s t hne) h
  simpa only [quadraticComparison_tmul, map_one, mul_one] using hn

end EtaleNorm
