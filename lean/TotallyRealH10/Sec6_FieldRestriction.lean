import TotallyRealH10.FieldCoordinateEquations
import Mathlib

/-! # Polynomial equations over a finite extension in base-field coordinates -/

namespace TotallyRealH10.Sec6_FieldRestriction

open MvPolynomial

variable {K F σ ι : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype ι] [Fintype σ]

/-- Apply a base-field linear functional to the coefficients of a polynomial.
It commutes with evaluation at a tuple of base-field elements. -/
noncomputable def coefficientComponent (l : F →ₗ[K] K) (p : MvPolynomial σ F) :
    MvPolynomial σ K := ∑ d ∈ p.support, monomial d (l (p.coeff d))

theorem eval_coefficientComponent (l : F →ₗ[K] K) (p : MvPolynomial σ F) (x : σ → K) :
    eval x (coefficientComponent l p) = l (eval (fun j => algebraMap K F (x j)) p) := by
  classical
  rw [coefficientComponent, map_sum, eval_eq']
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial]
  have hprod : (∏ j, (algebraMap K F (x j)) ^ m j) =
      algebraMap K F (∏ j, (x j) ^ m j) := by simp [map_prod]
  rw [hprod, mul_comm (p.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simp [Finsupp.prod_pow]

noncomputable def expandVariables (b : Module.Basis ι K F) (p : MvPolynomial σ F) :
    MvPolynomial (σ × ι) F :=
  aeval (fun j : σ => ∑ i : ι, C (b i) * X (j,i)) p

noncomputable def assemble (b : Module.Basis ι K F) (x : σ × ι → K) (j : σ) : F :=
  ∑ i, x (j,i) • b i

omit [Fintype σ] in
theorem eval_expandVariables (b : Module.Basis ι K F) (p : MvPolynomial σ F) (x : σ × ι → K) :
    eval (fun i => algebraMap K F (x i)) (expandVariables b p) = eval (assemble b x) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [expandVariables]
  | add p q hp hq => simpa [expandVariables, map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [expandVariables, map_mul, aeval_X, eval_X, map_sum, eval_C] at *
    rw [hp]
    simp [assemble, Algebra.smul_def, mul_comm]

/-- One extension-field equation is equivalent to one base-field equation
per basis element, with all extension variables expanded in the same basis. -/
theorem zero_iff_coordinate_equations (b : Module.Basis ι K F) (p : MvPolynomial σ F)
    (x : σ × ι → K) :
    eval (assemble b x) p = 0 ↔
      ∀ i, eval x (coefficientComponent (b.coord i) (expandVariables b p)) = 0 := by
  simp_rw [eval_coefficientComponent, eval_expandVariables]
  constructor
  · intro h i
    rw [h, map_zero]
  · intro h
    apply b.repr.injective
    ext i
    simpa using h i

/-- Restriction of scalars commutes with existential projection. Free
coordinates remain fixed while a single base-field tuple represents each
extension-field witness for all equations at once. -/
theorem exists_system_iff {τ κ : Type*} [Fintype τ] (b : Module.Basis ι K F)
    (ps : κ → MvPolynomial (σ ⊕ τ) F) (x : σ × ι → K) :
    (∃ y : τ → F, ∀ j, eval (Sum.elim (assemble b x) y) (ps j) = 0) ↔
    ∃ z : τ × ι → K, ∀ j i, eval (fun ji : (σ ⊕ τ) × ι =>
      ji.1.elim (fun a => x (a,ji.2)) (fun a => z (a,ji.2)))
        (coefficientComponent (b.coord i) (expandVariables b (ps j))) = 0 := by
  classical
  let tuple (z : τ × ι → K) (ji : (σ ⊕ τ) × ι) : K :=
    ji.1.elim (fun a => x (a,ji.2)) (fun a => z (a,ji.2))
  have htuple (z : τ × ι → K) :
      assemble b (tuple z) = Sum.elim (assemble b x) (assemble b z) := by
    funext j
    cases j <;> rfl
  constructor
  · rintro ⟨y, hy⟩
    let z (ji : τ × ι) := b.repr (y ji.1) ji.2
    have hz : assemble b z = y := by
      funext j
      exact b.sum_repr (y j)
    refine ⟨z, fun j => (zero_iff_coordinate_equations b (ps j) (tuple z)).mp ?_⟩
    rw [htuple, hz]
    exact hy j
  · rintro ⟨z, hz⟩
    refine ⟨assemble b z, fun j => ?_⟩
    rw [← htuple]
    exact (zero_iff_coordinate_equations b (ps j) (tuple z)).mpr (hz j)

end TotallyRealH10.Sec6_FieldRestriction
