import TotallyRealH10.ExternalInputs
import Mathlib.FieldTheory.PrimitiveElement

set_option autoImplicit false

namespace TotallyRealH10.Sec7_NumberFieldParameters

/-!
# Eliminating number-field coefficients from a Diophantine definition

Write each coefficient as a rational polynomial in a primitive element. The
extra witness for this element is constrained by its minimal polynomial. Each
root in the field gives a field automorphism, so replacing the primitive
element by any such root preserves an automorphism-invariant predicate.
-/

open MvPolynomial

variable {K : Type} [Field K] [NumberField K]

/-- A root in `K` of the minimal polynomial of a generator gives an
automorphism of `K`, even when `K / ℚ` is not normal. -/
theorem exists_automorphism_of_root (basis : PowerBasis ℚ K) {θ : K}
    (hθ : Polynomial.aeval θ (minpoly ℚ basis.gen) = 0) :
    ∃ σ : K ≃ₐ[ℚ] K, σ basis.gen = θ := by
  let lift := basis.lift θ hθ
  exact ⟨AlgEquiv.ofBijective lift lift.bijective, basis.lift_gen θ hθ⟩

private noncomputable def coefficientPolynomial (basis : PowerBasis ℚ K) (c : K) :
    Polynomial ℚ :=
  (basis.exists_eq_aeval' c).choose

private theorem aeval_coefficientPolynomial (basis : PowerBasis ℚ K) (c : K) :
    Polynomial.aeval basis.gen (coefficientPolynomial basis c) = c :=
  (basis.exists_eq_aeval' c).choose_spec.symm

/-- The parameter is placed immediately after the free variable. -/
private def variableIndex {m : ℕ} (i : Fin (m + 1)) : Fin (m + 2) :=
  Fin.cases 0 (fun j => j.succ.succ) i

private noncomputable def withParameter {m : ℕ} (basis : PowerBasis ℚ K)
    (p : MvPolynomial (Fin (m + 1)) K) : MvPolynomial (Fin (m + 2)) ℚ :=
  ∑ d ∈ p.support,
    Polynomial.aeval (X (Fin.succ 0)) (coefficientPolynomial basis (p.coeff d)) *
      ∏ i : Fin (m + 1), X (variableIndex i) ^ d i

private theorem aeval_parameter {m : ℕ} (x : K) (w : Fin (m + 1) → K)
    (p : Polynomial ℚ) :
    aeval (R := ℚ) (Fin.cons x w) (Polynomial.aeval (X (Fin.succ 0)) p) =
      Polynomial.aeval (w 0) p := by
  rw [← Polynomial.aeval_algHom_apply (aeval (R := ℚ) (Fin.cons x w)), aeval_X, Fin.cons_succ]

private theorem aeval_withParameter {m : ℕ} (basis : PowerBasis ℚ K)
    (p : MvPolynomial (Fin (m + 1)) K) (σ : K ≃ₐ[ℚ] K)
    (x : K) (y : Fin m → K) :
    aeval (Fin.cons (σ x) (Fin.cons (σ basis.gen) (fun j => σ (y j))))
      (withParameter basis p) = σ (eval (Fin.cons x y) p) := by
  rw [withParameter, MvPolynomial.eval_eq', map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_prod, map_pow, aeval_parameter, MvPolynomial.aeval_X, Fin.cons_zero]
  rw [Polynomial.aeval_algHom_apply σ, aeval_coefficientPolynomial]
  refine congrArg (σ (p.coeff d) * ·) (Finset.prod_congr rfl fun i _ => ?_)
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [variableIndex]

/-- An automorphism-invariant Diophantine predicate over a number field has
a finite system with rational coefficients. All its witnesses still range
over the original number field. -/
theorem isDiophantine_exists_rational_system {P : K → Prop}
    (hP : TotallyRealH10.IsDiophantine P)
    (hInvariant : ∀ (σ : K ≃ₐ[ℚ] K) (x : K), P x ↔ P (σ x)) :
    ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) ℚ),
      0 < m ∧ ∀ x : K, P x ↔ ∃ y : Fin m → K,
        ∀ i : Fin k, (sys i).eval₂ (algebraMap ℚ K) (Fin.cons x y) = 0 := by
  obtain ⟨m, k, sys, hsys⟩ := hP
  let basis : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  let rootEquation : MvPolynomial (Fin (m + 2)) ℚ :=
    Polynomial.aeval (X (Fin.succ 0)) (minpoly ℚ basis.gen)
  refine ⟨m + 1, k + 1, Fin.cons rootEquation (fun i => withParameter basis (sys i)), Nat.zero_lt_succ _, ?_⟩
  intro x
  simp only [← MvPolynomial.aeval_def, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hsys x).mp hx
    refine ⟨Fin.cons basis.gen y, ?_, fun i => ?_⟩
    · dsimp only [rootEquation]
      rw [aeval_parameter, Fin.cons_zero]
      exact minpoly.aeval ℚ basis.gen
    · simpa [hy i] using aeval_withParameter basis (sys i) (AlgEquiv.refl : K ≃ₐ[ℚ] K) x y
  · rintro ⟨w, hw, hsysw⟩
    have hroot : Polynomial.aeval (w 0) (minpoly ℚ basis.gen) = 0 := by
      dsimp only [rootEquation] at hw
      rwa [aeval_parameter] at hw
    obtain ⟨σ, hσ⟩ := exists_automorphism_of_root basis hroot
    have hx : P (σ.symm x) := by
      refine (hsys (σ.symm x)).mpr ⟨fun j => σ.symm (Fin.tail w j), fun i => ?_⟩
      have heval := aeval_withParameter basis (sys i) σ (σ.symm x)
        (fun j => σ.symm (Fin.tail w j))
      simp only [AlgEquiv.apply_symm_apply, hσ, Fin.cons_self_tail] at heval
      exact σ.injective ((heval.symm.trans (hsysw i)).trans (map_zero σ).symm)
    simpa only [AlgEquiv.apply_symm_apply] using (hInvariant σ (σ.symm x)).mp hx

/-- The predicate defining the ordinary integers is fixed by all field
automorphisms, since these preserve each integer cast. -/
theorem integer_exists_rational_system
    (h : TotallyRealH10.IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (Fin (m + 1)) ℚ),
      0 < m ∧ ∀ x : K, (∃ n : ℤ, x = (n : K)) ↔ ∃ y : Fin m → K,
        ∀ i : Fin k, (sys i).eval₂ (algebraMap ℚ K) (Fin.cons x y) = 0 := by
  apply isDiophantine_exists_rational_system h
  intro σ x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, map_intCast σ n⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, σ.injective (hn.trans (map_intCast σ n).symm)⟩

end TotallyRealH10.Sec7_NumberFieldParameters
