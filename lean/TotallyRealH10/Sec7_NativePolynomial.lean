import TotallyRealH10.Sec7_IntegerReduction

/-!
# Integer-coefficient polynomials in the native-integer theorem

The manuscript uses a polynomial in a distinguished variable and finitely
many witnesses. Its coefficients and exponent vectors give a fixed input
to the computable reduction on polynomial codes.
-/

namespace TotallyRealH10.Sec7_IntegerReduction

/-- The conclusion about the polynomial in Theorem 1.1, for a fixed field. -/
def DefinesNativeIntegers {K : Type*} [Field K] {r : ℕ}
    (D : MvPolynomial (Fin (r + 1)) ℤ) : Prop :=
  ∀ x : K, (∃ n : ℤ, x = (n : K)) ↔
    ∃ w : Fin r → K, D.eval₂ (Int.castRingHom K) (Fin.cons x w) = 0

/-- Write the coefficient and exponent vector of each nonzero monomial. The
order of the support is immaterial since evaluation sums in a commutative ring. -/
noncomputable def polynomialCode {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : Poly :=
  p.support.toList.map fun m => (p.coeff m, List.ofFn fun j : Fin n => m j)

private theorem evalExp_ofFn {A : Type*} [CommRing A] {n : ℕ}
    (exps : Fin n → ℕ) (x : ℕ → A) :
    evalExp (List.ofFn exps) x = ∏ j : Fin n, x j ^ exps j := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, evalExp, Fin.prod_univ_succ, ih]
    rfl

theorem eval_polynomialCode {A : Type*} [CommRing A] {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) (x : ℕ → A) :
    eval (polynomialCode p) x = p.eval₂ (Int.castRingHom A) (fun j : Fin n => x j) := by
  classical
  simp [eval, polynomialCode, List.map_map, Function.comp_def, evalExp_ofFn,
    Finset.sum_map_toList, MvPolynomial.eval₂_eq']

/-- Transfer a definition with finitely many witnesses to the natural-number
variable indices used by the polynomial compiler. -/
theorem polynomialCode_defines_integers {K : Type*} [Field K] {r : ℕ}
    {D : MvPolynomial (Fin (r + 1)) ℤ} (hD : DefinesNativeIntegers (K := K) D)
    (x : K) :
    (∃ n : ℤ, x = (n : K)) ↔ ∃ w : ℕ → K,
      eval (polynomialCode D) (fun j => if j = 0 then x else w (j - 1)) = 0 := by
  rw [hD x]
  constructor
  · rintro ⟨w, hw⟩
    let ws (i : ℕ) : K := if h : i < r then w ⟨i, h⟩ else 0
    refine ⟨ws, ?_⟩
    rw [eval_polynomialCode]
    convert hw using 2
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [ws]
  · rintro ⟨ws, hw⟩
    refine ⟨fun i => ws i, ?_⟩
    rw [eval_polynomialCode] at hw
    convert hw using 2
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

end TotallyRealH10.Sec7_IntegerReduction
