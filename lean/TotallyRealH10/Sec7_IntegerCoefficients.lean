import TotallyRealH10.Sec7_NativePolynomial
import TotallyRealH10.Sec7_NumberFieldParameters

/-!
# One integer-coefficient equation for a rational polynomial system

All equations share the same variables. Over an ordered field their squares
can be summed before clearing denominators, so the conversion preserves the
witness tuple, including for an empty system.
-/

namespace TotallyRealH10.Sec7_IntegerCoefficients

open MvPolynomial

theorem clear_rational_coefficients {σ : Type*} (p : MvPolynomial σ ℚ) :
    ∃ (D : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      map (Int.castRingHom ℚ) D = C (b : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨C q.num, q.den, by exact_mod_cast q.den_ne_zero, ?_⟩
    rw [map_C, ← map_mul]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨P, a, ha, hP⟩ := hp
    obtain ⟨Q, b, hb, hQ⟩ := hq
    refine ⟨C b * P + C a * Q, a * b, mul_ne_zero ha hb, ?_⟩
    simp only [map_add, map_mul, map_C, hP, hQ, Int.cast_mul]
    change C (b : ℚ) * (C (a : ℚ) * p) + C (a : ℚ) * (C (b : ℚ) * q) = C (a : ℚ) * C (b : ℚ) * (p + q)
    ring
  | mul_X p n hp =>
    obtain ⟨D, b, hb, hD⟩ := hp
    exact ⟨D * X n, b, hb, by rw [map_mul, map_X, hD, mul_assoc]⟩

/-- The same integer polynomial works for every ordered field of characteristic zero. -/
theorem compile_rational_system {σ ι : Type*} [Fintype ι]
    (system : ι → MvPolynomial σ ℚ) :
    ∃ D : MvPolynomial σ ℤ,
      ∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (v : σ → K),
        D.eval₂ (Int.castRingHom K) v = 0 ↔
          ∀ i, (system i).eval₂ (algebraMap ℚ K) v = 0 := by
  classical
  obtain ⟨D, b, hb, hD⟩ := clear_rational_coefficients (∑ i, system i ^ 2)
  refine ⟨D, ?_⟩
  intro K _ _ _ v
  let e := MvPolynomial.eval₂Hom (algebraMap ℚ K) v
  have h := congrArg e hD
  have hcast : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
    RingHom.ext_int _ _
  have hscale : (b : K) ≠ 0 := by exact_mod_cast hb
  change MvPolynomial.eval₂ _ v (map _ D) = _ at h
  rw [eval₂_map, hcast] at h
  have hvalues : D.eval₂ (Int.castRingHom K) v =
      (b : K) * ∑ i, e (system i) ^ 2 := by
    simpa [map_mul, map_sum, map_pow, e] using h
  rw [hvalues, mul_eq_zero, or_iff_right hscale, Finset.sum_sq_eq_zero_iff]
  simp [e]

/-- A field-coefficient existential definition of the integers over a number field
with a real embedding gives the single integer-coefficient equation of §7.3. -/
theorem exists_native_polynomial {K : Type} [Field K] [NumberField K]
    (f : K →+* ℝ) (h : IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    ∃ r : ℕ, 0 < r ∧ ∃ D : MvPolynomial (Fin (r + 1)) ℤ,
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D := by
  obtain ⟨r, k, sys, hr, hsys⟩ := Sec7_NumberFieldParameters.integer_exists_rational_system h
  let _ : LinearOrder K := LinearOrder.lift' f f.injective
  let _ : IsStrictOrderedRing K := Function.Injective.isStrictOrderedRing
    f f.map_zero f.map_one f.map_add f.map_mul (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  obtain ⟨D, hD⟩ := compile_rational_system sys
  refine ⟨r, hr, D, fun x => (hsys x).trans ?_⟩
  exact exists_congr (fun y => (hD (Fin.cons x y)).symm)

end TotallyRealH10.Sec7_IntegerCoefficients
