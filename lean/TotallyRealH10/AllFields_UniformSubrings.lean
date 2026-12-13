import TotallyRealH10.Sec2_FieldSetupGenuine
import TotallyRealH10.Sec7_IntegerCoefficients

set_option autoImplicit false

/-!
# Uniform Subring Polynomial & Arbitrary-`K` Anisotropic Combiner for Every Number Field

This module formalizes (purely in Mathlib, with zero `sorry`, zero `admit`, zero custom
axioms, and zero `[IsTotallyReal K]` assumption) three results valid for **every**
number field `[Field K] [NumberField K]`, including all totally imaginary number fields
(e.g., `ℚ(i)`, cyclotomic fields, CM fields):

1. **Arbitrary-`K` Anisotropic Binary Combiner** (`combine_two_nonreal`,
   `combine_finset_nonreal`, `exists_native_polynomial_all_fields`):
   Using finiteness of primes that are squares in `K` (`Sec2_FieldSetupGenuine.finite_primes_isSquare`),
   there exists a rational prime `s₀` with `¬ IsSquare (s₀ : K)`. Then
   `a ^ 2 - (s₀ : K) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0`, allowing any finite system of
   integer-coefficient polynomial equations over `K` to be collapsed into a single
   polynomial `P ∈ MvPolynomial σ ℤ` with identical zero set over `K` while preserving
   all `ℤ`-witnesses.

2. **Denominator-Clearing Polynomial `Q_K(t) = (t² - p₁)(t² - p₂)(t² - p₁p₂)`**
   (`exists_denominator_primes`, `Q_eval_ne_zero`, `Q_universal_mod_solvable`,
   `exists_denominator_poly_all_number_fields`):
   By Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_modEq`) and finiteness of
   quadratic subextensions of `K`, there exist distinct odd primes `p₁ ≡ 1 [MOD 8]` and
   `p₂ ≡ 1 [MOD 8 * p₁]` such that none of `p₁`, `p₂`, `p₁ * p₂` is a square in `K`.
   Consequently `Q_K(t) ≠ 0` for all `t ∈ K`, while for every positive integer `d > 0`
   there exists `t ∈ ℤ` with `d ∣ Q_K(t)` (proved via Quadratic Reciprocity,
   multiplicativity of the Legendre symbol, elementary Hensel lifting, and CRT).

3. **Uniform Subring Theorem for Every Number Field `K`**
   (`uniform_subring_polynomial_all_number_fields`,
   `uniform_subring_polynomial_of_native_all_fields`,
   `uniform_subring_polynomial_of_isDiophantine_all_fields`):
   Homogenizing the witness variables of a rational-witness defining polynomial
   `P ∈ MvPolynomial (Fin (m + 1)) ℤ` by `Q_K(t)^(P.totalDegree)` yields ONE single
   polynomial `F_K ∈ MvPolynomial (Fin (m + 2)) ℤ` with **integer witnesses** that
   defines `ℤ` simultaneously in **every** unital subring `R : Subring K`.
-/

namespace TotallyRealH10.AllFields_UniformSubrings

open MvPolynomial NumberField

/-! ### Helper: mapping `Int.castRingHom` evaluations across ring homomorphisms -/

private lemma map_intCast_eval₂ {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial σ ℤ) (v : σ → R) :
    φ (p.eval₂ (Int.castRingHom R) v) = p.eval₂ (Int.castRingHom S) (fun i => φ (v i)) := by
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  simpa [hcomp] using MvPolynomial.hom_eval₂ p (Int.castRingHom R) φ v

/-! ## Section 1: Arbitrary-`K` Anisotropic Binary Combiner -/

/-- For every number field `K` (including totally imaginary `K`) and every bound `n`,
there exists a rational prime `s₀ > n` that is not a square in `K`. -/
theorem exists_nonsquare_prime (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ s₀ : ℕ, n < s₀ ∧ s₀.Prime ∧ ¬ IsSquare (s₀ : K) := by
  obtain ⟨s₀, hgt, hp, -, -, -, hnsq⟩ :=
    Sec2_FieldSetupGenuine.exists_prime_mod_twelve_unramified_nonsquare K n
  exact ⟨s₀, hgt, hp, hnsq⟩

/-- If `s₀` is not a square in a field `K`, then the binary quadratic form `a² - s₀ b²`
is anisotropic over `K`. -/
theorem anisotropic_binary_eq_zero_iff {K : Type*} [Field K] {s₀ : ℕ}
    (hs : ¬ IsSquare (s₀ : K)) (a b : K) :
    a ^ 2 - (s₀ : K) * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
        sq_eq_zero_iff] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply hs
      refine ⟨a / b, ?_⟩
      have hsq : a ^ 2 = (s₀ : K) * b ^ 2 := sub_eq_zero.mp h
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      calc
        (s₀ : K) = a ^ 2 / b ^ 2 := (eq_div_iff hb2).mpr hsq.symm
        _ = (a / b) * (a / b) := by rw [div_mul_div_comm, ← sq, ← sq]
  · rintro ⟨rfl, rfl⟩
    ring

/-- Combine two multivariate integer polynomials via `f² - s₀ g²`. -/
noncomputable def combineTwo {σ : Type*} (s₀ : ℕ)
    (f g : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  f ^ 2 - C (s₀ : ℤ) * g ^ 2

/-- **Anisotropic binary combiner over any field `K` with `¬ IsSquare (s₀ : K)`:**
`(f² - s₀ g²)(v) = 0 ↔ f(v) = 0 ∧ g(v) = 0`. -/
theorem combine_two_nonreal {σ K : Type*} [Field K] {s₀ : ℕ}
    (hs : ¬ IsSquare (s₀ : K)) (f g : MvPolynomial σ ℤ) (v : σ → K) :
    (combineTwo s₀ f g).eval₂ (Int.castRingHom K) v = 0 ↔
      f.eval₂ (Int.castRingHom K) v = 0 ∧ g.eval₂ (Int.castRingHom K) v = 0 := by
  simp only [combineTwo, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    eq_intCast, Int.cast_natCast, MvPolynomial.eval₂_natCast]
  exact anisotropic_binary_eq_zero_iff hs _ _

/-- `combineTwo` preserves common zeros over any commutative ring `A` (in particular `ℤ`). -/
theorem combineTwo_eval₂_of_zero {σ A : Type*} [CommRing A] (s₀ : ℕ)
    (f g : MvPolynomial σ ℤ) (v : σ → A)
    (hf : f.eval₂ (Int.castRingHom A) v = 0)
    (hg : g.eval₂ (Int.castRingHom A) v = 0) :
    (combineTwo s₀ f g).eval₂ (Int.castRingHom A) v = 0 := by
  simp [combineTwo, hf, hg]

/-- Recursively combine a finite list of integer polynomials into one polynomial
using `f² - s₀ g²`. -/
noncomputable def combineList {σ : Type*} (s₀ : ℕ) :
    List (MvPolynomial σ ℤ) → MvPolynomial σ ℤ
  | [] => 0
  | f :: fs => combineTwo s₀ f (combineList s₀ fs)

/-- Zero set of `combineList s₀ fs` over any field `K` where `s₀` is a non-square. -/
theorem combineList_eval₂_eq_zero_iff {σ K : Type*} [Field K] {s₀ : ℕ}
    (hs : ¬ IsSquare (s₀ : K)) (fs : List (MvPolynomial σ ℤ)) (v : σ → K) :
    (combineList s₀ fs).eval₂ (Int.castRingHom K) v = 0 ↔
      ∀ f ∈ fs, f.eval₂ (Int.castRingHom K) v = 0 := by
  induction fs with
  | nil =>
    simp [combineList]
  | cons f fs ih =>
    simp only [combineList, combine_two_nonreal hs, ih, List.mem_cons, forall_eq_or_imp]

/-- `combineList` preserves common zeros over any commutative ring `A` (in particular `ℤ`). -/
theorem combineList_eval₂_of_zero {σ A : Type*} [CommRing A] (s₀ : ℕ)
    (fs : List (MvPolynomial σ ℤ)) (v : σ → A)
    (h : ∀ f ∈ fs, f.eval₂ (Int.castRingHom A) v = 0) :
    (combineList s₀ fs).eval₂ (Int.castRingHom A) v = 0 := by
  induction fs with
  | nil =>
    simp [combineList]
  | cons f fs ih =>
    exact combineTwo_eval₂_of_zero s₀ f (combineList s₀ fs) v
      (h f (List.mem_cons_self ..))
      (ih fun g hg => h g (List.mem_cons_of_mem f hg))

/-- **Arbitrary-`K` finite-system combiner (`combine_finset_nonreal`):**
For ANY number field `K` (including totally imaginary `K`), any finite set `S` of
integer polynomials can be collapsed into ONE integer polynomial `P` with identical
zero set over `K`, while preserving all common `ℤ`-witnesses. -/
theorem combine_finset_nonreal {σ K : Type*} [Field K] [NumberField K]
    (S : Finset (MvPolynomial σ ℤ)) :
    ∃ P : MvPolynomial σ ℤ,
      (∀ v : σ → K, P.eval₂ (Int.castRingHom K) v = 0 ↔
        ∀ f ∈ S, f.eval₂ (Int.castRingHom K) v = 0) ∧
      (∀ v : σ → ℤ,
        (∀ f ∈ S, f.eval₂ (Int.castRingHom ℤ) v = 0) →
          P.eval₂ (Int.castRingHom ℤ) v = 0) := by
  obtain ⟨s₀, -, -, hnsq⟩ := exists_nonsquare_prime K 0
  refine ⟨combineList s₀ S.toList, ?_, ?_⟩
  · intro v
    rw [combineList_eval₂_eq_zero_iff hnsq]
    simp
  · intro v hv
    exact combineList_eval₂_of_zero s₀ S.toList v (fun f hf => hv f (Finset.mem_toList.mp hf))

/-- Indexed-family variant of `combine_finset_nonreal` for `Fin k → MvPolynomial σ ℤ`. -/
theorem combine_fin_nonreal {σ K : Type*} [Field K] [NumberField K] {k : ℕ}
    (fs : Fin k → MvPolynomial σ ℤ) :
    ∃ P : MvPolynomial σ ℤ,
      (∀ v : σ → K, P.eval₂ (Int.castRingHom K) v = 0 ↔
        ∀ i : Fin k, (fs i).eval₂ (Int.castRingHom K) v = 0) ∧
      (∀ v : σ → ℤ,
        (∀ i : Fin k, (fs i).eval₂ (Int.castRingHom ℤ) v = 0) →
          P.eval₂ (Int.castRingHom ℤ) v = 0) := by
  obtain ⟨s₀, -, -, hnsq⟩ := exists_nonsquare_prime K 0
  refine ⟨combineList s₀ (List.ofFn fs), ?_, ?_⟩
  · intro v
    rw [combineList_eval₂_eq_zero_iff hnsq]
    simp [List.mem_ofFn]
  · intro v hv
    refine combineList_eval₂_of_zero s₀ (List.ofFn fs) v fun f hf => ?_
    rcases List.mem_ofFn.mp hf with ⟨i, rfl⟩
    exact hv i

/-- Compile any finite rational-coefficient polynomial system into ONE integer-coefficient
polynomial with identical zero set over an arbitrary number field `K`. -/
theorem compile_rational_system_nonreal {σ ι K : Type*} [Fintype ι]
    [Field K] [NumberField K] (system : ι → MvPolynomial σ ℚ) :
    ∃ D : MvPolynomial σ ℤ,
      ∀ v : σ → K, D.eval₂ (Int.castRingHom K) v = 0 ↔
        ∀ i : ι, (system i).eval₂ (algebraMap ℚ K) v = 0 := by
  classical
  have hclear : ∀ i : ι, ∃ (P : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = C (b : ℚ) * system i :=
    fun i => Sec7_IntegerCoefficients.clear_rational_coefficients (system i)
  choose P b hb hP using hclear
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨D, hDK, -⟩ := combine_fin_nonreal (K := K) (fun j => P (e.symm j))
  refine ⟨D, fun v => (hDK v).trans ?_⟩
  have hcast : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
    RingHom.ext_int _ _
  have hiff : ∀ i : ι,
      (P i).eval₂ (Int.castRingHom K) v = 0 ↔ (system i).eval₂ (algebraMap ℚ K) v = 0 := by
    intro i
    have h := congrArg (MvPolynomial.eval₂ (algebraMap ℚ K) v) (hP i)
    rw [MvPolynomial.eval₂_map, hcast, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at h
    have hbK : algebraMap ℚ K (b i : ℚ) ≠ 0 := by
      have hbq : (b i : ℚ) ≠ 0 := by exact_mod_cast hb i
      exact (map_ne_zero (algebraMap ℚ K)).mpr hbq
    rw [h, mul_eq_zero, or_iff_right hbK]
  constructor
  · intro h i
    have hi := h (e i)
    simp only [Equiv.symm_apply_apply] at hi
    exact (hiff i).mp hi
  · intro h j
    exact (hiff (e.symm j)).mpr (h (e.symm j))

/-- Over ANY number field `K` (including totally imaginary `K`), if `ℤ` is Diophantine
in `K`, then `ℤ` is defined by a single integer-coefficient polynomial `D`. -/
theorem exists_native_polynomial_all_fields {K : Type} [Field K] [NumberField K]
    (h : TotallyRealH10.IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    ∃ r : ℕ, 0 < r ∧ ∃ D : MvPolynomial (Fin (r + 1)) ℤ,
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D := by
  obtain ⟨r, k, sys, hr, hsys⟩ := Sec7_NumberFieldParameters.integer_exists_rational_system h
  obtain ⟨D, hD⟩ := compile_rational_system_nonreal (K := K) sys
  refine ⟨r, hr, D, fun x => (hsys x).trans ?_⟩
  exact exists_congr fun y => (hD (Fin.cons x y)).symm

/-! ## Section 2: Denominator-Clearing Polynomial `Q_K(t) = (t² - p₁)(t² - p₂)(t² - p₁p₂)` -/

open IntermediateField in
/-- For any number field `K` and fixed prime `p₁`, only finitely many primes `q ≠ p₁`
have `p₁ * q` a square in `K`. -/
theorem finite_primes_mul_isSquare (K : Type*) [Field K] [NumberField K]
    {p₁ : ℕ} (hp₁ : p₁.Prime) :
    {q : ℕ | q.Prime ∧ q ≠ p₁ ∧ IsSquare ((p₁ * q : ℕ) : K)}.Finite := by
  classical
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element ℚ K)
  let S := {q : ℕ | q.Prime ∧ q ≠ p₁ ∧ IsSquare ((p₁ * q : ℕ) : K)}
  choose r hr using fun s : S => s.2.2.2
  have hsq : ∀ s : S, r s ^ 2 = algebraMap ℚ K (((p₁ * (s : ℕ) : ℕ) : ℚ)) := fun s => by
    rw [map_natCast, hr s, sq]
  let f : S → IntermediateField ℚ K := fun s => ℚ⟮r s⟯
  have hf : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hne' : (s : ℕ) ≠ t := fun h => hne (Subtype.ext h)
    have hint : ∀ u : S, IsIntegral ℚ (r u) := fun u => Algebra.IsIntegral.isIntegral _
    have hmem : r t ∈ Algebra.adjoin ℚ {r s} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hint s).isAlgebraic]
      change r t ∈ f s
      rw [hst]
      exact IntermediateField.mem_adjoin_simple_self ℚ (r t)
    obtain ⟨a, b, hab⟩ := Sec2_FieldSetupGenuine.mem_span_one_of_sq_eq (hsq s) hmem
    have key : algebraMap ℚ K (((p₁ * (t : ℕ) : ℕ) : ℚ)) =
        algebraMap ℚ K (a ^ 2 + b ^ 2 * ((p₁ * (s : ℕ) : ℕ) : ℚ)) +
          algebraMap ℚ K (2 * a * b) * r s := by
      rw [← hsq t, hab]
      simp only [map_add, map_mul, map_pow, map_ofNat]
      rw [← hsq s]
      ring
    have hs := s.2.1
    have ht := t.2.1
    have hs_ne : p₁ ≠ (s : ℕ) := Ne.symm s.2.2.1
    have ht_ne : p₁ ≠ (t : ℕ) := Ne.symm t.2.2.1
    by_cases ha : a = 0
    · subst ha
      apply Sec2_FieldSetupGenuine.not_isSquare_mul_primes hs ht hne'
      have hrat : (((p₁ * (t : ℕ) : ℕ) : ℚ)) = b ^ 2 * (((p₁ * (s : ℕ) : ℕ) : ℚ)) :=
        (algebraMap ℚ K).injective (by
          simpa only [map_add, map_mul, map_pow, map_zero, zero_mul, zero_add, add_zero, mul_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      have hp1q : (p₁ : ℚ) ≠ 0 := by exact_mod_cast hp₁.ne_zero
      have hts : ((t : ℕ) : ℚ) = b ^ 2 * ((s : ℕ) : ℚ) := by
        apply mul_left_cancel₀ hp1q
        push_cast at hrat
        linarith
      refine ⟨b * ((s : ℕ) : ℚ), ?_⟩
      push_cast
      rw [hts]
      ring
    by_cases hb : b = 0
    · subst hb
      apply Sec2_FieldSetupGenuine.not_isSquare_mul_primes hp₁ ht ht_ne
      have hrat : (((p₁ * (t : ℕ) : ℕ) : ℚ)) = a ^ 2 :=
        (algebraMap ℚ K).injective (by
          simpa only [map_add, map_mul, map_pow, map_zero, zero_mul, add_zero, mul_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      exact ⟨a, by rw [hrat, sq]⟩
    apply Sec2_FieldSetupGenuine.not_isSquare_mul_primes hp₁ hs hs_ne
    set q : ℚ := (((p₁ * (t : ℕ) : ℕ) : ℚ) - (a ^ 2 + b ^ 2 * ((p₁ * (s : ℕ) : ℕ) : ℚ))) /
      (2 * a * b)
    have hq : r s = algebraMap ℚ K q := by
      have h2 : (2 * a * b) ≠ 0 := by positivity
      simp only [q, map_div₀, map_sub]
      rw [key]
      field_simp
      ring
    refine ⟨q, (algebraMap ℚ K).injective ?_⟩
    rw [← hsq s, hq]
    simp [sq]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- For ANY number field `K`, there exist distinct odd primes `p₁, p₂` satisfying
`p₁ ≡ 1 [MOD 8]`, `p₂ ≡ 1 [MOD 8 * p₁]`, and `p₁, p₂, p₁ * p₂ ∉ (K×)²`. -/
theorem exists_denominator_primes (K : Type*) [Field K] [NumberField K] :
    ∃ p₁ p₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      p₁ ≡ 1 [MOD 8] ∧ p₂ ≡ 1 [MOD 8 * p₁] ∧
      ¬ IsSquare (p₁ : K) ∧ ¬ IsSquare (p₂ : K) ∧ ¬ IsSquare ((p₁ * p₂ : ℕ) : K) := by
  obtain ⟨B₁, hB₁⟩ := (Sec2_FieldSetupGenuine.finite_primes_isSquare K).bddAbove
  obtain ⟨p₁, hp₁gt, hp₁, hp₁mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    B₁ (q := 8) (a := 1) (by norm_num) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := (finite_primes_mul_isSquare K hp₁).bddAbove
  have h8p1_ne : 8 * p₁ ≠ 0 := by have := hp₁.ne_zero; positivity
  obtain ⟨p₂, hp₂gt, hp₂, hp₂mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max p₁ (max B₁ B₂)) (q := 8 * p₁) (a := 1) h8p1_ne (Nat.coprime_one_left (8 * p₁))
  have hp1_ne_p2 : p₁ ≠ p₂ := by omega
  have hp1_mod : p₁ ≡ 1 [MOD 8] := hp₁mod
  have hp2_mod : p₂ ≡ 1 [MOD 8 * p₁] := hp₂mod
  refine ⟨p₁, p₂, hp₁, hp₂, hp1_ne_p2, hp1_mod, hp2_mod, ?_, ?_, ?_⟩
  · intro hsq
    have := hB₁ ⟨hp₁, hsq⟩
    omega
  · intro hsq
    have := hB₁ ⟨hp₂, hsq⟩
    omega
  · intro hsq
    have := hB₂ ⟨hp₂, hp1_ne_p2.symm, hsq⟩
    omega

/-- Evaluation of the denominator-clearing polynomial `Q(t) = (t² - p₁)(t² - p₂)(t² - p₁p₂)`
in any commutative ring `A`. -/
def Q_eval {A : Type*} [CommRing A] (p₁ p₂ : ℕ) (t : A) : A :=
  (t ^ 2 - (p₁ : A)) * (t ^ 2 - (p₂ : A)) * (t ^ 2 - ((p₁ * p₂ : ℕ) : A))

/-- Univariate integer polynomial `Q(t) = (t² - p₁)(t² - p₂)(t² - p₁p₂) ∈ ℤ[t]`. -/
noncomputable def Q_poly (p₁ p₂ : ℕ) : Polynomial ℤ :=
  (Polynomial.X ^ 2 - Polynomial.C (p₁ : ℤ)) *
    (Polynomial.X ^ 2 - Polynomial.C (p₂ : ℤ)) *
    (Polynomial.X ^ 2 - Polynomial.C ((p₁ * p₂ : ℕ) : ℤ))

lemma Q_poly_eval₂ {A : Type*} [CommRing A] (p₁ p₂ : ℕ) (t : A) :
    (Q_poly p₁ p₂).eval₂ (Int.castRingHom A) t = Q_eval p₁ p₂ t := by
  simp [Q_poly, Q_eval]

/-- **Non-vanishing on `K`:** If none of `p₁`, `p₂`, `p₁ * p₂` is a square in `K`,
then `Q_K(t) ≠ 0` for every `t : K`. -/
theorem Q_eval_ne_zero {K : Type*} [Field K] {p₁ p₂ : ℕ}
    (h1 : ¬ IsSquare (p₁ : K)) (h2 : ¬ IsSquare (p₂ : K))
    (h12 : ¬ IsSquare ((p₁ * p₂ : ℕ) : K)) (t : K) :
    Q_eval p₁ p₂ t ≠ 0 := by
  intro h0
  unfold Q_eval at h0
  rcases mul_eq_zero.mp h0 with h01 | h3
  · rcases mul_eq_zero.mp h01 with h_1 | h_2
    · exact h1 ⟨t, by rw [← sq]; exact (sub_eq_zero.mp h_1).symm⟩
    · exact h2 ⟨t, by rw [← sq]; exact (sub_eq_zero.mp h_2).symm⟩
  · exact h12 ⟨t, by rw [← sq]; exact (sub_eq_zero.mp h3).symm⟩

/-! ### Elementary Hensel lifting and Quadratic Reciprocity for `Q_K` -/

/-- Elementary Hensel lifting of a square root modulo odd prime powers `q ^ e`. -/
theorem hensel_sq_odd_prime {q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) {c : ℤ}
    (hndvd : ¬ (q : ℤ) ∣ c) (hroot : ∃ x₀ : ℤ, (q : ℤ) ∣ (x₀ ^ 2 - c)) :
    ∀ e : ℕ, ∃ x : ℤ, ((q ^ e : ℕ) : ℤ) ∣ (x ^ 2 - c) := by
  intro e
  induction e with
  | zero =>
    exact ⟨0, by simp⟩
  | succ e ih =>
    cases e with
    | zero =>
      simpa using hroot
    | succ m =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨k, hk⟩ := hx
      have hq_not_dvd_x : ¬ (q : ℤ) ∣ x := by
        intro hqx
        apply hndvd
        have hq_pow : (q : ℤ) ∣ ((q ^ (m + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_pow]
          exact dvd_pow_self (q : ℤ) (Nat.succ_ne_zero m)
        have hc : c = x ^ 2 - ((q ^ (m + 1) : ℕ) : ℤ) * k := by linarith
        rw [hc]
        exact dvd_sub (dvd_pow hqx two_ne_zero) (dvd_mul_of_dvd_left hq_pow k)
      have hq_not_dvd_2 : ¬ (q : ℤ) ∣ (2 : ℤ) := by
        intro h2
        have h2' : q ∣ 2 := by exact_mod_cast h2
        exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2')
      have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hq_not_dvd_2x : ¬ (q : ℤ) ∣ (2 * x) := by
        intro h2x
        rcases hq_prime_int.dvd_or_dvd h2x with h2 | hx'
        · exact hq_not_dvd_2 h2
        · exact hq_not_dvd_x hx'
      have hcop : IsCoprime (2 * x) (q : ℤ) :=
        (hq_prime_int.irreducible.coprime_iff_not_dvd.mpr hq_not_dvd_2x).symm
      obtain ⟨u, v, huv⟩ := hcop
      let x' : ℤ := x - k * u * ((q ^ (m + 1) : ℕ) : ℤ)
      refine ⟨x', ?_⟩
      refine ⟨k * v + (k * u) ^ 2 * ((q ^ m : ℕ) : ℤ), ?_⟩
      have hq_step : ((q ^ (m + 1 + 1) : ℕ) : ℤ) = ((q ^ (m + 1) : ℕ) : ℤ) * (q : ℤ) := by
        push_cast [pow_succ]
        ring
      have hq_sq : ((q ^ (m + 1) : ℕ) : ℤ) ^ 2 =
          ((q ^ (m + 1 + 1) : ℕ) : ℤ) * ((q ^ m : ℕ) : ℤ) := by
        push_cast [pow_succ]
        ring
      have h1_sub : 1 - u * (2 * x) = v * (q : ℤ) := by linarith
      calc
        x' ^ 2 - c
            = (x ^ 2 - c) - (2 * x) * (k * u) * ((q ^ (m + 1) : ℕ) : ℤ) +
                (k * u) ^ 2 * ((q ^ (m + 1) : ℕ) : ℤ) ^ 2 := by
              dsimp only [x']; ring
        _ = ((q ^ (m + 1) : ℕ) : ℤ) * k * (1 - u * (2 * x)) +
              (k * u) ^ 2 * ((q ^ (m + 1) : ℕ) : ℤ) ^ 2 := by
            rw [hk]; ring
        _ = ((q ^ (m + 1) : ℕ) : ℤ) * k * (v * (q : ℤ)) +
              (k * u) ^ 2 * (((q ^ (m + 1 + 1) : ℕ) : ℤ) * ((q ^ m : ℕ) : ℤ)) := by
            rw [h1_sub, hq_sq]
        _ = ((q ^ (m + 1 + 1) : ℕ) : ℤ) * (k * v + (k * u) ^ 2 * ((q ^ m : ℕ) : ℤ)) := by
            rw [hq_step]; ring

/-- Elementary 2-adic Hensel lifting of a square root for `c ≡ 1 [ZMOD 8]`. -/
theorem hensel_sq_two {c : ℤ} (hc : (8 : ℤ) ∣ (c - 1)) :
    ∀ e : ℕ, ∃ x : ℤ, ((2 ^ e : ℕ) : ℤ) ∣ (x ^ 2 - c) := by
  have hstrong : ∀ k : ℕ, ∃ x : ℤ, Odd x ∧ ((2 ^ (k + 3) : ℕ) : ℤ) ∣ (x ^ 2 - c) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, odd_one, ?_⟩
      obtain ⟨m, hm⟩ := hc
      refine ⟨-m, ?_⟩
      push_cast
      linarith
    | succ k ih =>
      obtain ⟨x, hxOdd, hxDvd⟩ := ih
      obtain ⟨m, hm⟩ := hxDvd
      rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨x, hxOdd, ⟨r, ?_⟩⟩
        rw [hm, hr]
        push_cast [pow_succ]
        ring
      · obtain ⟨s, hs⟩ := hxOdd
        refine ⟨x + ((2 ^ (k + 2) : ℕ) : ℤ), ?_, ?_⟩
        · refine ⟨s + ((2 ^ (k + 1) : ℕ) : ℤ), ?_⟩
          rw [hs]
          push_cast [pow_succ]
          ring
        · refine ⟨r + s + 1 + ((2 ^ k : ℕ) : ℤ), ?_⟩
          have hpow1 : 2 * ((2 ^ (k + 2) : ℕ) : ℤ) = ((2 ^ (k + 3) : ℕ) : ℤ) := by
            push_cast [pow_succ]; ring
          have hpow2 : ((2 ^ (k + 2) : ℕ) : ℤ) ^ 2 =
              ((2 ^ (k + 1 + 3) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
            push_cast
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          have hpow3 : ((2 ^ (k + 1 + 3) : ℕ) : ℤ) = 2 * ((2 ^ (k + 3) : ℕ) : ℤ) := by
            have : k + 1 + 3 = (k + 3) + 1 := by omega
            rw [this]
            push_cast [pow_succ]
            ring
          calc
            (x + ((2 ^ (k + 2) : ℕ) : ℤ)) ^ 2 - c
                = (x ^ 2 - c) + x * (2 * ((2 ^ (k + 2) : ℕ) : ℤ)) +
                    ((2 ^ (k + 2) : ℕ) : ℤ) ^ 2 := by ring
            _ = ((2 ^ (k + 3) : ℕ) : ℤ) * (m + x) +
                  ((2 ^ (k + 1 + 3) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
                rw [hm, hpow1, hpow2]; ring
            _ = ((2 ^ (k + 3) : ℕ) : ℤ) * (2 * (r + s + 1)) +
                  ((2 ^ (k + 1 + 3) : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
                rw [hr, hs]; ring
            _ = ((2 ^ (k + 1 + 3) : ℕ) : ℤ) * (r + s + 1 + ((2 ^ k : ℕ) : ℤ)) := by
                rw [hpow3]; ring
  intro e
  obtain ⟨x, -, hx⟩ := hstrong e
  refine ⟨x, dvd_trans ?_ hx⟩
  exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_add_right e 3)

private lemma exists_sq_mod_of_isSquare_zmod {q : ℕ} (hq : q.Prime) {c : ℤ}
    (hsq : IsSquare (c : ZMod q)) :
    ∃ x₀ : ℤ, (q : ℤ) ∣ (x₀ ^ 2 - c) := by
  obtain ⟨r, hr⟩ := hsq
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [ZMod.natCast_zmod_val, sq, ← hr, sub_self]

/-- Prime-power modular solvability of `Q_K(t) = (t² - p₁)(t² - p₂)(t² - p₁p₂)`
at every prime power `q ^ e`. -/
theorem Q_prime_power_solvable {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hmod₁ : p₁ ≡ 1 [MOD 8]) (hmod₂ : p₂ ≡ 1 [MOD 8 * p₁])
    (q : ℕ) (hq : q.Prime) (e : ℕ) :
    ∃ t : ℤ, ((q ^ e : ℕ) : ℤ) ∣ Q_eval p₁ p₂ t := by
  have hp₁_mod8 : p₁ % 8 = 1 := hmod₁
  have hp₁_mod4 : p₁ % 4 = 1 := by omega
  have hp₁_ne2 : p₁ ≠ 2 := by omega
  have hp₂_mod_p1 : p₂ % p₁ = 1 := by
    have hdiv : p₁ ∣ (8 * p₁) := dvd_mul_left p₁ 8
    have hmod' : p₂ ≡ 1 [MOD p₁] := hmod₂.of_dvd hdiv
    have h1 : 1 % p₁ = 1 := Nat.mod_eq_of_lt hp₁.one_lt
    change p₂ % p₁ = 1 % p₁ at hmod'
    rw [h1] at hmod'
    exact hmod'
  have hp₂_ne2 : p₂ ≠ 2 := by
    have hdiv : 8 ∣ (8 * p₁) := dvd_mul_right 8 p₁
    have hmod' : p₂ ≡ 1 [MOD 8] := hmod₂.of_dvd hdiv
    have h8 : p₂ % 8 = 1 := hmod'
    omega
  -- Case 1: q = 2
  by_cases hq2 : q = 2
  · subst hq2
    have hc : (8 : ℤ) ∣ ((p₁ : ℤ) - 1) := by
      have hd : 8 ∣ (p₁ - 1) := by omega
      have h1 : (8 : ℤ) ∣ ((p₁ - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd
      rwa [Int.ofNat_sub hp₁.one_le, Nat.cast_one] at h1
    obtain ⟨t, ht⟩ := hensel_sq_two hc e
    refine ⟨t, dvd_trans ht ?_⟩
    unfold Q_eval
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  -- Now q is an odd prime
  -- Case 2: q = p₁
  by_cases hqp1 : q = p₁
  · subst q
    have hndvd : ¬ (p₁ : ℤ) ∣ (p₂ : ℤ) := by
      intro hdvd
      have hdvd' : p₁ ∣ p₂ := by exact_mod_cast hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd')
    have hroot : ∃ x₀ : ℤ, (p₁ : ℤ) ∣ (x₀ ^ 2 - (p₂ : ℤ)) := by
      refine ⟨1, ?_⟩
      have hd : p₁ ∣ (p₂ - 1) :=
        (Nat.modEq_iff_dvd' hp₂.one_le).mp (hmod₂.of_dvd (dvd_mul_left p₁ 8)).symm
      have hge : 1 ≤ p₂ := hp₂.one_le
      have h1 : (p₁ : ℤ) ∣ ((p₂ : ℤ) - 1) := by
        have h0 := Int.ofNat_dvd.mpr hd
        rwa [Int.ofNat_sub hge, Nat.cast_one] at h0
      have hneg : (1 : ℤ) ^ 2 - (p₂ : ℤ) = -((p₂ : ℤ) - 1) := by ring
      rw [hneg]
      exact dvd_neg.mpr h1
    obtain ⟨t, ht⟩ := hensel_sq_odd_prime hp₁ hp₁_ne2 hndvd hroot e
    refine ⟨t, dvd_trans ht ?_⟩
    unfold Q_eval
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  -- Case 3: q = p₂
  by_cases hqp2 : q = p₂
  · subst q
    have : Fact p₁.Prime := ⟨hp₁⟩
    have : Fact p₂.Prime := ⟨hp₂⟩
    have hndvd : ¬ (p₂ : ℤ) ∣ (p₁ : ℤ) := by
      intro hdvd
      have hdvd' : p₂ ∣ p₁ := by exact_mod_cast hdvd
      exact hne.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd')
    have hp1_zmod_ne : ((p₁ : ℤ) : ZMod p₂) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hndvd
    have hleg : legendreSym p₂ (p₁ : ℤ) = 1 := by
      rw [legendreSym.quadratic_reciprocity_one_mod_four hp₁_mod4 hp₂_ne2]
      have hmod_zmod : ((p₂ : ℤ) : ZMod p₁) = (1 : ZMod p₁) := by
        rw [Int.cast_natCast]
        have h1 : (p₂ : ZMod p₁) = ((p₂ % p₁ : ℕ) : ZMod p₁) := by
          rw [ZMod.natCast_mod]
        rw [h1, hp₂_mod_p1, Nat.cast_one]
      have : legendreSym p₁ (p₂ : ℤ) = legendreSym p₁ 1 := by
        simp only [legendreSym, hmod_zmod, Int.cast_one]
      rw [this, legendreSym.at_one]
    have hsq : IsSquare ((p₁ : ℤ) : ZMod p₂) :=
      (legendreSym.eq_one_iff p₂ hp1_zmod_ne).mp hleg
    have hroot : ∃ x₀ : ℤ, (p₂ : ℤ) ∣ (x₀ ^ 2 - (p₁ : ℤ)) :=
      exists_sq_mod_of_isSquare_zmod hp₂ hsq
    obtain ⟨t, ht⟩ := hensel_sq_odd_prime hp₂ hp₂_ne2 hndvd hroot e
    refine ⟨t, dvd_trans ht ?_⟩
    unfold Q_eval
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  -- Case 4: q is an odd prime distinct from p₁ and p₂
  have : Fact q.Prime := ⟨hq⟩
  have hndvd1 : ¬ (q : ℤ) ∣ (p₁ : ℤ) := by
    intro hdvd
    have hdvd' : q ∣ p₁ := by exact_mod_cast hdvd
    exact hqp1 ((Nat.prime_dvd_prime_iff_eq hq hp₁).mp hdvd')
  have hndvd2 : ¬ (q : ℤ) ∣ (p₂ : ℤ) := by
    intro hdvd
    have hdvd' : q ∣ p₂ := by exact_mod_cast hdvd
    exact hqp2 ((Nat.prime_dvd_prime_iff_eq hq hp₂).mp hdvd')
  have hndvd12 : ¬ (q : ℤ) ∣ ((p₁ * p₂ : ℕ) : ℤ) := by
    intro hdvd
    rw [Nat.cast_mul] at hdvd
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdvd with h1 | h2
    · exact hndvd1 h1
    · exact hndvd2 h2
  have hz1 : ((p₁ : ℤ) : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz2 : ((p₂ : ℤ) : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz12 : (((p₁ * p₂ : ℕ) : ℤ) : ZMod q) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases legendreSym.eq_one_or_neg_one q hz1 with hleg1 | hleg1
  · have hroot := exists_sq_mod_of_isSquare_zmod hq ((legendreSym.eq_one_iff q hz1).mp hleg1)
    obtain ⟨t, ht⟩ := hensel_sq_odd_prime hq hq2 hndvd1 hroot e
    refine ⟨t, dvd_trans ht ?_⟩
    unfold Q_eval
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rcases legendreSym.eq_one_or_neg_one q hz2 with hleg2 | hleg2
    · have hroot := exists_sq_mod_of_isSquare_zmod hq ((legendreSym.eq_one_iff q hz2).mp hleg2)
      obtain ⟨t, ht⟩ := hensel_sq_odd_prime hq hq2 hndvd2 hroot e
      refine ⟨t, dvd_trans ht ?_⟩
      unfold Q_eval
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · have hleg12 : legendreSym q ((p₁ * p₂ : ℕ) : ℤ) = 1 := by
        rw [Nat.cast_mul, legendreSym.mul, hleg1, hleg2]
        ring
      have hroot := exists_sq_mod_of_isSquare_zmod hq ((legendreSym.eq_one_iff q hz12).mp hleg12)
      obtain ⟨t, ht⟩ := hensel_sq_odd_prime hq hq2 hndvd12 hroot e
      refine ⟨t, dvd_trans ht ?_⟩
      unfold Q_eval
      exact dvd_mul_left _ _

private lemma Q_eval_modEq {p₁ p₂ : ℕ} {m t₁ t₂ : ℤ} (h : t₁ ≡ t₂ [ZMOD m]) :
    Q_eval p₁ p₂ t₁ ≡ Q_eval p₁ p₂ t₂ [ZMOD m] := by
  unfold Q_eval
  have hsq : t₁ ^ 2 ≡ t₂ ^ 2 [ZMOD m] := h.pow 2
  exact ((hsq.sub_right _).mul (hsq.sub_right _)).mul (hsq.sub_right _)

/-- **Universal Modular Solvability of `Q_K`:**
For every positive integer `d > 0`, there exists `t : ℤ` such that `(d : ℤ) ∣ Q_K(t)`. -/
theorem Q_universal_mod_solvable {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hmod₁ : p₁ ≡ 1 [MOD 8]) (hmod₂ : p₂ ≡ 1 [MOD 8 * p₁]) :
    ∀ d : ℕ, 0 < d → ∃ t : ℤ, (d : ℤ) ∣ Q_eval p₁ p₂ t := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨0, one_dvd _⟩
    · have hd_gt1 : 1 < d := by omega
      let q : ℕ := d.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ d := Nat.minFac_dvd d
      let e : ℕ := d.factorization q
      have he_pos : 0 < e :=
        Nat.Prime.factorization_pos_of_dvd hq (by omega) hqd
      let a : ℕ := q ^ e
      have ha_dvd : a ∣ d := Nat.ordProj_dvd d q
      have ha_gt1 : 1 < a := Nat.one_lt_pow (by omega) hq.one_lt
      let b : ℕ := d / a
      have hab : a * b = d := Nat.mul_div_cancel' ha_dvd
      have hb_pos : 0 < b := by
        by_contra hb0
        have hb_eq : b = 0 := Nat.eq_zero_of_not_pos hb0
        rw [hb_eq, mul_zero] at hab
        omega
      have hb_lt : b < d := by
        calc
          b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
          _ = d := hab
      have hq_not_dvd_b : ¬ q ∣ b := by
        intro hqb
        have h1 : q ^ (e + 1) ∣ d := by
          rw [← hab, pow_succ]
          exact Nat.mul_dvd_mul_left (q ^ e) hqb
        have hle : e + 1 ≤ d.factorization q :=
          (hq.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have hcop_nat : Nat.Coprime a b :=
        (hq.coprime_iff_not_dvd.mpr hq_not_dvd_b).pow_left e
      obtain ⟨t₁, ht₁⟩ := Q_prime_power_solvable hp₁ hp₂ hne hmod₁ hmod₂ q hq e
      obtain ⟨t₂, ht₂⟩ := ih b hb_lt hb_pos
      have hcop_int : IsCoprime (a : ℤ) (b : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop_nat
      obtain ⟨u, v, huv⟩ := hcop_int
      let t : ℤ := t₁ * (v * (b : ℤ)) + t₂ * (u * (a : ℤ))
      have ht_mod_a : t ≡ t₁ [ZMOD (a : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(t₁ - t₂) * u, ?_⟩
        have hv : v * (b : ℤ) = 1 - u * (a : ℤ) := by linarith
        dsimp only [t]
        rw [hv]
        ring
      have ht_mod_b : t ≡ t₂ [ZMOD (b : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(t₂ - t₁) * v, ?_⟩
        have hu : u * (a : ℤ) = 1 - v * (b : ℤ) := by linarith
        dsimp only [t]
        rw [hu]
        ring
      have ha_dvd_Qt : (a : ℤ) ∣ Q_eval p₁ p₂ t := by
        have hQmod := Q_eval_modEq (p₁ := p₁) (p₂ := p₂) ht_mod_a
        have h0 : Q_eval p₁ p₂ t₁ ≡ 0 [ZMOD (a : ℤ)] := Int.modEq_zero_iff_dvd.mpr ht₁
        exact Int.modEq_zero_iff_dvd.mp (hQmod.trans h0)
      have hb_dvd_Qt : (b : ℤ) ∣ Q_eval p₁ p₂ t := by
        have hQmod := Q_eval_modEq (p₁ := p₁) (p₂ := p₂) ht_mod_b
        have h0 : Q_eval p₁ p₂ t₂ ≡ 0 [ZMOD (b : ℤ)] := Int.modEq_zero_iff_dvd.mpr ht₂
        exact Int.modEq_zero_iff_dvd.mp (hQmod.trans h0)
      refine ⟨t, ?_⟩
      have hd_eq : (d : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hab.symm
      rw [hd_eq]
      obtain ⟨ka, hka⟩ := ha_dvd_Qt
      obtain ⟨kb, hkb⟩ := hb_dvd_Qt
      refine ⟨kb * u + ka * v, ?_⟩
      have h1 : Q_eval p₁ p₂ t * u * (a : ℤ) = ((b : ℤ) * kb) * u * (a : ℤ) := by rw [hkb]
      have h2 : Q_eval p₁ p₂ t * v * (b : ℤ) = ((a : ℤ) * ka) * v * (b : ℤ) := by rw [hka]
      calc
        Q_eval p₁ p₂ t = Q_eval p₁ p₂ t * (u * (a : ℤ) + v * (b : ℤ)) := by rw [huv, mul_one]
        _ = Q_eval p₁ p₂ t * u * (a : ℤ) + Q_eval p₁ p₂ t * v * (b : ℤ) := by ring
        _ = ((b : ℤ) * kb) * u * (a : ℤ) + ((a : ℤ) * ka) * v * (b : ℤ) := by rw [h1, h2]
        _ = (a : ℤ) * (b : ℤ) * (kb * u + ka * v) := by ring

/-- Packaged denominator-clearing polynomial theorem for any number field `K`. -/
theorem exists_denominator_poly_all_number_fields (K : Type*) [Field K] [NumberField K] :
    ∃ p₁ p₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      p₁ ≡ 1 [MOD 8] ∧ p₂ ≡ 1 [MOD 8 * p₁] ∧
      (∀ t : K, Q_eval p₁ p₂ t ≠ 0) ∧
      (∀ d : ℕ, 0 < d → ∃ t : ℤ, (d : ℤ) ∣ Q_eval p₁ p₂ t) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, hmod₁, hmod₂, h1, h2, h12⟩ := exists_denominator_primes K
  exact ⟨p₁, p₂, hp₁, hp₂, hne, hmod₁, hmod₂,
    Q_eval_ne_zero h1 h2 h12,
    Q_universal_mod_solvable hp₁ hp₂ hne hmod₁ hmod₂⟩

/-! ## Section 3: Uniform Subring Theorem for Every Number Field `K` -/

/-- Ring-general version of `DefinesNativeIntegers`: `D ∈ ℤ[X, W₁, …, Wᵣ]` defines `ℤ`
in a commutative ring `A` if `x ∈ A` is an integer cast iff `∃ w : Fin r → A, D(x, w) = 0`.
When `A` is a field, this is definitionally equal to
`Sec7_IntegerReduction.DefinesNativeIntegers (K := A) D`. -/
def DefinesIntegersInRing (A : Type*) [CommRing A] {r : ℕ}
    (D : MvPolynomial (Fin (r + 1)) ℤ) : Prop :=
  ∀ x : A, (∃ n : ℤ, x = (n : A)) ↔
    ∃ w : Fin r → A, D.eval₂ (Int.castRingHom A) (Fin.cons x w) = 0

/-- `Q_K(X 1)` viewed as a multivariate integer polynomial in `Fin (m + 2)`. -/
noncomputable def Q_mv (m p₁ p₂ : ℕ) : MvPolynomial (Fin (m + 2)) ℤ :=
  (X (1 : Fin (m + 2)) ^ 2 - C (p₁ : ℤ)) *
    (X (1 : Fin (m + 2)) ^ 2 - C (p₂ : ℤ)) *
    (X (1 : Fin (m + 2)) ^ 2 - C ((p₁ * p₂ : ℕ) : ℤ))

private lemma eval₂_Q_mv {m : ℕ} {A : Type*} [CommRing A] (p₁ p₂ : ℕ)
    (x t : A) (u : Fin m → A) :
    (Q_mv m p₁ p₂).eval₂ (Int.castRingHom A) (Fin.cons x (Fin.cons t u)) =
      Q_eval p₁ p₂ t := by
  simp [Q_mv, Q_eval]

/-- Witness-variable homogenization of `P ∈ MvPolynomial (Fin (m + 1)) ℤ` by
`Q_K(t)^(P.totalDegree)`:
- variable `0` is `x`,
- variable `1` is `t`,
- variables `i.succ.succ` (`i : Fin m`) are the cleared witness coordinates `u_i = Q_K(t) * y_i`. -/
noncomputable def homogenizeByQ {m : ℕ} (p₁ p₂ : ℕ)
    (P : MvPolynomial (Fin (m + 1)) ℤ) : MvPolynomial (Fin (m + 2)) ℤ :=
  ∑ e ∈ P.support,
    C (P.coeff e) * X (0 : Fin (m + 2)) ^ e 0 *
      (∏ i : Fin m, X i.succ.succ ^ e i.succ) *
      Q_mv m p₁ p₂ ^ (P.totalDegree - ∑ i : Fin m, e i.succ)

/-- Exact scaling identity for `homogenizeByQ` over any commutative ring `A`:
`F_K(x, t, Q_K(t) • y) = Q_K(t)^(P.totalDegree) * P(x, y)`. -/
theorem eval₂_homogenizeByQ_scale {m : ℕ} {A : Type*} [CommRing A]
    (p₁ p₂ : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (x t : A) (y : Fin m → A) :
    (homogenizeByQ p₁ p₂ P).eval₂ (Int.castRingHom A)
        (Fin.cons x (Fin.cons t (fun i => Q_eval p₁ p₂ t * y i))) =
      Q_eval p₁ p₂ t ^ P.totalDegree * P.eval₂ (Int.castRingHom A) (Fin.cons x y) := by
  classical
  set q : A := Q_eval p₁ p₂ t
  set v : Fin (m + 2) → A := Fin.cons x (Fin.cons t (fun i => q * y i))
  rw [homogenizeByQ, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegY_le : (∑ i : Fin m, e i.succ) ≤ P.totalDegree := by
    have h1 : (∑ i : Fin m, e i.succ) ≤ ∑ j : Fin (m + 1), e j := by
      rw [Fin.sum_univ_succ]
      omega
    have h2 : (∑ j : Fin (m + 1), e j) = e.sum (fun _ k => k) := by
      unfold Finsupp.sum
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        simpa [Finsupp.mem_support_iff] using hj)
    rw [h2] at h1
    exact le_trans h1 (MvPolynomial.le_totalDegree he)
  have hQeval : (Q_mv m p₁ p₂).eval₂ (Int.castRingHom A) v = q := eval₂_Q_mv p₁ p₂ x t _
  have hv0 : v 0 = x := rfl
  have hvsucc : ∀ i : Fin m, v i.succ.succ = q * y i := fun i => rfl
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_prod, hv0, hvsucc, hQeval]
  have hprod_split : (∏ i : Fin m, (q * y i) ^ e i.succ) =
      q ^ (∑ i : Fin m, e i.succ) * ∏ i : Fin m, y i ^ e i.succ := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hq_pow : q ^ (∑ i : Fin m, e i.succ) * q ^ (P.totalDegree - ∑ i : Fin m, e i.succ) =
      q ^ P.totalDegree := by
    rw [← pow_add, Nat.add_sub_of_le hdegY_le]
  let xy : Fin (m + 1) → A := Fin.cons x y
  have hprod_fin : (∏ j : Fin (m + 1), (xy j) ^ e j) =
      x ^ e 0 * ∏ i : Fin m, y i ^ e i.succ := by
    rw [Fin.prod_univ_succ]
    simp [xy]
  change (Int.castRingHom A) (P.coeff e) * x ^ e 0 *
      (∏ i : Fin m, (q * y i) ^ e i.succ) *
      q ^ (P.totalDegree - ∑ i : Fin m, e i.succ) =
    q ^ P.totalDegree * ((Int.castRingHom A) (P.coeff e) * ∏ j : Fin (m + 1), (xy j) ^ e j)
  rw [hprod_split, hprod_fin]
  calc
    (Int.castRingHom A) (P.coeff e) * x ^ e 0 *
        (q ^ (∑ i : Fin m, e i.succ) * ∏ i : Fin m, y i ^ e i.succ) *
        q ^ (P.totalDegree - ∑ i : Fin m, e i.succ)
        = (q ^ (∑ i : Fin m, e i.succ) * q ^ (P.totalDegree - ∑ i : Fin m, e i.succ)) *
            ((Int.castRingHom A) (P.coeff e) * (x ^ e 0 * ∏ i : Fin m, y i ^ e i.succ)) := by
          ring
    _ = q ^ P.totalDegree *
          ((Int.castRingHom A) (P.coeff e) * (x ^ e 0 * ∏ i : Fin m, y i ^ e i.succ)) := by
        rw [hq_pow]

/-- **HEADLINE UNIFORM SUBRING THEOREM FOR EVERY NUMBER FIELD `K`**
(`uniform_subring_polynomial_all_number_fields`):

Let `K` be **ANY** number field (`[Field K] [NumberField K]`, including totally imaginary `K`!).
Given ANY integer polynomial `P ∈ MvPolynomial (Fin (m + 1)) ℤ` that defines `ℤ` in `K` with
rational witnesses:
- Completeness with rational witnesses:
  `∀ n : ℤ, ∃ y : Fin m → ℚ, P.eval₂ (Int.castRingHom K) (Fin.cons (n : K) (fun i => (y i : K))) = 0`
- Soundness over `K`:
  `∀ x : K, (∃ y : Fin m → K, P.eval₂ (Int.castRingHom K) (Fin.cons x y) = 0) → ∃ n : ℤ, x = (n : K)`

there exists **ONE single polynomial `F_K ∈ MvPolynomial (Fin (m + 2)) ℤ`** such that:
1. **Integer witnesses:** `∀ n : ℤ, ∃ w : Fin (m + 1) → ℤ, F_K(n, w) = 0`;
2. **Defines `ℤ` in `K`:** `Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K`; and
3. **Uniformly defines `ℤ` in EVERY unital subring `R ⊆ K`:**
   `∀ (R : Subring K), DefinesIntegersInRing R F_K`. -/
theorem uniform_subring_polynomial_all_number_fields
    {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hRat : ∀ n : ℤ, ∃ y : Fin m → ℚ,
      P.eval₂ (Int.castRingHom K) (Fin.cons (n : K) (fun i => (y i : K))) = 0)
    (hSound : ∀ x : K,
      (∃ y : Fin m → K, P.eval₂ (Int.castRingHom K) (Fin.cons x y) = 0) →
        ∃ n : ℤ, x = (n : K)) :
    ∃ F_K : MvPolynomial (Fin (m + 2)) ℤ,
      (∀ n : ℤ, ∃ w : Fin (m + 1) → ℤ,
        F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K ∧
      (∀ (R : Subring K), DefinesIntegersInRing R F_K) := by
  classical
  obtain ⟨p₁, p₂, -, -, -, -, -, hQne, hQmod⟩ :=
    exists_denominator_poly_all_number_fields K
  let F_K : MvPolynomial (Fin (m + 2)) ℤ := homogenizeByQ p₁ p₂ P
  -- 1. Integer witnesses for every `n : ℤ`
  have hInt : ∀ n : ℤ, ∃ w : Fin (m + 1) → ℤ,
      F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0 := by
    intro n
    obtain ⟨y, hyK⟩ := hRat n
    have hyQ : P.eval₂ (Int.castRingHom ℚ) (Fin.cons (n : ℚ) y) = 0 := by
      apply (algebraMap ℚ K).injective
      rw [map_zero, map_intCast_eval₂ (algebraMap ℚ K)]
      convert hyK using 2
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    let D_nat : ℕ := ∏ i : Fin m, (y i).den
    have hD_pos : 0 < D_nat := Finset.prod_pos fun i _ => (y i).pos
    obtain ⟨t, ht⟩ := hQmod D_nat hD_pos
    obtain ⟨r, hr⟩ := ht
    let qZ : ℤ := Q_eval p₁ p₂ t
    have hqZ : qZ = (D_nat : ℤ) * r := hr
    let uZ : Fin m → ℤ := fun i =>
      (y i).num * ((∏ j ∈ Finset.univ.erase i, (y j).den : ℕ) : ℤ) * r
    have huQ : ∀ i : Fin m, (uZ i : ℚ) = Q_eval p₁ p₂ (t : ℚ) * y i := by
      intro i
      have hQcast : (qZ : ℚ) = Q_eval p₁ p₂ (t : ℚ) := by
        dsimp only [qZ, Q_eval]
        push_cast
        rfl
      rw [← hQcast, hqZ]
      have hmul_den : D_nat = (y i).den * ∏ j ∈ Finset.univ.erase i, (y j).den :=
        (Finset.mul_prod_erase Finset.univ (fun j : Fin m => (y j).den) (Finset.mem_univ i)).symm
      have hD_cast : ((D_nat : ℤ) : ℚ) =
          ((y i).den : ℚ) * ((∏ j ∈ Finset.univ.erase i, (y j).den : ℕ) : ℚ) := by
        exact_mod_cast hmul_den
      have hnum : ((y i).den : ℚ) * y i = ((y i).num : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]
      dsimp only [uZ]
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hD_cast]
      calc
        ((y i).num : ℚ) * ((∏ j ∈ Finset.univ.erase i, (y j).den : ℕ) : ℚ) * (r : ℚ)
            = (((y i).den : ℚ) * y i) *
                ((∏ j ∈ Finset.univ.erase i, (y j).den : ℕ) : ℚ) * (r : ℚ) := by
              rw [hnum]
        _ = ((y i).den : ℚ) * ((∏ j ∈ Finset.univ.erase i, (y j).den : ℕ) : ℚ) *
              (r : ℚ) * y i := by ring
    refine ⟨Fin.cons t uZ, ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero]
    let ntuZ : Fin (m + 2) → ℤ := Fin.cons n (Fin.cons t uZ)
    have hval : (fun j => (Int.castRingHom ℚ) (ntuZ j)) =
        Fin.cons (n : ℚ) (Fin.cons (t : ℚ) (fun i => Q_eval p₁ p₂ (t : ℚ) * y i)) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [ntuZ]
      · refine Fin.cases ?_ (fun i => ?_) k
        · simp [ntuZ]
        · simpa [ntuZ] using huQ i
    change (Int.castRingHom ℚ) (F_K.eval₂ (Int.castRingHom ℤ) ntuZ) = 0
    rw [map_intCast_eval₂ (Int.castRingHom ℚ), hval,
      eval₂_homogenizeByQ_scale p₁ p₂ P (n : ℚ) (t : ℚ) y, hyQ, mul_zero]
  -- 2. Soundness over `K`
  have hSoundK : ∀ (x : K) (w : Fin (m + 1) → K),
      F_K.eval₂ (Int.castRingHom K) (Fin.cons x w) = 0 → ∃ n : ℤ, x = (n : K) := by
    intro x w hw
    let t : K := w 0
    let u : Fin m → K := Fin.tail w
    let q : K := Q_eval p₁ p₂ t
    have hq_ne : q ≠ 0 := hQne t
    let y : Fin m → K := fun i => u i / q
    have hw_eq : (Fin.cons x w : Fin (m + 2) → K) =
        Fin.cons x (Fin.cons t (fun i => q * y i)) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) k
        · rfl
        · simp [t, u, y, q, mul_div_cancel₀ _ hq_ne]
    rw [hw_eq, eval₂_homogenizeByQ_scale p₁ p₂ P x t y] at hw
    have hP0 : P.eval₂ (Int.castRingHom K) (Fin.cons x y) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (pow_ne_zero P.totalDegree hq_ne)
    exact hSound x ⟨y, hP0⟩
  -- 3. Uniform definition in `K` and in every unital subring `R : Subring K`
  have hDefK : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨wZ, hwZ⟩ := hInt n
      refine ⟨fun i => (wZ i : K), ?_⟩
      let nwZ : Fin (m + 2) → ℤ := Fin.cons n wZ
      have hcons : Fin.cons (n : K) (fun i => (wZ i : K)) =
          fun j => (Int.castRingHom K) (nwZ j) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [nwZ]
      rw [hcons, ← map_intCast_eval₂ (Int.castRingHom K), hwZ, map_zero]
    · rintro ⟨w, hw⟩
      exact hSoundK x w hw
  have hSub : ∀ (R : Subring K), DefinesIntegersInRing R F_K := by
    intro R x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨wZ, hwZ⟩ := hInt n
      refine ⟨fun i => (wZ i : R), ?_⟩
      let nwZ : Fin (m + 2) → ℤ := Fin.cons n wZ
      have hcons : Fin.cons (n : R) (fun i => (wZ i : R)) =
          fun j => (Int.castRingHom R) (nwZ j) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [nwZ]
      rw [hcons, ← map_intCast_eval₂ (Int.castRingHom R), hwZ, map_zero]
    · rintro ⟨w, hw⟩
      let xwR : Fin (m + 2) → R := Fin.cons x w
      have hK : F_K.eval₂ (Int.castRingHom K)
          (Fin.cons (x : K) (fun i => (w i : K))) = 0 := by
        have hcons : Fin.cons (x : K) (fun i => (w i : K)) =
            fun j => R.subtype (xwR j) := by
          funext j
          refine Fin.cases ?_ (fun i => ?_) j <;> rfl
        rw [hcons, ← map_intCast_eval₂ R.subtype, hw, map_zero]
      obtain ⟨n, hn⟩ := hSoundK (x : K) (fun i => (w i : K)) hK
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
  exact ⟨F_K, hInt, hDefK, hSub⟩

/-! ### Section 4: Full Pipeline — Basis Expansion + Uniform Subring Definition Without Rational-Witness Hypothesis -/

private noncomputable def coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (t : Fin d) (P : MvPolynomial σ K) :
    MvPolynomial σ ℚ :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (B.repr (P.coeff e) t)

private lemma coeff_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (t : Fin d) (P : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (coordPoly B t P).coeff e = B.repr (P.coeff e) t := by
  classical
  rw [coordPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · simp [he]
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero, Finsupp.zero_apply]
    simp [he]

private lemma eq_sum_C_mul_map_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (P : MvPolynomial σ K) :
    P = ∑ t : Fin d, C (B t) * MvPolynomial.map (algebraMap ℚ K) (coordPoly B t P) := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_coordPoly]
  conv_lhs => rw [← B.sum_repr (P.coeff e)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Algebra.smul_def, mul_comm]

private lemma eval_eq_sum_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (P : MvPolynomial σ K) (v : σ → K) :
    P.eval v = ∑ t : Fin d, B t * (coordPoly B t P).eval₂ (algebraMap ℚ K) v := by
  conv_lhs => rw [eq_sum_C_mul_map_coordPoly B P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]

/-- Given ANY native integer polynomial `D` defining `ℤ` in an arbitrary number field `K`,
expanding its witnesses in a `ℚ`-basis of `K` and collapsing the coordinate equations with
`combine_fin_nonreal` produces a single integer polynomial `P` defining `ℤ` in `K` with
**rational witnesses** for every `n : ℤ`. -/
theorem exists_rational_witness_polynomial_all_fields
    {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (D : MvPolynomial (Fin (r + 1)) ℤ)
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin (N + 1)) ℤ),
      (∀ n : ℤ, ∃ u : Fin N → ℚ,
        P.eval₂ (Int.castRingHom K) (Fin.cons (n : K) (fun i => (u i : K))) = 0) ∧
      (∀ x : K,
        (∃ u : Fin N → K, P.eval₂ (Int.castRingHom K) (Fin.cons x u) = 0) →
          ∃ n : ℤ, x = (n : K)) := by
  classical
  let d := Module.finrank ℚ K
  let B : Module.Basis (Fin d) ℚ K := Module.finBasis ℚ K
  let N := r * d
  let basisSubst : Fin (r + 1) → MvPolynomial (Fin (N + 1)) K :=
    Fin.cases (X 0) (fun j => ∑ t : Fin d, C (B t) * X (finProdFinEquiv (j, t)).succ)
  let expanded : MvPolynomial (Fin (N + 1)) K :=
    D.eval₂ (C.comp (Int.castRingHom K)) basisSubst
  have hexpEval : ∀ (x : K) (u : Fin N → K),
      expanded.eval (Fin.cons x u) =
        D.eval₂ (Int.castRingHom K)
          (Fin.cons x (fun j => ∑ t : Fin d, B t * u (finProdFinEquiv (j, t)))) := by
    intro x u
    dsimp only [expanded]
    rw [MvPolynomial.hom_eval₂ D (C.comp (Int.castRingHom K))
      (MvPolynomial.eval (Fin.cons x u)) basisSubst]
    have hring : (MvPolynomial.eval (Fin.cons x u)).comp (C.comp (Int.castRingHom K)) =
        Int.castRingHom K := RingHom.ext_int _ _
    rw [hring]
    congr 1
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [basisSubst]
    · simp [basisSubst, map_sum, map_mul]
  have hclear : ∀ t : Fin d, ∃ (H : MvPolynomial (Fin (N + 1)) ℤ) (b : ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) H = C (b : ℚ) * coordPoly B t expanded :=
    fun t => Sec7_IntegerCoefficients.clear_rational_coefficients (coordPoly B t expanded)
  choose H b hb hH using hclear
  obtain ⟨P, hPK, -⟩ := combine_fin_nonreal (K := K) H
  refine ⟨N, P, ?_, ?_⟩
  · intro n
    obtain ⟨y, hy⟩ := (hD (n : K)).mp ⟨n, rfl⟩
    let u : Fin N → ℚ := fun a =>
      B.repr (y (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2
    refine ⟨u, ?_⟩
    rw [hPK]
    intro t
    let nuQ : Fin (N + 1) → ℚ := Fin.cons (n : ℚ) u
    have hcoord0 : ∀ s : Fin d, (coordPoly B s expanded).eval nuQ = 0 := by
      have hy_repr : ∀ j : Fin r,
          ∑ s : Fin d, B s * algebraMap ℚ K (u (finProdFinEquiv (j, s))) = y j := by
        intro j
        have hsum : ∑ s : Fin d, (B.repr (y j) s) • B s = y j := B.sum_repr (y j)
        rw [← hsum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [u, Equiv.symm_apply_apply, Algebra.smul_def, mul_comm]
      have hexp0 : expanded.eval (fun a => algebraMap ℚ K (nuQ a)) = 0 := by
        have hcons : (fun a => algebraMap ℚ K (nuQ a)) =
            Fin.cons (n : K) (fun a => algebraMap ℚ K (u a)) := by
          funext a
          refine Fin.cases ?_ (fun j => ?_) a <;> simp [nuQ]
        rw [hcons, hexpEval]
        simp_rw [hy_repr]
        exact hy
      rw [eval_eq_sum_coordPoly B] at hexp0
      have hlin : ∑ s : Fin d, ((coordPoly B s expanded).eval nuQ) • B s = 0 := by
        rw [← hexp0]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.smul_def, mul_comm]
        congr 1
        exact MvPolynomial.hom_eval₂ (coordPoly B s expanded)
          (RingHom.id ℚ) (algebraMap ℚ K) nuQ
      exact Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
    have hq := congrArg (MvPolynomial.eval nuQ) (hH t)
    rw [MvPolynomial.eval_map, map_mul, MvPolynomial.eval_C, hcoord0 t, mul_zero] at hq
    have hK := congrArg (algebraMap ℚ K) hq
    rw [map_zero, map_intCast_eval₂ (algebraMap ℚ K)] at hK
    convert hK using 2
    funext a
    refine Fin.cases ?_ (fun j => ?_) a <;> simp [nuQ]
  · rintro x ⟨u, hu⟩
    rw [hPK] at hu
    refine (hD x).mpr ⟨fun j => ∑ t : Fin d, B t * u (finProdFinEquiv (j, t)), ?_⟩
    rw [← hexpEval x u, eval_eq_sum_coordPoly B]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hK := congrArg (MvPolynomial.eval₂ (algebraMap ℚ K) (Fin.cons x u)) (hH t)
    have hcast : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      RingHom.ext_int _ _
    rw [MvPolynomial.eval₂_map, hcast, hu t, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hK
    have hbK : algebraMap ℚ K (b t : ℚ) ≠ 0 := by
      have hbq : (b t : ℚ) ≠ 0 := by exact_mod_cast hb t
      exact (map_ne_zero (algebraMap ℚ K)).mpr hbq
    have hzero : (coordPoly B t expanded).eval₂ (algebraMap ℚ K) (Fin.cons x u) = 0 :=
      (mul_eq_zero.mp hK.symm).resolve_left hbK
    rw [hzero, mul_zero]

/-- **Uniform Subring Theorem from ANY native integer polynomial `D` over ANY number field `K`:**
No real embedding and no rational-witness hypothesis are required! -/
theorem uniform_subring_polynomial_of_native_all_fields
    {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (D : MvPolynomial (Fin (r + 1)) ℤ)
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) :
    ∃ (s : ℕ), 0 < s ∧ ∃ F_K : MvPolynomial (Fin (s + 1)) ℤ,
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K ∧
      (∀ (R : Subring K), DefinesIntegersInRing R F_K) := by
  obtain ⟨N, P, hRat, hSound⟩ := exists_rational_witness_polynomial_all_fields D hD
  obtain ⟨F_K, hInt, hDefK, hSub⟩ :=
    uniform_subring_polynomial_all_number_fields P hRat hSound
  exact ⟨N + 1, Nat.zero_lt_succ N, F_K, hInt, hDefK, hSub⟩

/-- **Full Uniform Subring Theorem from `IsDiophantine` over EVERY number field `K`:**
For ANY number field `K` (real, mixed, or totally imaginary!), if `ℤ` is Diophantine
in `K`, then there exist `s > 0` and ONE single polynomial `F_K ∈ MvPolynomial (Fin (s + 1)) ℤ`
with integer witnesses defining `ℤ` simultaneously in EVERY unital subring `R : Subring K`. -/
theorem uniform_subring_polynomial_of_isDiophantine_all_fields
    {K : Type} [Field K] [NumberField K]
    (h : TotallyRealH10.IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    ∃ (s : ℕ), 0 < s ∧ ∃ F_K : MvPolynomial (Fin (s + 1)) ℤ,
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        F_K.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) F_K ∧
      (∀ (R : Subring K), DefinesIntegersInRing R F_K) := by
  obtain ⟨_, _, D, hD⟩ := exists_native_polynomial_all_fields h
  exact uniform_subring_polynomial_of_native_all_fields D hD

end TotallyRealH10.AllFields_UniformSubrings
