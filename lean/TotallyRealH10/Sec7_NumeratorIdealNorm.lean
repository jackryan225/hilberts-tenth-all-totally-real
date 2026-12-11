import TotallyRealH10.Sec7_NumberFieldRecognition
import Mathlib.Tactic

set_option autoImplicit false

/-!
# §7.1 Numerator-ideal norm `A(P')` and the one-input height bound

This file formalizes, purely in Mathlib and over genuine number fields, the
arithmetic of `totally-real-h10.tex` §7.1 (and the height squeeze of §7.2).

* For `α : F` in a number field `F` we define the genuine numerator ideal
  `numIdeal α = ∏_{𝔓 : v_𝔓(α) > 0} 𝔓 ^ v_𝔓(α)` over `HeightOneSpectrum (𝓞 F)`
  and its absolute norm `numeratorIdealNorm α = A(α) = N(numIdeal α)`.
* A place with positive valuation contributes to `A(α)` no matter what
  happens at other places (no cancellation between zeros and poles).
* Distinct rational primes each lying below some zero of `α` have product
  `≤ A(α)`; consequently the split-place product
  `M = ∏_{w ∈ T} N(w) ≤ ∏_ℓ ℓ^d ≤ A(α)^d`, `d = [K:ℚ]`.
* Two tube bounds at `ξ` and `ξ + x` give `h(x) ≤ (2 C_H + log 2) A^{d₁}`.
* The split-prime height squeeze at `p₀` then forces `x = n`.

The valuation `ord` and the height lemmas are reused from
`TotallyRealH10.Sec7_NumberFieldRecognition`.
-/

namespace TotallyRealH10.Sec7_NumeratorIdealNorm

open IsDedekindDomain NumberField
open scoped BigOperators NumberField
open TotallyRealH10.Sec7_NumberFieldRecognition

section Basic

variable {F : Type*} [Field F] [NumberField F]

/-- Every finite place has residue norm at least `2`. -/
theorem one_lt_absNorm (v : HeightOneSpectrum (𝓞 F)) : 1 < v.asIdeal.absNorm := by
  have h0 : v.asIdeal.absNorm ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

/-- Only finitely many places see a zero of `α`. -/
theorem numSupportSet_finite (α : F) :
    {v : HeightOneSpectrum (𝓞 F) | 0 < ord v α}.Finite := by
  by_cases hα : α = 0
  · subst hα; simp
  have hfin : (Function.mulSupport fun w : FinitePlace F => w α⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hα)
  refine (hfin.image FinitePlace.equivHeightOneSpectrum).subset ?_
  intro v hv
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
  change FinitePlace.mk v α⁻¹ ≠ 1
  intro h1
  have hlog := log_finitePlace_inv v hα
  rw [h1, Real.log_one] at hlog
  have hN : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast one_lt_absNorm v
  have hv' : (0 : ℝ) < ord v α := by exact_mod_cast hv
  have := mul_pos hv' (Real.log_pos hN)
  linarith

/-- The finite set of places where `α` has a zero. -/
noncomputable def numSupport (α : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (numSupportSet_finite α).toFinset

theorem mem_numSupport {α : F} {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ numSupport α ↔ 0 < ord v α := by
  simp [numSupport]

/-- The genuine numerator ideal `𝔑 = ∏_{v(α) > 0} 𝔓_v ^ v(α)` of `α`. -/
noncomputable def numIdeal (α : F) : Ideal (𝓞 F) :=
  ∏ v ∈ numSupport α, v.asIdeal ^ (ord v α).toNat

/-- The numerator-ideal norm `A(α) = N_{F/ℚ}(𝔑)`. -/
noncomputable def numeratorIdealNorm (α : F) : ℕ :=
  Ideal.absNorm (numIdeal α)

theorem numeratorIdealNorm_eq_prod (α : F) :
    numeratorIdealNorm α =
      ∏ v ∈ numSupport α, v.asIdeal.absNorm ^ (ord v α).toNat := by
  simp [numeratorIdealNorm, numIdeal, map_prod, map_pow]

theorem one_le_numeratorIdealNorm (α : F) : 1 ≤ numeratorIdealNorm α := by
  rw [numeratorIdealNorm_eq_prod]
  exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ =>
    pow_ne_zero _ (by have := one_lt_absNorm v; omega))

theorem pow_dvd_numIdeal {α : F} {v : HeightOneSpectrum (𝓞 F)} (hv : 0 < ord v α) :
    v.asIdeal ^ (ord v α).toNat ∣ numIdeal α :=
  Finset.dvd_prod_of_mem _ (mem_numSupport.2 hv)

/-- **No cancellation.** A place `v` with `v(α) > 0` divides the numerator
ideal, and its norm (which is `> 1`) — indeed its full power `N(v)^{v(α)}` —
divides `A(α)`.  This holds whatever the valuations of `α` at all other
places (in particular regardless of any poles of `α` elsewhere). -/
theorem numeratorExponent_pos_despite_denominator {α : F} {v : HeightOneSpectrum (𝓞 F)}
    (hv : 0 < ord v α) :
    v ∈ numSupport α ∧ v.asIdeal ∣ numIdeal α ∧
      v.asIdeal.absNorm ^ (ord v α).toNat ∣ numeratorIdealNorm α ∧
      v.asIdeal.absNorm ∣ numeratorIdealNorm α ∧ 1 < v.asIdeal.absNorm := by
  have hpos : (ord v α).toNat ≠ 0 := by omega
  have hpow := pow_dvd_numIdeal hv
  have hpowN : v.asIdeal.absNorm ^ (ord v α).toNat ∣ numeratorIdealNorm α := by
    have := map_dvd Ideal.absNorm hpow
    rwa [map_pow] at this
  exact ⟨mem_numSupport.2 hv, (dvd_pow_self _ hpos).trans hpow, hpowN,
    (dvd_pow_self _ hpos).trans hpowN, one_lt_absNorm v⟩

/-- Same statement, with an explicit denominator place `w` (a pole of `α`)
present: the pole does not cancel the contribution of `v`. -/
theorem numerator_contribution_with_pole {α : F} {v w : HeightOneSpectrum (𝓞 F)}
    (hv : 0 < ord v α) (_hw : ord w α < 0) :
    1 < v.asIdeal.absNorm ∧ v.asIdeal.absNorm ∣ numeratorIdealNorm α :=
  ⟨one_lt_absNorm v, (numeratorExponent_pos_despite_denominator hv).2.2.2.1⟩

/-- The norm of a place above `p` divides `p ^ [F:ℚ]`. -/
theorem absNorm_dvd_prime_pow {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
    (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.absNorm ∣ p ^ Module.finrank ℚ F := by
  have := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hp)
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this

/-- A place above the rational prime `p` has norm a positive power of `p`. -/
theorem absNorm_eq_prime_pow {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ v.asIdeal.absNorm = p ^ f := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (absNorm_dvd_prime_pow hpv)
  have h1 := one_lt_absNorm v
  refine ⟨k, ?_, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [hk] at h1; simp at h1
  · exact h

theorem prime_dvd_absNorm {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ∣ v.asIdeal.absNorm := by
  obtain ⟨f, hf, he⟩ := absNorm_eq_prime_pow hp hpv
  rw [he]; exact dvd_pow_self p (by omega)

theorem prime_le_absNorm {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ≤ v.asIdeal.absNorm :=
  Nat.le_of_dvd (by have := one_lt_absNorm v; omega) (prime_dvd_absNorm hp hpv)

/-- A finite place lies above at most one rational prime. -/
theorem prime_eq_of_mem {v : HeightOneSpectrum (𝓞 F)} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) (hqv : (q : 𝓞 F) ∈ v.asIdeal) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime (p ^ Module.finrank ℚ F) (q ^ Module.finrank ℚ F) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hne)
  have hd := Nat.dvd_gcd (absNorm_dvd_prime_pow hpv) (absNorm_dvd_prime_pow hqv)
  rw [hcop, Nat.dvd_one] at hd
  have := one_lt_absNorm v
  omega

/-- **Rational-prime base bound.** If each prime `p ∈ L` lies below some zero
of `α`, then `∏_{p ∈ L} p ≤ A(α)`. -/
theorem rationalPrimeBase_le_numeratorIdealNorm (α : F) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) :
    ∏ p ∈ L, p ≤ numeratorIdealNorm α := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · simpa using one_le_numeratorIdealNorm α
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hcontact p₁ hp₁).choose⟩
  choose! g hg using hcontact
  have hinj : ∀ p ∈ L, ∀ q ∈ L, g p = g q → p = q := by
    intro p hp q hq hpq
    have hp' := (hg p hp).1
    rw [hpq] at hp'
    exact prime_eq_of_mem (hL p hp) (hL q hq) hp' (hg q hq).1
  rw [numeratorIdealNorm_eq_prod]
  calc
    ∏ p ∈ L, p ≤ ∏ p ∈ L, (g p).asIdeal.absNorm ^ (ord (g p) α).toNat := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hpos : (ord (g p) α).toNat ≠ 0 := by have := (hg p hp).2; omega
      exact (prime_le_absNorm (hL p hp) (hg p hp).1).trans (Nat.le_self_pow hpos _)
    _ = ∏ v ∈ L.image g, v.asIdeal.absNorm ^ (ord v α).toNat :=
      (Finset.prod_image (f := fun v => v.asIdeal.absNorm ^ (ord v α).toNat) hinj).symm
    _ ≤ ∏ v ∈ numSupport α, v.asIdeal.absNorm ^ (ord v α).toNat := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro v hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
        exact mem_numSupport.2 (hg p hp).2
      · intro v _ _
        exact Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by have := one_lt_absNorm v; omega))

/-- `(∏_{p ∈ L} p)^d ≤ A(α)^d`. -/
theorem rationalPrimeProduct_le_numeratorIdealNorm_pow (α : F) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) (d : ℕ) :
    (∏ p ∈ L, p) ^ d ≤ numeratorIdealNorm α ^ d :=
  Nat.pow_le_pow_left (rationalPrimeBase_le_numeratorIdealNorm α L hL hcontact) d

end Basic

section SplitProduct

variable {K : Type*} [Field K] [NumberField K]

/-- The places of `K` above a fixed rational prime `p` have product of norms
dividing `p ^ [K:ℚ]`. -/
theorem prod_absNorm_dvd_prime_pow (T : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ)
    (hT : ∀ w ∈ T, (p : 𝓞 K) ∈ w.asIdeal) :
    ∏ w ∈ T, w.asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := by
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ fun w hw => Ideal.dvd_span_singleton.2 (hT w hw)
    intro v _ w _ hvw
    have := v.isMaximal
    have := w.isMaximal
    exact Ideal.isCoprime_of_isMaximal fun h => hvw (HeightOneSpectrum.ext h)
  have := map_dvd Ideal.absNorm hdvd
  rwa [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this

/-- **`M ≤ ∏_ℓ ℓ^d`.** A finite set `T` of places of `K`, each above a prime of `L`,
has `∏_{w ∈ T} N(w) ≤ (∏_{ℓ ∈ L} ℓ)^{[K:ℚ]}`. -/
theorem prod_absNorm_le_rationalPrimeProduct (T : Finset (HeightOneSpectrum (𝓞 K)))
    (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
    (hT : ∀ w ∈ T, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) :
    ∏ w ∈ T, w.asIdeal.absNorm ≤ (∏ p ∈ L, p) ^ Module.finrank ℚ K := by
  classical
  choose! f hfL hf using hT
  rw [← Finset.prod_fiberwise_of_maps_to hfL, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun p hp => ?_
  refine Nat.le_of_dvd (pow_pos (hL p hp).pos _) (prod_absNorm_dvd_prime_pow _ p ?_)
  intro w hw
  obtain ⟨hwT, rfl⟩ := Finset.mem_filter.1 hw
  exact hf w hwT

/-- **`M(ξ) ≤ A(P')^d`.** If every counted place `w ∈ T` of `K` lies above a
prime `ℓ ∈ L`, and every `ℓ ∈ L` lies below a zero of `α ∈ F` (`F` any number
field, e.g. `F ⊇ K`), then `∏_{w ∈ T} N(w) ≤ A(α)^{[K:ℚ]}`. -/
theorem splitProduct_le_numeratorIdealNorm_pow {F : Type*} [Field F] [NumberField F]
    (α : F) (T : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT : ∀ w ∈ T, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α) :
    ∏ w ∈ T, w.asIdeal.absNorm ≤ numeratorIdealNorm α ^ Module.finrank ℚ K :=
  (prod_absNorm_le_rationalPrimeProduct T L hL hT).trans
    (rationalPrimeProduct_le_numeratorIdealNorm_pow α L hL hcontact _)

end SplitProduct

section Height

variable {K : Type*} [Field K] [NumberField K]

/-- Exponent comparison `M^κ ≤ (A^d)^κ = A^{dκ} ≤ A^{d₁}`. -/
theorem exponent_comparison (M : ℝ) (A d d1 : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (hA : 1 ≤ A)
    (hM0 : 0 ≤ M) (hM : M ≤ (A : ℝ) ^ d) (hExp : (d : ℝ) * κ ≤ d1) :
    M ^ κ ≤ ((A ^ d1 : ℕ) : ℝ) := by
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  calc
    M ^ κ ≤ ((A : ℝ) ^ d) ^ κ := Real.rpow_le_rpow hM0 hM hκ
    _ = (A : ℝ) ^ ((d : ℝ) * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ (A : ℝ) ^ (d1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hExp
    _ = ((A ^ d1 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- **Height pullback at two shifts.** From the tube bounds
`h(ξ) ≤ C_H M₀^κ`, `h(ξ+x) ≤ C_H M₁^κ` with `M₀, M₁ ≤ A^d` and `dκ ≤ d₁`,
the genuine Weil-height triangle inequality gives
`h(x) ≤ (2 C_H + log 2) · A^{d₁}`. -/
theorem height_pullback_two_shifts (x ξ : K) (M0 M1 : ℝ) (A d d1 : ℕ) (κ C_H : ℝ)
    (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H) (hA : 1 ≤ A) (hExp : (d : ℝ) * κ ≤ d1)
    (hM0n : 0 ≤ M0) (hM1n : 0 ≤ M1)
    (hM0 : M0 ≤ (A : ℝ) ^ d) (hM1 : M1 ≤ (A : ℝ) ^ d)
    (hξ : genuineWeilHeight K ξ ≤ C_H * M0 ^ κ)
    (hξx : genuineWeilHeight K (ξ + x) ≤ C_H * M1 ^ κ) :
    genuineWeilHeight K x ≤ (2 * C_H + Real.log 2) * ((A ^ d1 : ℕ) : ℝ) := by
  have hH : (1 : ℝ) ≤ ((A ^ d1 : ℕ) : ℝ) := by
    have : 1 ≤ A ^ d1 := Nat.one_le_pow _ _ hA
    exact_mod_cast this
  have e0 := mul_le_mul_of_nonneg_left (exponent_comparison M0 A d d1 κ hκ hA hM0n hM0 hExp) hCH
  have e1 := mul_le_mul_of_nonneg_left (exponent_comparison M1 A d d1 κ hκ hA hM1n hM1 hExp) hCH
  have htri := weilHeight_sub_le (ξ + x) ξ
  rw [add_sub_cancel_left] at htri
  have hlog := mul_le_mul_of_nonneg_left hH (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  nlinarith

/-- The genuine two-shift height bound with `A = A(α)` the numerator-ideal norm
and `M(ξ), M(ξ+x)` the norm products over the counted places `T₀, T₁`. -/
theorem height_pullback_numeratorIdealNorm {F : Type*} [Field F] [NumberField F]
    (α : F) (x ξ : K) (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT0 : ∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hT1 : ∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α)
    (d1 : ℕ) (κ C_H : ℝ) (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H)
    (hExp : (Module.finrank ℚ K : ℝ) * κ ≤ d1)
    (hξ : genuineWeilHeight K ξ ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (hξx : genuineWeilHeight K (ξ + x) ≤
      C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ) :
    genuineWeilHeight K x ≤
      (2 * C_H + Real.log 2) * ((numeratorIdealNorm α ^ d1 : ℕ) : ℝ) := by
  have h0 := splitProduct_le_numeratorIdealNorm_pow α T0 L hL hT0 hcontact
  have h1 := splitProduct_le_numeratorIdealNorm_pow α T1 L hL hT1 hcontact
  refine height_pullback_two_shifts x ξ _ _ (numeratorIdealNorm α) (Module.finrank ℚ K) d1 κ C_H
    hκ hCH (one_le_numeratorIdealNorm α) hExp (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    ?_ ?_ hξ hξx
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- **Split-prime height squeeze.** If `h(x) ≤ C₂ H`, `max(1,|n|) ≤ 2^H`, and
`v_w(x - n) ≥ t₀ H` at all `[K:ℚ]` degree-one places `w | p₀`, with
`t₀ log p₀ > C₂ + 2 log 2`, then `x = n`. -/
theorem split_prime_height_squeeze (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 H : ℕ)
    (C2 : ℝ) (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p0)
    (hp0 : 1 ≤ p0) (hH : 1 ≤ H) (ht0 : C2 + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ))
    (x : K) (n : ℤ) (hx : genuineWeilHeight K x ≤ C2 * H)
    (hn : max 1 n.natAbs ≤ 2 ^ H)
    (hDepth : x ≠ (n : K) → ∀ w ∈ S, ((t0 * H : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) :=
  eq_integer_of_split_fibre S p0 t0 H C2 hS hNorm hp0 hH ht0 x n hx hn hDepth

/-- **§7.1 + §7.2 assembled.** The two one-input tests for the same `α = ρ_E(P')`
at `ξ₀` and `ξ₀ + x`, the size condition `max(1,|n|) ≤ 2^H` with
`H = A(α)^{d₁}`, and depth `t₀ H` agreement with `n` at the split fibre above
`p₀` force `x = n`. -/
theorem native_integer_of_numeratorIdealNorm {F : Type*} [Field F] [NumberField F]
    (α : F) (x ξ0 : K) (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime)
    (hT0 : ∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hT1 : ∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal)
    (hcontact : ∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < ord v α)
    (d1 : ℕ) (κ C_H : ℝ) (hκ : 0 ≤ κ) (hCH : 0 ≤ C_H)
    (hExp : (Module.finrank ℚ K : ℝ) * κ ≤ d1)
    (hξ : genuineWeilHeight K ξ0 ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (hξx : genuineWeilHeight K (ξ0 + x) ≤
      C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 : ℕ)
    (hS : S.card = Module.finrank ℚ K) (hNorm : ∀ w ∈ S, w.asIdeal.absNorm = p0)
    (hp0 : 1 ≤ p0)
    (ht0 : (2 * C_H + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ))
    (n : ℤ) (hn : max 1 n.natAbs ≤ 2 ^ (numeratorIdealNorm α ^ d1))
    (hDepth : x ≠ (n : K) → ∀ w ∈ S,
      ((t0 * numeratorIdealNorm α ^ d1 : ℕ) : ℤ) ≤ ord w (x - n)) :
    x = (n : K) := by
  have hx := height_pullback_numeratorIdealNorm α x ξ0 T0 T1 L hL hT0 hT1 hcontact d1 κ C_H
    hκ hCH hExp hξ hξx
  exact split_prime_height_squeeze S p0 t0 (numeratorIdealNorm α ^ d1) (2 * C_H + Real.log 2)
    hS hNorm hp0 (Nat.one_le_pow _ _ (one_le_numeratorIdealNorm α)) ht0 x n hx hn hDepth

end Height

end TotallyRealH10.Sec7_NumeratorIdealNorm

#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.numeratorExponent_pos_despite_denominator
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.rationalPrimeProduct_le_numeratorIdealNorm_pow
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.splitProduct_le_numeratorIdealNorm_pow
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.height_pullback_two_shifts
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.height_pullback_numeratorIdealNorm
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.split_prime_height_squeeze
#print axioms TotallyRealH10.Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm
