import Mathlib

/-!
# §2.1 Field setup, genuinely in Mathlib

For an arbitrary totally real number field `K` (`[NumberField K] [IsTotallyReal K]`) this file
proves, with no `sorry` and no custom axioms:

1. **Prime choice.** (Dirichlet, `Nat.forall_exists_prime_gt_and_modEq`) arbitrarily large
   primes `s ≡ 5 (mod 12)` with `s ∤ disc K`, hence `s` unramified in `𝓞 K`
   (`Algebra.IsUnramifiedIn`, via `NumberField.not_dvd_discr_iff_isUnramifiedIn`), and
   `s` not a square in `K`. The non-square property is proved independently of ramification:
   only finitely many primes are squares in `K` (finitely many intermediate fields, and
   `ℚ(√s) ≠ ℚ(√t)` for distinct primes).
2. **The field `F = K(√s, ζ₃)`.** `K₁ = K[X]/(X² - s)` is a totally real number field of
   degree 2 over `K`; `X² + X + 1` is irreducible over it; `F = K₁[X]/(X² + X + 1)` is a
   totally complex number field with `[F : K] = 4`, generated over `K` by `√s, ζ₃`, and has
   the explicit `K`-involution `σ` with `σ √s = -√s`, `σ ζ₃ = ζ₃`, `σ ∘ σ = id`, `σ ≠ id`.
3. **CRT single-place mark.** For any number field `F`, prime `p`, place `a ∣ p` and modulus
   `N` prime to `p`, there is `A₀ ∈ 𝓞 F` with `v_a(A₀) = 1`, `v_b(A₀) = 0` for the other
   `b ∣ p`, and `A₀ ≡ u (mod N)` (in particular `A₀ ≡ 1 (mod 6)`), via
   `Ideal.pi_quotient_surjective` (Chinese remainder theorem).
4. **Counting.** Prime-norm distinctness and `#{v ∈ (ℤ/3)ⁿ : ∀ i, v i ≠ 0} = 2ⁿ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace TotallyRealH10.Sec2_FieldSetupGenuine

open Polynomial NumberField IsDedekindDomain Function

/-! ## 4. Counting lemmas and the non-square lemmas -/

/-- **Prime-norm distinctness (integer core, Theorem 2.3 Step 1).** If `x ≡ t` and
`y ≡ -t (mod p)` for an odd prime `p ∤ t`, then `x ≠ y`. Applied with
`x = N(m₁)`, `y = N(n₁)`. -/
theorem norms_distinct_of_residue_neq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {t x y : ℤ}
    (ht : ¬ (p : ℤ) ∣ t) (hx : x ≡ t [ZMOD p]) (hy : y ≡ -t [ZMOD p]) : x ≠ y := by
  rintro rfl
  have h2 : (p : ℤ) ∣ 2 * t := by
    have := (hx.symm.trans hy)
    have := (Int.ModEq.dvd this)
    have h' : (p : ℤ) ∣ -(2 * t) := by convert this using 1; ring
    exact (dvd_neg).1 h'
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd h2 with h | h
  · have : p ∣ 2 := by exact_mod_cast h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  · exact ht h

/-- Tuples in `(ℤ/3)ⁿ` (Kummer characters at `n` places) that are nontrivial at every place. -/
def nontrivialEverywhere (n : ℕ) : Finset (Fin n → ZMod 3) :=
  Finset.univ.filter fun v => ∀ i, v i ≠ 0

theorem card_nontrivialEverywhere (n : ℕ) : (nontrivialEverywhere n).card = 2 ^ n := by
  classical
  have : nontrivialEverywhere n = Fintype.piFinset fun _ => (Finset.univ.erase (0 : ZMod 3)) := by
    ext v; simp [nontrivialEverywhere, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem]

/-- If `x² ∈ ℚ`, every element of `ℚ[x]` has the form `a + b x` with `a b : ℚ`. -/
theorem mem_span_one_of_sq_eq {L : Type*} [Field L] [Algebra ℚ L] {x : L} {q : ℚ}
    (hx : x ^ 2 = algebraMap ℚ L q) {y : L} (hy : y ∈ Algebra.adjoin ℚ {x}) :
    ∃ a b : ℚ, y = algebraMap ℚ L a + algebraMap ℚ L b * x := by
  let M : Submodule ℚ L := Submodule.span ℚ {1, x}
  have hxM : ∀ z ∈ M, x * z ∈ M := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hz
    refine Submodule.mem_span_pair.2 ⟨b * q, a, ?_⟩
    simp only [Algebra.smul_def, map_mul, mul_one]
    rw [← hx]; ring
  have hpow : ∀ n : ℕ, x ^ n ∈ M := by
    intro n; induction n with
    | zero => simpa using Submodule.subset_span (by simp : (1 : L) ∈ ({1, x} : Set L))
    | succ n ih => rw [pow_succ']; exact hxM _ ih
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  have : aeval x P ∈ M := by
    rw [aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpow i)
  obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 this
  refine ⟨a, b, ?_⟩
  change aeval x P = _
  rw [← h]; simp [Algebra.smul_def]

theorem not_isSquare_prime_rat {s : ℕ} (hs : s.Prime) : ¬ IsSquare (s : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have : r ∣ s := ⟨r, hr⟩
  rcases (Nat.dvd_prime hs).1 this with h | h
  · subst h; simp at hr; exact hs.ne_one hr
  · subst h; have := hs.two_le; nlinarith

theorem not_isSquare_mul_primes {s t : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) :
    ¬ IsSquare ((s * t : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have h1 : s ∣ r * r := hr ▸ dvd_mul_right s t
  have h2 : s ∣ r := (hs.dvd_mul.1 h1).elim id id
  obtain ⟨k, rfl⟩ := h2
  have : s * t = s * (k * (s * k)) := by rw [hr]; ring
  have ht' : t = k * (s * k) := Nat.eq_of_mul_eq_mul_left hs.pos this
  have : s ∣ t := ⟨k * k, by rw [ht']; ring⟩
  exact hst ((Nat.prime_dvd_prime_iff_eq hs ht).1 this)

open IntermediateField in
theorem finite_primes_isSquare (K : Type*) [Field K] [NumberField K] :
    {s : ℕ | s.Prime ∧ IsSquare (s : K)}.Finite := by
  classical
  have : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element _ _ (Field.exists_primitive_element ℚ K)
  choose r hr using fun s : {s : ℕ | s.Prime ∧ IsSquare (s : K)} => s.2.2
  have hsq : ∀ s : {s : ℕ | s.Prime ∧ IsSquare (s : K)},
      r s ^ 2 = algebraMap ℚ K ((s : ℕ) : ℚ) := fun s => by rw [map_natCast, hr s, sq]
  let f : {s : ℕ | s.Prime ∧ IsSquare (s : K)} → IntermediateField ℚ K := fun s => ℚ⟮r s⟯
  have hf : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hne' : (s : ℕ) ≠ t := fun h => hne (Subtype.ext h)
    have hint : ∀ u : {s : ℕ | s.Prime ∧ IsSquare (s : K)}, IsIntegral ℚ (r u) :=
      fun u => Algebra.IsIntegral.isIntegral _
    have hmem : r t ∈ Algebra.adjoin ℚ {r s} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hint s).isAlgebraic]
      change r t ∈ f s
      rw [hst]; exact IntermediateField.mem_adjoin_simple_self ℚ (r t)
    obtain ⟨a, b, hab⟩ := mem_span_one_of_sq_eq (hsq s) hmem
    have key : algebraMap ℚ K ((t : ℕ) : ℚ) =
        algebraMap ℚ K (a ^ 2 + b ^ 2 * ((s : ℕ) : ℚ)) + algebraMap ℚ K (2 * a * b) * r s := by
      rw [← hsq t, hab]; simp only [map_add, map_mul, map_pow, map_ofNat]; rw [← hsq s]; ring
    have hs := s.2.1; have ht := t.2.1
    by_cases ha : a = 0
    · subst ha
      apply not_isSquare_mul_primes hs ht hne'
      refine ⟨b * (s : ℕ), ?_⟩
      have : ((t : ℕ) : ℚ) = b ^ 2 * ((s : ℕ) : ℚ) :=
        (algebraMap ℚ K).injective (by simpa only [map_add, map_mul, map_pow, map_zero, zero_mul,
          zero_add, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      push_cast; rw [this]; ring
    by_cases hb : b = 0
    · subst hb
      apply not_isSquare_prime_rat ht
      refine ⟨a, ?_⟩
      have : ((t : ℕ) : ℚ) = a ^ 2 :=
        (algebraMap ℚ K).injective (by simpa only [map_add, map_mul, map_pow, map_zero, zero_mul,
          add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using key)
      rw [this]; ring
    apply not_isSquare_prime_rat hs
    set q : ℚ := (((t : ℕ) : ℚ) - (a ^ 2 + b ^ 2 * ((s : ℕ) : ℚ))) / (2 * a * b)
    have hq : r s = algebraMap ℚ K q := by
      have h2 : (2 * a * b) ≠ 0 := by positivity
      simp only [q, map_div₀, map_sub]
      rw [key]; field_simp; ring
    refine ⟨q, (algebraMap ℚ K).injective ?_⟩
    rw [← hsq s, hq]; simp [sq]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

theorem exists_prime_mod_twelve_unramified_nonsquare (K : Type*) [Field K] [NumberField K]
    (n : ℕ) :
    ∃ s : ℕ, n < s ∧ s.Prime ∧ s % 12 = 5 ∧ ¬ (s : ℤ) ∣ discr K ∧
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(s : ℤ)}) ∧ ¬ IsSquare (s : K) := by
  obtain ⟨B, hB⟩ := (finite_primes_isSquare K).bddAbove
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max n (max B (discr K).natAbs)) (q := 12) (a := 5) (by norm_num) (by norm_num)
  have hndvd : ¬ (p : ℤ) ∣ discr K := by
    intro h
    have h' : p ∣ (discr K).natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h; simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) h'
    omega
  refine ⟨p, by omega, hp, hmod, hndvd, ?_, ?_⟩
  · exact (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).1 hndvd
  · intro hsq
    have := hB ⟨hp, hsq⟩
    omega

/-! ## 1–2. The field tower `K ⊂ K(√s) ⊂ K(√s, ζ₃)` -/

variable (K : Type*) [Field K]

noncomputable def sqrtPoly (s : ℕ) : K[X] := X ^ 2 - C (s : K)

theorem natDegree_sqrtPoly (s : ℕ) : (sqrtPoly K s).natDegree = 2 := by
  unfold sqrtPoly; compute_degree!

theorem sqrtPoly_monic (s : ℕ) : (sqrtPoly K s).Monic := by
  unfold sqrtPoly; monicity!

theorem sqrtPoly_irreducible {s : ℕ} (hs : ¬ IsSquare (s : K)) : Irreducible (sqrtPoly K s) := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_sqrtPoly])
    (by rw [natDegree_sqrtPoly]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => hs ⟨x, ?_⟩
  have := (mem_roots (sqrtPoly_monic K s).ne_zero).1 hx
  simp [sqrtPoly, sub_eq_zero] at this
  rw [← this, sq]

noncomputable def zetaPoly : K[X] := X ^ 2 + X + 1

theorem natDegree_zetaPoly : (zetaPoly K).natDegree = 2 := by
  unfold zetaPoly; compute_degree!

theorem zetaPoly_monic : (zetaPoly K).Monic := by
  unfold zetaPoly; monicity!

/-- No real embedding sends anything to a root of `X²+X+1`. -/
theorem not_isReal_of_zeta {L : Type*} [Field L] (φ : L →+* ℂ) (z : L)
    (hz : z ^ 2 + z + 1 = 0) : ¬ ComplexEmbedding.IsReal φ := by
  intro hφ
  have hc : (starRingEnd ℂ) (φ z) = φ z := by
    have := congrArg (fun ψ : L →+* ℂ => ψ z) ((ComplexEmbedding.isReal_iff).1 hφ)
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  have him : (φ z).im = 0 := Complex.conj_eq_iff_im.1 hc
  have h0 : φ z ^ 2 + φ z + 1 = 0 := by
    have := congrArg φ hz; simpa using this
  have hre := congrArg Complex.re h0
  simp [sq, him] at hre
  nlinarith [sq_nonneg ((φ z).re + 1/2)]

theorem zetaPoly_irreducible (L : Type*) [Field L] [NumberField L] [IsTotallyReal L] :
    Irreducible (zetaPoly L) := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_zetaPoly])
    (by rw [natDegree_zetaPoly]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have := (mem_roots (zetaPoly_monic L).ne_zero).1 hx
  have hz : x ^ 2 + x + 1 = 0 := by simpa [zetaPoly] using this
  obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
  exact not_isReal_of_zeta w.embedding x hz
    (InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal w))


section Tower

variable (s : ℕ) [hs : Fact (¬ IsSquare (s : K))]

instance fact_irreducible_sqrtPoly : Fact (Irreducible (sqrtPoly K s)) :=
  ⟨sqrtPoly_irreducible K hs.out⟩

/-- `K₁ = K(√s)`. -/
abbrev K₁ : Type _ := AdjoinRoot (sqrtPoly K s)

instance : Module.Finite K (K₁ K s) :=
  (AdjoinRoot.powerBasis (sqrtPoly_monic K s).ne_zero).finite

theorem finrank_K₁ : Module.finrank K (K₁ K s) = 2 := by
  rw [(AdjoinRoot.powerBasis (sqrtPoly_monic K s).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_sqrtPoly]

instance [NumberField K] : NumberField (K₁ K s) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (K₁ K s)).injective
  to_finiteDimensional := Module.Finite.trans K (K₁ K s)

/-- `√s ∈ K₁`. -/
noncomputable abbrev sqrtS₁ : K₁ K s := AdjoinRoot.root (sqrtPoly K s)

theorem sqrtS₁_sq : sqrtS₁ K s ^ 2 = (s : K₁ K s) := by
  have := AdjoinRoot.eval₂_root (sqrtPoly K s)
  rw [sqrtPoly, eval₂_sub, eval₂_X_pow, eval₂_C, map_natCast, sub_eq_zero] at this
  exact this

instance isTotallyReal_K₁ [NumberField K] [IsTotallyReal K] : IsTotallyReal (K₁ K s) where
  isReal w := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    set φ := w.embedding
    apply AdjoinRoot.ringHom_ext
    · have h := (ComplexEmbedding.isReal_iff).1
        (IsTotallyReal.complexEmbedding_isReal (φ.comp (AdjoinRoot.of (sqrtPoly K s))))
      ext x
      have := congrArg (fun ψ : K →+* ℂ => ψ x) h
      simpa [ComplexEmbedding.conjugate_coe_eq] using this
    · rw [ComplexEmbedding.conjugate_coe_eq]
      have h2 : φ (sqrtS₁ K s) ^ 2 = (s : ℂ) := by
        have := congrArg φ (sqrtS₁_sq K s); simpa using this
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp [sq] at hre him
      have hy : (φ (sqrtS₁ K s)).im = 0 := by
        set x := (φ (sqrtS₁ K s)).re
        set y := (φ (sqrtS₁ K s)).im
        by_contra hy
        have hx : x = 0 := by
          have : x * y = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right hy
        rw [hx] at hre
        have : y * y ≤ 0 := by nlinarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
        exact hy (by nlinarith [mul_self_nonneg y])
      exact Complex.conj_eq_iff_im.2 hy

instance fact_irreducible_zetaPoly [NumberField K] [IsTotallyReal K] : Fact (Irreducible (zetaPoly (K₁ K s))) :=
  ⟨zetaPoly_irreducible _⟩

variable [NumberField K] [IsTotallyReal K]

/-- `F = K(√s, ζ₃) = K₁(ζ₃)`. -/
abbrev FF : Type _ := AdjoinRoot (zetaPoly (K₁ K s))

instance : Module.Finite (K₁ K s) (FF K s) :=
  (AdjoinRoot.powerBasis (zetaPoly_monic (K₁ K s)).ne_zero).finite

theorem finrank_FF_K₁ : Module.finrank (K₁ K s) (FF K s) = 2 := by
  rw [(AdjoinRoot.powerBasis (zetaPoly_monic (K₁ K s)).ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_zetaPoly]

instance : IsScalarTower K (K₁ K s) (FF K s) := inferInstance

instance : Module.Finite K (FF K s) := Module.Finite.trans (K₁ K s) (FF K s)

theorem finrank_FF : Module.finrank K (FF K s) = 4 := by
  rw [← Module.finrank_mul_finrank K (K₁ K s) (FF K s), finrank_K₁, finrank_FF_K₁]

instance : NumberField (FF K s) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (FF K s)).injective
  to_finiteDimensional := Module.Finite.trans K (FF K s)


/-- `ζ₃ ∈ F`. -/
noncomputable abbrev zeta : FF K s := AdjoinRoot.root (zetaPoly (K₁ K s))

/-- `√s ∈ F`. -/
noncomputable abbrev sqrtS : FF K s := algebraMap (K₁ K s) (FF K s) (sqrtS₁ K s)

theorem zeta_eq : zeta K s ^ 2 + zeta K s + 1 = 0 := by
  have := AdjoinRoot.eval₂_root (zetaPoly (K₁ K s))
  rw [zetaPoly, eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at this
  exact this

theorem sqrtS_sq : sqrtS K s ^ 2 = (s : FF K s) := by
  rw [sqrtS, ← map_pow, sqrtS₁_sq, map_natCast]

theorem isComplex_FF (v : InfinitePlace (FF K s)) : v.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
  exact not_isReal_of_zeta v.embedding (zeta K s) (zeta_eq K s)

theorem not_isReal_FF (v : InfinitePlace (FF K s)) : ¬ v.IsReal :=
  InfinitePlace.not_isReal_iff_isComplex.2 (isComplex_FF K s v)

instance : IsTotallyComplex (FF K s) := ⟨isComplex_FF K s⟩

/-- The `K`-involution `√s ↦ -√s` of `K₁`. -/
noncomputable def tau : K₁ K s →ₐ[K] K₁ K s :=
  AdjoinRoot.liftAlgHom (sqrtPoly K s) (Algebra.ofId K (K₁ K s)) (-sqrtS₁ K s) (by
    have h := sqrtS₁_sq K s
    simp only [sqrtPoly, eval₂_sub, eval₂_X_pow, eval₂_natCast, neg_sq, h, map_natCast, sub_self])

@[simp] theorem tau_root : tau K s (sqrtS₁ K s) = -sqrtS₁ K s := by
  simp only [tau, AdjoinRoot.liftAlgHom_root]

theorem tau_tau : (tau K s).comp (tau K s) = AlgHom.id K (K₁ K s) := by
  apply AdjoinRoot.algHom_ext
  simp

noncomputable def tauEquiv : K₁ K s ≃ₐ[K] K₁ K s :=
  AlgEquiv.ofAlgHom (tau K s) (tau K s) (tau_tau K s) (tau_tau K s)

theorem assoc_zeta :
    Associated ((zetaPoly (K₁ K s)).map (tauEquiv K s : K₁ K s →+* K₁ K s)) (zetaPoly (K₁ K s)) := by
  simp [zetaPoly]

/-- The involution `σ` of `F` fixing `K(ζ₃)` and reversing `√s`. -/
noncomputable def sigma : FF K s ≃ₐ[K] FF K s :=
  AdjoinRoot.mapAlgEquiv (tauEquiv K s) (zetaPoly (K₁ K s)) (zetaPoly (K₁ K s)) (assoc_zeta K s)

theorem sigma_sqrtS : sigma K s (sqrtS K s) = -sqrtS K s := by
  simp [sigma, sqrtS, tauEquiv, AdjoinRoot.algebraMap_eq]

theorem sigma_zeta : sigma K s (zeta K s) = zeta K s := by
  rw [sigma, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]


theorem sigma_comp_sigma :
    (sigma K s).toAlgHom.comp (sigma K s).toAlgHom = AlgHom.id K (FF K s) := by
  apply AdjoinRoot.algHom_ext' (S := K)
  · apply AdjoinRoot.algHom_ext
    change sigma K s (sigma K s (sqrtS K s)) = sqrtS K s
    rw [sigma_sqrtS, map_neg, sigma_sqrtS, neg_neg]
  · change sigma K s (sigma K s (zeta K s)) = zeta K s
    exact (congrArg (sigma K s) (sigma_zeta K s)).trans (sigma_zeta K s)

theorem sigma_sigma (x : FF K s) : sigma K s (sigma K s x) = x :=
  congrArg (fun f : FF K s →ₐ[K] FF K s => f x) (sigma_comp_sigma K s)

theorem sqrtS_ne_zero : sqrtS K s ≠ 0 := by
  intro h
  have h2 := sqrtS_sq K s
  rw [h, zero_pow two_ne_zero, eq_comm, Nat.cast_eq_zero] at h2
  exact hs.out ⟨0, by simp [h2]⟩

theorem sigma_ne_refl : sigma K s ≠ AlgEquiv.refl := by
  intro h
  have := sigma_sqrtS K s
  rw [h] at this
  change sqrtS K s = -sqrtS K s at this
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at this
  exact sqrtS_ne_zero K s ((mul_eq_zero.1 this).resolve_left two_ne_zero)

theorem adjoin_sqrtS_zeta :
    Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s)) = ⊤ := by
  set A := Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s))
  have hbase : ∀ x : K₁ K s, algebraMap (K₁ K s) (FF K s) x ∈ A := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (aeval_mem_adjoin_singleton K _)
  rw [eq_top_iff]
  intro y _
  induction y using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (hbase _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)

end Tower

/-! ## 3. CRT single-place mark -/

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- CRT single-place mark in a Dedekind domain. -/
theorem exists_singlePlaceMark_dedekind {p N : ℕ} (hpN : Nat.Coprime p N)
    (hp0 : ((p : ℤ) : R) ≠ 0)
    (a : HeightOneSpectrum R) (ha : ((p : ℤ) : R) ∈ a.asIdeal) (u : R) :
    ∃ A₀ : R, a.intValuation A₀ = WithZero.exp (-1 : ℤ) ∧
      (∀ b : HeightOneSpectrum R, ((p : ℤ) : R) ∈ b.asIdeal → b ≠ a → b.intValuation A₀ = 1) ∧
      A₀ - u ∈ Ideal.span {(N : R)} := by
  classical
  let P := {b : HeightOneSpectrum R // ((p : ℤ) : R) ∈ b.asIdeal}
  have hfin : Finite P := by
    have := Ideal.finite_factors (I := Ideal.span {((p : ℤ) : R)})
      (by rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
    have h' : {b : HeightOneSpectrum R | ((p : ℤ) : R) ∈ b.asIdeal} =
        {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {((p : ℤ) : R)}} := by
      ext v; simp [Ideal.dvd_span_singleton]
    have hs : {b : HeightOneSpectrum R | ((p : ℤ) : R) ∈ b.asIdeal}.Finite := by
      rw [h']; exact this
    exact hs.to_subtype
  obtain ⟨π, hπ⟩ := a.intValuation_exists_uniformizer
  let I : Option P → Ideal R
    | none => Ideal.span {(N : R)}
    | some b => b.1.asIdeal ^ (if b.1 = a then 2 else 1)
  let tgt : Option P → R
    | none => u
    | some b => if b.1 = a then π else 1
  have hcopN : ∀ b : HeightOneSpectrum R, ((p : ℤ) : R) ∈ b.asIdeal →
      IsCoprime b.asIdeal (Ideal.span {(N : R)}) := by
    intro b hb
    have hc : IsCoprime ((p : ℤ) : R) ((N : ℤ) : R) :=
      (Nat.isCoprime_iff_coprime.2 hpN).map (Int.castRingHom R)
    obtain ⟨x, y, hxy⟩ := hc
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨x * ((p : ℤ) : R), b.asIdeal.mul_mem_left _ hb, y * ((N : ℤ) : R), ?_, ?_⟩
    · simpa using Ideal.mul_mem_left _ y (Ideal.mem_span_singleton_self (N : R))
    · exact hxy
  have hcop : Pairwise (IsCoprime on I) := by
    rintro (_ | b) (_ | b') hne
    · exact absurd rfl hne
    · exact ((hcopN b'.1 b'.2).pow_left).symm
    · exact (hcopN b.1 b.2).pow_left
    · have hne' : b.1 ≠ b'.1 := fun h => hne (congrArg some (Subtype.ext h))
      have : IsCoprime b.1.asIdeal b'.1.asIdeal :=
        Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne b.1.isMaximal b'.1.isMaximal
          fun h => hne' (HeightOneSpectrum.ext h))
      exact this.pow
  obtain ⟨A₀, hA₀⟩ := Ideal.pi_quotient_surjective hcop (fun i => Ideal.Quotient.mk (I i) (tgt i))
  have hmem : ∀ i, A₀ - tgt i ∈ I i := fun i => Ideal.Quotient.eq.1 (hA₀ i)
  refine ⟨A₀, ?_, ?_, ?_⟩
  · have h := hmem (some ⟨a, ha⟩)
    simp only [I, tgt, ↓reduceIte] at h
    have hle : a.intValuation (A₀ - π) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
      (a.intValuation_le_pow_iff_mem _ 2).2 h
    have hlt : a.intValuation (A₀ - π) < a.intValuation π := by
      rw [hπ]; refine lt_of_le_of_lt hle ?_
      rw [WithZero.exp_lt_exp]; norm_num
    have := Valuation.map_add_eq_of_lt_left a.intValuation hlt
    rw [add_sub_cancel] at this
    rw [this, hπ]
  · intro b hb hba
    have h := hmem (some ⟨b, hb⟩)
    simp only [I, tgt, hba, ↓reduceIte, pow_one] at h
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hA
    exact b.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using b.asIdeal.sub_mem hA h))
  · exact hmem none

/-- The single-place mark `(1,0,…,0)` above `p`, with `A₀ ≡ u (mod N)`, in `𝓞 F`,
stated with the field valuations used by `SinglePlaceMark`. -/
theorem exists_singlePlaceMark {F : Type*} [Field F] [NumberField F] {p N : ℕ} (hp : p.Prime)
    (hpN : Nat.Coprime p N) (a : HeightOneSpectrum (𝓞 F))
    (ha : ((p : ℤ) : 𝓞 F) ∈ a.asIdeal) (u : 𝓞 F) :
    ∃ A₀ : 𝓞 F,
      a.valuation F (algebraMap (𝓞 F) F A₀) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
      (∀ b : HeightOneSpectrum (𝓞 F), ((p : ℤ) : 𝓞 F) ∈ b.asIdeal → b ≠ a →
        b.valuation F (algebraMap (𝓞 F) F A₀) = 1) ∧
      A₀ - u ∈ Ideal.span {(N : 𝓞 F)} := by
  have hp0 : ((p : ℤ) : 𝓞 F) ≠ 0 := by
    rw [Int.cast_natCast]; exact_mod_cast hp.ne_zero
  obtain ⟨A₀, h1, h2, h3⟩ := exists_singlePlaceMark_dedekind hpN hp0 a ha u
  refine ⟨A₀, ?_, fun b hb hba => ?_, h3⟩
  · rw [HeightOneSpectrum.valuation_of_algebraMap, h1]; rfl
  · rw [HeightOneSpectrum.valuation_of_algebraMap, h2 b hb hba]

/-- The paper's normalization: `A₀ ≡ 1 (mod 6)` when `p ∤ 6`. -/
theorem exists_singlePlaceMark_mod_six {F : Type*} [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) (hp6 : Nat.Coprime p 6) (a : HeightOneSpectrum (𝓞 F))
    (ha : ((p : ℤ) : 𝓞 F) ∈ a.asIdeal) :
    ∃ A₀ : 𝓞 F,
      a.valuation F (algebraMap (𝓞 F) F A₀) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
      (∀ b : HeightOneSpectrum (𝓞 F), ((p : ℤ) : 𝓞 F) ∈ b.asIdeal → b ≠ a →
        b.valuation F (algebraMap (𝓞 F) F A₀) = 1) ∧
      A₀ - 1 ∈ Ideal.span {(6 : 𝓞 F)} := by
  simpa using exists_singlePlaceMark hp hp6 a ha 1

/-! ## Packaged §2.1 statement for an arbitrary totally real `K` -/

/-- **§2.1, packaged.** For every totally real number field `K` there is a prime
`s ≡ 5 (mod 12)`, unramified in `K`, such that `F = K(√s, ζ₃)` (built as the tower
`FF K s`) is a totally complex number field of degree `4` over `K`, generated by `√s, ζ₃`,
carrying the involution `σ`. -/
theorem exists_fieldSetup (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ (s : ℕ) (hs : ¬ IsSquare (s : K)), s.Prime ∧ s % 12 = 5 ∧ ¬ (s : ℤ) ∣ discr K ∧
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(s : ℤ)}) ∧
      letI : Fact (¬ IsSquare (s : K)) := ⟨hs⟩
      (Module.finrank K (K₁ K s) = 2 ∧ IsTotallyReal (K₁ K s) ∧
        Module.finrank K (FF K s) = 4 ∧
        (∀ v : InfinitePlace (FF K s), v.IsComplex) ∧
        sqrtS K s ^ 2 = (s : FF K s) ∧ zeta K s ^ 2 + zeta K s + 1 = 0 ∧
        Algebra.adjoin K ({sqrtS K s, zeta K s} : Set (FF K s)) = ⊤ ∧
        sigma K s ≠ AlgEquiv.refl ∧ (∀ x, sigma K s (sigma K s x) = x) ∧
        sigma K s (sqrtS K s) = -sqrtS K s ∧ sigma K s (zeta K s) = zeta K s) := by
  obtain ⟨s, -, hp, hmod, hdisc, hunr, hs⟩ := exists_prime_mod_twelve_unramified_nonsquare K 0
  let _ : Fact (¬ IsSquare (s : K)) := ⟨hs⟩
  exact ⟨s, hs, hp, hmod, hdisc, hunr, finrank_K₁ K s, inferInstance, finrank_FF K s,
    isComplex_FF K s, sqrtS_sq K s, zeta_eq K s, adjoin_sqrtS_zeta K s, sigma_ne_refl K s,
    sigma_sigma K s, sigma_sqrtS K s, sigma_zeta K s⟩

/-- Ideal-level distinctness: residues `t` and `-t` mod an odd prime `p ∤ t` on positive
norms force `(m) ≠ (n)` (positivity of norms is the totally-complex input of Step 1). -/
theorem span_ne_of_norm_residue {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (hodd : p ≠ 2) {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) {m n : 𝓞 F}
    (hm : Algebra.norm ℤ m ≡ t [ZMOD p]) (hn : Algebra.norm ℤ n ≡ -t [ZMOD p])
    (hmpos : 0 < Algebra.norm ℤ m) (hnpos : 0 < Algebra.norm ℤ n) :
    Ideal.span {m} ≠ Ideal.span {n} := by
  intro h
  have h' := congrArg Ideal.absNorm h
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at h'
  apply norms_distinct_of_residue_neq hp hodd ht hm hn
  omega

end TotallyRealH10.Sec2_FieldSetupGenuine

#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.exists_prime_mod_twelve_unramified_nonsquare
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.exists_fieldSetup
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.isTotallyReal_K₁
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.zetaPoly_irreducible
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.finrank_FF
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.isComplex_FF
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.sigma_sigma
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.adjoin_sqrtS_zeta
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.exists_singlePlaceMark
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.exists_singlePlaceMark_mod_six
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.norms_distinct_of_residue_neq
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.span_ne_of_norm_residue
#print axioms TotallyRealH10.Sec2_FieldSetupGenuine.card_nontrivialEverywhere
