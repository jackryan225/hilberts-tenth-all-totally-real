import TotallyRealH10.External
import TotallyRealH10.Sec2_FieldSetupGenuine
import TotallyRealH10.Sec2_SelmerLinearAlgebra
import TotallyRealH10.Sec2_CyclotomicDescent
import TotallyRealH10.Sec3_MarkedDetection
import TotallyRealH10.Sec7_NativeIntegerExample

set_option autoImplicit false

/-!
# Wave 3: Theorem 2.3 (marked rank-one carrier) and Proposition 3.1 on genuine number fields

For an arbitrary totally real number field `K` (`[NumberField K] [IsTotallyReal K]`) and the
genuine field `F = FF K s = K(√s, ζ₃)` of `Sec2_FieldSetupGenuine`, with hypotheses only from
`External.ExternalInputs`, zero `sorry` and zero custom axioms:

* **Step 1** (`step1_of_prime`, `theorem_2_3_step1`), unconditional: `N(x) > 0` in a totally
  complex field (`norm_pos_of_isTotallyComplex`), `N(x) ≡ N(u) (mod C)` (`norm_modEq_of_dvd_sub`),
  the CRT single-place mark `ρ`, `C = 54 p_* |N ρ|`, ABHS Prop. 3.1 with `β = C³ρ`, the terminal
  triple with pairwise distinct prime ideals `(m₁), (n₁), (l₁)`, `B = ρ m₁ n₁ l₁` with
  `SinglePlaceMark`, the `TerminalPrimeTriple` record and `P_* ≠ O`.
* **Step 2** (`step2_rank_two`): the Kummer descent map `E_B(F)/φE_B(F) ↪ F^×/F^{×3}` is built
  from `ThreeIsogenyKummerMap`, the terminal valuation vectors `(1,1)`, `(1,2)` are computed,
  Mordell–Weil is imported, and `finrank ℤ E_B(F) = 2` follows from the single residual
  `SelmerUpperBound` (the local-tame Kummer / duality / reciprocity calculation `dim S(B) ≤ 2`).
* **Proposition 3.1** (`prop_3_1`): independence of the `m/2` conjugate twist classes
  (representatives constructed here), `|C| = 2^{m/2}` and Chebotarev give positive relative
  density, under the residual split-fibre input at `p_*` and `KummerChebotarevData`.
-/

namespace TotallyRealH10.Wave3_CarrierAndFrobenius

open NumberField IsDedekindDomain

/-- Products over a finite set closed under a fixed-point-free involution
compatible with complex conjugation are nonnegative reals. -/
theorem prod_conj_invol_nonneg {E : Type*} [DecidableEq E] (c : E → E)
    (hc : ∀ σ, c (c σ) = σ) (hfix : ∀ σ, c σ ≠ σ) (f : E → ℂ)
    (hf : ∀ σ, f (c σ) = (starRingEnd ℂ) (f σ)) :
    ∀ s : Finset E, (∀ σ ∈ s, c σ ∈ s) → ∃ r : ℝ, 0 ≤ r ∧ ∏ σ ∈ s, f σ = r := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
    · exact ⟨1, zero_le_one, by simp⟩
    · set t := (s.erase σ).erase (c σ) with ht
      have hcσ : c σ ∈ s.erase σ := Finset.mem_erase.2 ⟨hfix σ, hs σ hσ⟩
      have htsub : t ⊂ s := by
        refine (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hσ)
      have htc : ∀ τ ∈ t, c τ ∈ t := by
        intro τ hτ
        simp only [ht, Finset.mem_erase] at hτ ⊢
        refine ⟨fun h => hτ.2.1 (by rw [← hc τ, h, hc]), fun h => hτ.1 (by rw [← hc τ, h]),
          hs _ hτ.2.2⟩
      obtain ⟨r, hr, hprod⟩ := ih t htsub htc
      refine ⟨Complex.normSq (f σ) * r, mul_nonneg (Complex.normSq_nonneg _) hr, ?_⟩
      rw [← Finset.mul_prod_erase s f hσ, ← Finset.mul_prod_erase _ f hcσ, ← ht, hprod, hf,
        ← mul_assoc, Complex.mul_conj]
      push_cast; ring

/-- **Positivity of norms in a totally complex number field.** -/
theorem norm_pos_of_isTotallyComplex {F : Type*} [Field F] [NumberField F]
    [IsTotallyComplex F] {x : 𝓞 F} (hx : x ≠ 0) : 0 < Algebra.norm ℤ x := by
  classical
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  let c : (F →ₐ[ℚ] ℂ) → (F →ₐ[ℚ] ℂ) := fun σ =>
    ((starRingEnd ℂ).comp (σ : F →+* ℂ)).toRatAlgHom
  have hc : ∀ σ, c (c σ) = σ := fun σ => by ext y; simp [c]
  have hfix : ∀ σ, c σ ≠ σ := by
    intro σ h
    have hreal : ComplexEmbedding.IsReal (σ : F →+* ℂ) := by
      rw [ComplexEmbedding.isReal_iff]
      ext y
      have := congrArg (fun τ : F →ₐ[ℚ] ℂ => τ y) h
      simpa [c, ComplexEmbedding.conjugate_coe_eq] using this
    have hw := IsTotallyComplex.isComplex (InfinitePlace.mk (σ : F →+* ℂ))
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff] at hw
    exact hw hreal
  obtain ⟨r, hr, hprod⟩ := prod_conj_invol_nonneg c hc hfix (fun σ => σ (x : F))
    (fun σ => by simp [c]) Finset.univ (fun _ _ => Finset.mem_univ _)
  have hN := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  rw [hprod] at hN
  have hNr : ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) = r := by
    have := congrArg Complex.re hN
    simpa using this
  have hne : Algebra.norm ℚ (x : F) ≠ 0 := (Algebra.norm_ne_zero_iff).2 hxF
  have hpos : (0 : ℝ) < (Algebra.norm ℚ (x : F) : ℚ) := by
    rcases hr.lt_or_eq with h | h
    · rwa [hNr]
    · exfalso; apply hne; exact_mod_cast hNr.trans h.symm
  rw [← Algebra.coe_norm_int] at hpos
  exact_mod_cast hpos

/-- **Norm congruence.** If `C ∣ x - u` in `𝓞 F`, then `N(x) ≡ N(u) (mod C)`. -/
theorem norm_modEq_of_dvd_sub {F : Type*} [Field F] [NumberField F] (C : ℕ) {x u : 𝓞 F}
    (h : (C : 𝓞 F) ∣ x - u) : Algebra.norm ℤ x ≡ Algebra.norm ℤ u [ZMOD C] := by
  classical
  let b := RingOfIntegers.basis F
  let φ : 𝓞 F →+* Matrix _ _ (ZMod C) :=
    ((Int.castRingHom (ZMod C)).mapMatrix).comp (Algebra.leftMulMatrix b).toRingHom
  have hC : φ (C : 𝓞 F) = 0 := by rw [map_natCast]; simp
  obtain ⟨y, hy⟩ := h
  have hxu : φ x = φ u := by
    have : x = u + C * y := by rw [← hy]; ring
    rw [this, map_add, map_mul, hC, zero_mul, add_zero]
  rw [← ZMod.intCast_eq_intCast_iff, Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b]
  have := congrArg Matrix.det hxu
  simp only [φ, RingHom.comp_apply] at this
  rw [← RingHom.map_det, ← RingHom.map_det] at this
  simpa using this


/-- A element congruent modulo `C` to a unit modulo `C` avoids every proper ideal
containing `C`. -/
theorem not_mem_of_unit_residue {R : Type*} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {C x u : R}
    (hC : C ∈ P) (hxu : C ∣ x - u) (hu : IsCoprime u C) : x ∉ P := by
  intro hx
  obtain ⟨y, hy⟩ := hxu
  have huP : u ∈ P := by
    have : u = x - C * y := by rw [← hy]; ring
    rw [this]; exact P.sub_mem hx (P.mul_mem_right _ hC)
  obtain ⟨a, b, hab⟩ := hu
  exact hP ((Ideal.eq_top_iff_one _).2 (hab ▸ P.add_mem (P.mul_mem_left _ huP) (P.mul_mem_left _ hC)))

/-- **Choice of the residue `k`.** For a prime `p ∣ C` with `0 < n < p - 1` there is `k`
prime to `C` with `k^n ≢ 1 (mod C)`: lift a primitive root modulo `p` by CRT. -/
theorem exists_residue_not_pow_one {p C n : ℕ} (hp : p.Prime) (hC : 0 < C) (hpC : p ∣ C)
    (hn : 0 < n) (hnp : n + 1 < p) :
    ∃ k : ℕ, Nat.Coprime k C ∧ ¬ ((k : ℤ) ^ n ≡ 1 [ZMOD C]) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, M, hM, hCM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hC.ne' p hp.ne_one
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hgn : g ^ n ≠ 1 := pow_ne_one_of_lt_orderOf hn.ne' (by omega)
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).2 hM
  let k := Nat.chineseRemainder hcop (g : ZMod p).val 1
  have hk1 : k ≡ (g : ZMod p).val [MOD p] := (Nat.chineseRemainder hcop _ _).2.1
  have hk2 : k ≡ 1 [MOD M] := (Nat.chineseRemainder hcop _ _).2.2
  have hkg : (k : ZMod p) = (g : ZMod p) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk1, ZMod.natCast_zmod_val]
  refine ⟨k, ?_, ?_⟩
  · rw [hCM]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      rw [hkg] at this
      exact g.ne_zero this
    · have := hk2.gcd_eq
      simpa [Nat.Coprime] using this
  · intro h
    have h' : (k : ℤ) ^ n ≡ 1 [ZMOD p] := h.of_dvd (by exact_mod_cast hpC)
    have h'' := (ZMod.intCast_eq_intCast_iff _ _ _).2 h'
    push_cast at h''
    rw [hkg] at h''
    exact hgn (Units.ext (by simpa using h''))


/-- A principal ideal of prime absolute norm is a maximal ideal. -/
theorem span_isMaximal_of_prime_norm {F : Type*} [Field F] [NumberField F] {x : 𝓞 F}
    (hx : (Ideal.absNorm (Ideal.span {x})).Prime) : (Ideal.span {x}).IsMaximal := by
  have hP : (Ideal.span {x}).IsPrime := Ideal.isPrime_of_irreducible_absNorm hx
  refine hP.isMaximal ?_
  intro h
  rw [h, Ideal.absNorm_bot] at hx
  exact Nat.not_prime_zero hx

/-- The output of Theorem 2.3, Step 1: the terminal prime triple of §2.4. -/
structure TerminalTripleSpec {F : Type*} [Field F] [NumberField F] (pStar C k : ℕ) (ρ : 𝓞 F)
    (m₁ n₁ l₁ : 𝓞 F) : Prop where
  linear : n₁ + l₁ = (C : 𝓞 F) ^ 3 * ρ * m₁
  prime_m : (Ideal.absNorm (Ideal.span {m₁})).Prime
  prime_n : (Ideal.absNorm (Ideal.span {n₁})).Prime
  prime_l : (Ideal.absNorm (Ideal.span {l₁})).Prime
  res_m : (C : 𝓞 F) ∣ m₁ - k
  res_n : (C : 𝓞 F) ∣ n₁ - 1
  res_l : (C : 𝓞 F) ∣ l₁ - (-1)
  ne_mn : Ideal.span {m₁} ≠ Ideal.span {n₁}
  ne_ml : Ideal.span {m₁} ≠ Ideal.span {l₁}
  ne_nl : Ideal.span {n₁} ≠ Ideal.span {l₁}
  unit_above_pStar : ∀ b : HeightOneSpectrum (𝓞 F), ((pStar : ℤ) : 𝓞 F) ∈ b.asIdeal →
    m₁ ∉ b.asIdeal ∧ n₁ ∉ b.asIdeal ∧ l₁ ∉ b.asIdeal
  rho_unit : ρ ∉ Ideal.span {m₁} ∧ ρ ∉ Ideal.span {n₁} ∧ ρ ∉ Ideal.span {l₁}

/-- **Theorem 2.3, Step 1 (terminal prime triple)** over any totally complex number field,
from ABHS Proposition 3.1 with `I = 𝓞_F`, `β = C³ρ` and residues `(p₁,p₂,p₃) ≡ (-1, k, -1)`.
The three principal ideals are prime (rational-prime norm) and pairwise distinct. -/
theorem terminalTriple_of_abhs (habhs : External.ABHS_Proposition_3_1)
    {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    {pStar C k : ℕ} (ρ : 𝓞 F) (hρ : ρ ≠ 0) (hC : 0 < C) (h2C : 2 ∣ C) (hpC : pStar ∣ C)
    (hNρ : (Algebra.norm ℤ ρ).natAbs ∣ C) (hk : Nat.Coprime k C)
    (hkn : ¬ ((k : ℤ) ^ Module.finrank ℚ F ≡ 1 [ZMOD C])) :
    ∃ m₁ n₁ l₁ : 𝓞 F, TerminalTripleSpec pStar C k ρ m₁ n₁ l₁ := by
  classical
  set β : 𝓞 F := (C : 𝓞 F) ^ 3 * ρ with hβdef
  have hC0 : (C : 𝓞 F) ≠ 0 := by exact_mod_cast hC.ne'
  have hβ : β ≠ 0 := mul_ne_zero (pow_ne_zero _ hC0) hρ
  have h2β : (2 : 𝓞 F) ∣ β := by
    obtain ⟨c, hc⟩ := h2C
    exact Dvd.dvd.mul_right (Dvd.dvd.pow (⟨(c : 𝓞 F), by rw [hc]; push_cast; ring⟩) (by norm_num)) _
  have hkC : IsCoprime (k : 𝓞 F) (C : 𝓞 F) := by
    have := (Nat.isCoprime_iff_coprime.2 hk).map (Int.castRingHom (𝓞 F))
    simpa using this
  have hm1C : IsCoprime (-1 : 𝓞 F) (C : 𝓞 F) := isCoprime_one_left.neg_left
  have h1C : IsCoprime (1 : 𝓞 F) (C : 𝓞 F) := isCoprime_one_left
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum, c₁, c₂, c₃⟩ :=
    External.abhs_unit_ideal habhs F C β (-1) k (-1) hC hβ h2β hm1C hkC hm1C
      ⟨(C : 𝓞 F) ^ 2 * ρ * k, by rw [hβdef]; ring⟩
  -- `(m₁, n₁, l₁) = (p₂, -p₁, p₃)`
  refine ⟨p₂, -p₁, p₃, ?_⟩
  have hspan_neg : Ideal.span {-p₁} = Ideal.span {p₁} := Ideal.span_singleton_neg p₁
  have resn : (C : 𝓞 F) ∣ -p₁ - 1 := by
    have : -p₁ - 1 = -(p₁ - -1) := by ring
    rw [this]; exact c₁.neg_right
  have hlin : -p₁ + p₃ = (C : 𝓞 F) ^ 3 * ρ * p₂ := by rw [← hsum, hβdef]; ring
  have hpm := hp₂
  have hpn : (Ideal.absNorm (Ideal.span {-p₁})).Prime := by rwa [hspan_neg]
  have hpl := hp₃
  have hMm := span_isMaximal_of_prime_norm hpm
  have hMn := span_isMaximal_of_prime_norm hpn
  have hMl := span_isMaximal_of_prime_norm hpl
  -- `C` lies in none of the three prime ideals
  have hCm : (C : 𝓞 F) ∉ Ideal.span {p₂} := fun h =>
    not_mem_of_unit_residue hMm.ne_top h c₂ hkC (Ideal.mem_span_singleton_self _)
  have hCn : (C : 𝓞 F) ∉ Ideal.span {-p₁} := fun h =>
    not_mem_of_unit_residue hMn.ne_top h resn h1C (Ideal.mem_span_singleton_self _)
  -- nonzero elements and positive norms
  have hne0 : ∀ x : 𝓞 F, (Ideal.absNorm (Ideal.span {x})).Prime → x ≠ 0 := by
    rintro x hx rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hx
    exact Nat.not_prime_zero hx
  have hmn : Ideal.span {p₂} ≠ Ideal.span {-p₁} := by
    intro h
    have h' := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton] at h'
    have hposm := norm_pos_of_isTotallyComplex (hne0 _ hpm)
    have hposn := norm_pos_of_isTotallyComplex (hne0 _ hpn)
    have heq : Algebra.norm ℤ p₂ = Algebra.norm ℤ (-p₁) := by omega
    have hm := norm_modEq_of_dvd_sub C c₂
    have hn := norm_modEq_of_dvd_sub C resn
    have hk' : Algebra.norm ℤ (k : 𝓞 F) = (k : ℤ) ^ Module.finrank ℚ F := by
      rw [show (k : 𝓞 F) = algebraMap ℤ (𝓞 F) (k : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank]
    rw [hk'] at hm
    rw [map_one] at hn
    exact hkn ((hm.symm.trans (heq ▸ Int.ModEq.refl _)).trans hn)
  -- membership of `C` from membership of `ρ`
  have hρC : ∀ P : Ideal (𝓞 F), ρ ∈ P → (C : 𝓞 F) ∈ P := by
    intro P hP
    have h1 : ((Ideal.absNorm (Ideal.span {ρ}) : ℕ) : 𝓞 F) ∈ P :=
      (Ideal.span_singleton_le_iff_mem _).2 hP (Ideal.absNorm_mem _)
    rw [Ideal.absNorm_span_singleton] at h1
    obtain ⟨c, hc⟩ := hNρ
    rw [hc]; push_cast; exact P.mul_mem_right _ h1
  have hCl : (C : 𝓞 F) ∉ Ideal.span {p₃} := fun h =>
    not_mem_of_unit_residue hMl.ne_top h c₃ hm1C (Ideal.mem_span_singleton_self _)
  refine ⟨by linear_combination hlin, hpm, hpn, hpl, c₂, resn, c₃, hmn, ?_, ?_, ?_,
    ⟨fun h => hCm (hρC _ h), fun h => hCn (hρC _ h), fun h => hCl (hρC _ h)⟩⟩
  · -- `(m₁) ≠ (l₁)`
    intro h
    apply hmn
    have hl : p₃ ∈ Ideal.span {p₂} := h ▸ Ideal.mem_span_singleton_self _
    have hn : -p₁ ∈ Ideal.span {p₂} := by
      have : -p₁ = (C : 𝓞 F) ^ 3 * ρ * p₂ - p₃ := by linear_combination hlin
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) hl
    exact (hMn.eq_of_le hMm.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hn)).symm
  · -- `(n₁) ≠ (l₁)`
    intro h
    have hl : p₃ ∈ Ideal.span {-p₁} := h ▸ Ideal.mem_span_singleton_self _
    have hprod : (C : 𝓞 F) ^ 3 * ρ * p₂ ∈ Ideal.span {-p₁} := by
      rw [← hlin]; exact Ideal.add_mem _ (Ideal.mem_span_singleton_self _) hl
    rcases hMn.isPrime.mem_or_mem hprod with h1 | h1
    · rcases hMn.isPrime.mem_or_mem h1 with h2 | h2
      · exact hCn (hMn.isPrime.mem_of_pow_mem _ h2)
      · exact hCn (hρC _ h2)
    · exact hmn (hMm.eq_of_le hMn.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h1))
  · -- units above `p_*`
    intro b hb
    have hCb : (C : 𝓞 F) ∈ b.asIdeal := by
      obtain ⟨c, hc⟩ := hpC
      rw [hc]; push_cast
      exact b.asIdeal.mul_mem_right _ (by simpa using hb)
    have hbtop := b.isPrime.ne_top
    exact ⟨not_mem_of_unit_residue hbtop hCb c₂ hkC, not_mem_of_unit_residue hbtop hCb resn h1C,
      not_mem_of_unit_residue hbtop hCb c₃ hm1C⟩


/-! ## The genuine records -/

section Records

open Classical in
/-- The `TotallyRealField` record of a genuine totally real number field `K`: Mathlib's finite
places, ideal norms, normalized valuations, Weil height and odd-contact norm. -/
noncomputable def ofNumberField (K : Type) [Field K] [NumberField K] : TotallyRealField where
  carrier := K
  deg := Module.finrank ℚ K
  deg_pos := Module.finrank_pos
  hasSqrtThree := decide (∃ r : K, r ^ 2 = 3)
  height := genuineWeilHeight K
  height_nonneg x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  Place := HeightOneSpectrum (𝓞 K)
  normPlace w := Ideal.absNorm w.asIdeal
  normPlace_ge_two w := by
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  val w x := if hx : x = 0 then 0 else
    -(Multiplicative.toAdd (WithZero.unzero ((w.valuation K).ne_zero_iff.mpr hx)))
  ratPrime w := (Ideal.absNorm w.asIdeal).minFac
  ratPrime_prime w := Nat.minFac_prime (fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h))
  oddContactNorm S y := genuineOddContactNorm K S y
  oddContactNorm_ge_one S y := by
    unfold genuineOddContactNorm
    split_ifs
    · rfl
    · apply one_le_finprod
      intro w
      dsimp only
      split_ifs
      · have hn : 0 < Ideal.absNorm w.asIdeal :=
          Nat.pos_of_ne_zero (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact_mod_cast hn
      · rfl

open Sec2_FieldSetupGenuine

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ) [Fact (¬ IsSquare (s : K))]

/-- The marked condition on an element `B` of `F`, written directly on `𝓞 F`. -/
def MarkAt {F : Type} [Field F] [NumberField F] (pStar : ℕ) (B : F) : Prop :=
  ∃ a : HeightOneSpectrum (𝓞 F), ((pStar : ℤ) : 𝓞 F) ∈ a.asIdeal ∧
    a.valuation F B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ∧
    ∀ a' : HeightOneSpectrum (𝓞 F), ((pStar : ℤ) : 𝓞 F) ∈ a'.asIdeal → a' ≠ a →
      a'.valuation F B = 1

/-- The marked carrier `E_B` over the genuine field `F = FF K s = K(√s, ζ₃)`. The CM rank and
torsion labels are the values claimed by Theorem 2.3; nothing below uses them. -/
noncomputable abbrev carrierOf (B : FF K s) (hB : B ≠ 0) (pStar : ℕ) (hp : pStar.Prime) :
    MarkedCarrier (ofNumberField K) where
  F := FF K s
  algKF := inferInstanceAs (Algebra K (FF K s))
  B := B
  B_ne_zero := hB
  pStar := pStar
  pStar_prime := hp
  sqrtS := sqrtS K s
  zeta := zeta K s
  sigma := by exact sigma K s
  rRank := 1
  torsOrder := 3
  hasSinglePlaceMark := MarkAt pStar B
  isDetectingPrime p := DetectsCubicTwist (FF K s) (sigma K s B / B) p
  canHeight r := (r.1 : ℝ) ^ 2 - (r.1 : ℝ) * (r.2 : ℝ) + (r.2 : ℝ) ^ 2
  canHeight_nonneg r := by
    nlinarith [sq_nonneg ((r.1 : ℝ) - (r.2 : ℝ)), sq_nonneg (r.1 : ℝ), sq_nonneg (r.2 : ℝ)]
  canHeight_quad := ⟨1, one_pos, fun a b => by ring⟩

instance (B : FF K s) (hB : B ≠ 0) (pStar : ℕ) (hp : pStar.Prime) :
    NumberField (carrierOf K s B hB pStar hp).F :=
  inferInstanceAs (NumberField (FF K s))

theorem singlePlaceMark_carrierOf (B : FF K s) (hB : B ≠ 0) (pStar : ℕ) (hp : pStar.Prime)
    (h : MarkAt pStar B) : SinglePlaceMark (carrierOf K s B hB pStar hp) := h

end Records

/-! ## Theorem 2.3, Step 1 assembled on `F = K(√s, ζ₃)` -/

section Step1

open Sec2_FieldSetupGenuine Sec2_MarkedCurvePoints

/-- Every rational prime has a finite place above it. -/
theorem exists_place_above {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) :
    ∃ a : HeightOneSpectrum (𝓞 F), ((p : ℤ) : 𝓞 F) ∈ a.asIdeal := by
  have hne : Ideal.span {((p : ℤ) : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h' := congrArg Ideal.absNorm h
    rw [Int.cast_natCast, Ideal.absNorm_span_natCast, Ideal.absNorm_top] at h'
    have hpos : 0 < Module.finrank ℤ (𝓞 F) := by
      rw [RingOfIntegers.rank]; exact Module.finrank_pos
    rcases Nat.pow_eq_one.mp h' with h1 | h1
    · exact hp.one_lt.ne' h1
    · omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem : ((p : ℤ) : 𝓞 F) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hbot : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Int.cast_natCast] at hmem
    exact hp.ne_zero (by exact_mod_cast hmem)
  exact ⟨⟨M, hM.isPrime, hbot⟩, hmem⟩

theorem valuation_eq_one_of_not_mem {F : Type} [Field F] [NumberField F]
    (b : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ∉ b.asIdeal) :
    b.valuation F (x : F) = 1 := by
  rw [show (x : F) = algebraMap (𝓞 F) F x from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact hx

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ) [Fact (¬ IsSquare (s : K))]

/-- The conclusion of Theorem 2.3, Step 1 for a prime `p_*`: `ρ`, the terminal prime triple,
the marked constant `B = ρ m₁ n₁ l₁`, the single-place mark, the `TerminalPrimeTriple` record
of the marked carrier and the nonzero explicit point `P_*`. -/
def Step1Output (pStar : ℕ) (hp : pStar.Prime) : Prop :=
  ∃ (ρ : 𝓞 (FF K s)) (C k : ℕ) (m₁ n₁ l₁ : 𝓞 (FF K s)),
    ρ ≠ 0 ∧ C = 54 * pStar * (Algebra.norm ℤ ρ).natAbs ∧ ρ - 1 ∈ Ideal.span {(6 : 𝓞 (FF K s))} ∧
    MarkAt pStar ((ρ : 𝓞 (FF K s)) : FF K s) ∧
    TerminalTripleSpec pStar C k ρ m₁ n₁ l₁ ∧
    ∃ hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0,
      SinglePlaceMark (carrierOf K s _ hB pStar hp) ∧
      ∃ T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp),
        T.C = C ∧ T.rho = (ρ : FF K s) ∧ T.m1 = (m₁ : FF K s) ∧ T.n1 = (n₁ : FF K s) ∧
        T.l1 = (l₁ : FF K s) ∧ terminalPoint T ≠ 0

/-- **Theorem 2.3, Step 1.** For every prime `p_* > [F:ℚ] + 1`, ABHS Proposition 3.1 gives the
terminal prime triple, the marked constant `B` with the single-place mark at `p_*`, and the
point `P_* ∈ E_B(F)`. -/
theorem step1_of_prime (habhs : External.ABHS_Proposition_3_1) (pStar : ℕ) (hp : pStar.Prime)
    (hbig : Module.finrank ℚ (FF K s) + 1 < pStar) : Step1Output K s pStar hp := by
  classical
  have hn : 0 < Module.finrank ℚ (FF K s) := Module.finrank_pos
  have hp6 : Nat.Coprime pStar 6 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have h4 : Module.finrank ℚ (FF K s) = 4 * Module.finrank ℚ K := by
      rw [← Module.finrank_mul_finrank ℚ K (FF K s), finrank_FF, mul_comm]
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    have h6 : pStar ≠ 6 := by rintro rfl; norm_num at hp
    omega
  obtain ⟨a, ha⟩ := exists_place_above (F := (FF K s)) hp
  obtain ⟨ρ, hρa, hρb, hρ6⟩ := exists_singlePlaceMark_mod_six hp hp6 a ha
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    simp at hρa
  set C := 54 * pStar * (Algebra.norm ℤ ρ).natAbs with hCdef
  have hNpos := norm_pos_of_isTotallyComplex hρ0
  have hC : 0 < C := by
    have : 0 < (Algebra.norm ℤ ρ).natAbs := Int.natAbs_pos.2 hNpos.ne'
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) this
  have h2C : 2 ∣ C := ⟨27 * pStar * (Algebra.norm ℤ ρ).natAbs, by rw [hCdef]; ring⟩
  have hpC : pStar ∣ C := ⟨54 * (Algebra.norm ℤ ρ).natAbs, by rw [hCdef]; ring⟩
  have hNC : (Algebra.norm ℤ ρ).natAbs ∣ C := ⟨54 * pStar, by rw [hCdef]; ring⟩
  obtain ⟨k, hk, hkn⟩ := exists_residue_not_pow_one hp hC hpC hn hbig
  obtain ⟨m₁, n₁, l₁, hT⟩ := terminalTriple_of_abhs habhs ρ hρ0 hC h2C hpC hNC hk hkn
  have hne0 : ∀ x : 𝓞 (FF K s), (Ideal.absNorm (Ideal.span {x})).Prime → x ≠ 0 := by
    rintro x hx rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hx
    exact Nat.not_prime_zero hx
  have hm0 := hne0 _ hT.prime_m
  have hn0 := hne0 _ hT.prime_n
  have hl0 := hne0 _ hT.prime_l
  have hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero hρ0 hm0) hn0) hl0
  have hmarkρ : MarkAt pStar ((ρ : 𝓞 (FF K s)) : FF K s) := ⟨a, ha, hρa, hρb⟩
  have hmarkB : MarkAt pStar ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
    refine ⟨a, ha, ?_, fun b hb hba => ?_⟩
    · obtain ⟨hm, hn', hl⟩ := hT.unit_above_pStar a ha
      push_cast
      rw [map_mul, map_mul, map_mul, hρa, valuation_eq_one_of_not_mem a hm,
        valuation_eq_one_of_not_mem a hn', valuation_eq_one_of_not_mem a hl]
      simp
    · obtain ⟨hm, hn', hl⟩ := hT.unit_above_pStar b hb
      push_cast
      rw [map_mul, map_mul, map_mul, hρb b hb hba, valuation_eq_one_of_not_mem b hm,
        valuation_eq_one_of_not_mem b hn', valuation_eq_one_of_not_mem b hl]
      simp
  refine ⟨ρ, C, k, m₁, n₁, l₁, hρ0, rfl, hρ6, hmarkρ, hT, hB,
    singlePlaceMark_carrierOf K s _ hB pStar hp hmarkB, ?_⟩
  let T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp) :=
    { C := C
      C_pos := hC
      three_dvd_C := ⟨18 * pStar * (Algebra.norm ℤ ρ).natAbs, by rw [hCdef]; ring⟩
      six_dvd_C := ⟨9 * pStar * (Algebra.norm ℤ ρ).natAbs, by rw [hCdef]; ring⟩
      rho := (ρ : FF K s)
      rho_ne_zero := by exact_mod_cast hρ0
      beta := (C : FF K s) ^ 3 * (ρ : FF K s)
      beta_eq := rfl
      m1 := (m₁ : FF K s)
      n1 := (n₁ : FF K s)
      l1 := (l₁ : FF K s)
      m1_ne_zero := by exact_mod_cast hm0
      n1_ne_zero := by exact_mod_cast hn0
      l1_ne_zero := by exact_mod_cast hl0
      linear_relation := by
        have h := congrArg (fun x : 𝓞 (FF K s) => (x : FF K s)) hT.linear
        push_cast at h
        linear_combination h
      curve_coeff := by
        change ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) = _
        push_cast; ring }
  exact ⟨T, rfl, rfl, rfl, rfl, rfl, terminalPoint_ne_zero T⟩

end Step1

/-! ## Theorem 2.3, Step 2: the Kummer descent map and the rank -/

section Step2

open Sec2_MarkedCurvePoints Sec3_MarkedDetection
open scoped Classical

theorem cubeClass_mul {F : Type} [Field F] (u v : Fˣ) :
    cubeClass (u * v) = cubeClass u + cubeClass v :=
  map_mul (QuotientGroup.mk' _) u v

theorem cubeClass_eq_zero_iff {F : Type} [Field F] (u : Fˣ) :
    cubeClass u = 0 ↔ ∃ t : Fˣ, t ^ 3 = u := by
  change Additive.ofMul (QuotientGroup.mk' _ u) = 0 ↔ _
  rw [ofMul_eq_zero, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rfl

theorem cubeClass_cube {F : Type} [Field F] (t : Fˣ) : cubeClass (t ^ 3) = 0 :=
  (cubeClass_eq_zero_iff _).2 ⟨t, rfl⟩

variable {K' : TotallyRealField} (E : MarkedCarrier K') [CharZero E.F]

theorem kummerRep_ne_zero (P : E.points) : External.kummerRep E.B P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    change (if y = 0 then E.B⁻¹ else y) ≠ 0
    split_ifs with hy
    · exact inv_ne_zero E.B_ne_zero
    · exact hy

/-- The Kummer representative of a point, as a unit. -/
noncomputable def kummerUnit (P : E.points) : E.Fˣ := Units.mk0 _ (kummerRep_ne_zero E P)

omit [CharZero E.F] in
theorem cmGraph_iff (R R' : E.points) :
    External.CMGraph E.zeta E.B R R' ↔ E.CMCoordinates R R' := by
  cases R <;> cases R' <;> exact Iff.rfl

/-- **The 3-isogeny Kummer map** `δ_φ : E_B(F) → F^×/F^{×3}`, built from the imported
`ThreeIsogenyKummerMap`. -/
noncomputable def kummerHom (hK : External.ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.points →+ CubeClass E.F where
  toFun P := cubeClass (kummerUnit E P)
  map_zero' := by
    have : kummerUnit E 0 = 1 := Units.ext rfl
    rw [this]; exact (cubeClass_eq_zero_iff 1).2 ⟨1, one_pow 3⟩
  map_add' P Q := by
    obtain ⟨t, ht0, ht⟩ := (hK E.F E.zeta E.B hz E.B_ne_zero).1 P Q
    have : kummerUnit E (P + Q) = kummerUnit E P * kummerUnit E Q * (Units.mk0 t ht0) ^ 3 :=
      Units.ext (by
        simp only [kummerUnit, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
        exact ht)
    rw [this, cubeClass_mul, cubeClass_mul, cubeClass_cube]
    exact add_zero (cubeClass (kummerUnit E P) + cubeClass (kummerUnit E Q))

theorem kummerHom_apply (hK : External.ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (P : E.points) : kummerHom E hK hz P = cubeClass (kummerUnit E P) := rfl

/-- The kernel of `δ_φ` is `φ E_B(F)`. -/
theorem kummerHom_eq_zero_iff (hK : External.ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) :
    kummerHom E hK hz P = 0 ↔ P ∈ (phi E hz).range := by
  have h2 := (hK E.F E.zeta E.B hz E.B_ne_zero).2 P
  rw [kummerHom_apply, cubeClass_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨R, R', hRR, hP⟩ := h2.1 ⟨(t : E.F), by
      have := congrArg Units.val ht
      rw [Units.val_pow_eq_pow_val] at this
      exact this.symm⟩
    have hRR' : R' = cm E hz R := (cm_coordinates_iff E hz R R').1 ((cmGraph_iff E R R').1 hRR)
    refine ⟨R, ?_⟩
    rw [hP, hRR']; rfl
  · rintro ⟨R, rfl⟩
    obtain ⟨t, ht⟩ := h2.2 ⟨R, cm E hz R, (cmGraph_iff E _ _).2 (cm_coordinates E hz R), rfl⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact kummerRep_ne_zero E _ (by rw [ht]; ring)
    refine ⟨Units.mk0 t ht0, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    exact ht.symm

/-- The injective descent map `E_B(F)/φE_B(F) ↪ F^×/F^{×3}`. -/
noncomputable def kummerDesc (hK : External.ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : E.points ⧸ (phi E hz).range →+ CubeClass E.F :=
  QuotientAddGroup.lift (M := CubeClass E.F) (phi E hz).range (kummerHom E hK hz)
    (fun P hP => (AddMonoidHom.mem_ker).2 ((kummerHom_eq_zero_iff E hK hz P).2 hP))

theorem kummerDesc_mk (hK : External.ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (P : E.points) : kummerDesc E hK hz (QuotientAddGroup.mk P) = kummerHom E hK hz P :=
  QuotientAddGroup.lift_mk (M := CubeClass E.F) _ _ _

theorem kummerDesc_injective (hK : External.ThreeIsogenyKummerMap)
    (hz : E.zeta ^ 2 + E.zeta + 1 = 0) : Function.Injective (kummerDesc E hK hz) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [kummerDesc_mk, kummerHom_eq_zero_iff] at hq
  exact (QuotientAddGroup.eq_zero_iff P).2 hq

/-- **Residual bridge (Theorem 2.3, Step 2, Selmer upper bound).** The Kummer image lies in an
`𝔽₃`-subspace of dimension at most `2`: the paper's `dim S(B) ≤ 1 + 3 - 2 = 2`, which combines
the local-tame Kummer lines at the three terminal primes, local duality, cubic reciprocity and
the ray-class choice of `ρ` (Lemma 2.1 / Proposition 2.2). -/
def SelmerUpperBound (hK : External.ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0) :
    Prop :=
  ∃ S : Submodule (ZMod 3) (CubeClass E.F), FiniteDimensional (ZMod 3) S ∧
    Module.finrank (ZMod 3) S ≤ 2 ∧ ∀ P, kummerHom E hK hz P ∈ S

/-- **Rank two from the Selmer bound and two terminal valuation vectors.** -/
theorem rank_two_of_selmer [NumberField E.F] [Module.Finite ℤ E.points]
    (hK : External.ThreeIsogenyKummerMap) (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (hSel : SelmerUpperBound E hK hz) (w₁ w₂ : HeightOneSpectrum (𝓞 E.F)) (T P : E.points)
    (hT₁ : cubeClassValuation w₁ (kummerHom E hK hz T) = 1)
    (hT₂ : cubeClassValuation w₂ (kummerHom E hK hz T) = 1)
    (hP₁ : cubeClassValuation w₁ (kummerHom E hK hz P) = 1)
    (hP₂ : cubeClassValuation w₂ (kummerHom E hK hz P) = 2) :
    Module.finrank ℤ E.points = 2 := by
  obtain ⟨S, hfd, hdim, hmem⟩ := hSel
  have hmem' : ∀ q, kummerDesc E hK hz q ∈ S := by
    intro q
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact hmem P
  let desc : E.points ⧸ (phi E hz).range → S := fun q => ⟨kummerDesc E hK hz q, hmem' q⟩
  have hinj : Function.Injective desc := fun a b h =>
    kummerDesc_injective E hK hz (congrArg Subtype.val h)
  let v : (E.points ⧸ (phi E hz).range) →+ ZMod 3 × ZMod 3 :=
    AddMonoidHom.prod ((cubeClassValuation w₁).toAddMonoidHom.comp (kummerDesc E hK hz))
      ((cubeClassValuation w₂).toAddMonoidHom.comp (kummerDesc E hK hz))
  exact rank_two_of_terminal_evaluations E hz desc hinj hdim v T P
    (Prod.ext hT₁ hT₂) (Prod.ext hP₁ hP₂)

end Step2

section Step2Concrete

open Sec2_FieldSetupGenuine Sec2_MarkedCurvePoints Sec3_MarkedDetection
open scoped Classical

/-- The finite place `(x)` of a principal ideal of prime norm. -/
def placeOf {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : (Ideal.absNorm (Ideal.span {x})).Prime) : HeightOneSpectrum (𝓞 F) :=
  ⟨Ideal.span {x}, (span_isMaximal_of_prime_norm hx).isPrime, fun h => by
    rw [h, Ideal.absNorm_bot] at hx; exact Nat.not_prime_zero hx⟩

theorem valuation_placeOf_self {F : Type} [Field F] [NumberField F] (x : 𝓞 F)
    (hx : (Ideal.absNorm (Ideal.span {x})).Prime) :
    (placeOf x hx).valuation F (x : F) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.absNorm_bot] at hx; exact Nat.not_prime_zero hx
  rw [show (x : F) = algebraMap (𝓞 F) F x from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ hx0 rfl]
  rfl

theorem not_mem_span_of_ne {F : Type} [Field F] [NumberField F] {x y : 𝓞 F}
    (hx : (Ideal.absNorm (Ideal.span {x})).Prime) (hy : (Ideal.absNorm (Ideal.span {y})).Prime)
    (hne : Ideal.span {x} ≠ Ideal.span {y}) : y ∉ Ideal.span {x} := fun h =>
  hne ((span_isMaximal_of_prime_norm hy).eq_of_le (span_isMaximal_of_prime_norm hx).ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 h)).symm

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ) [Fact (¬ IsSquare (s : K))]

/-- **Theorem 2.3, Step 2 (exact rank).** On the Step 1 carrier, Mordell–Weil (imported) and
the Kummer map (imported) reduce the additive Mordell–Weil rank `2` (`ℤ[ζ₃]`-rank `1`) to the
single residual bridge `SelmerUpperBound`. The terminal valuation vectors `(1,1)` of
`δ(0,-B) = [B]` and `(1,2)` of `δ(P_*) = [ρ m₁ n₁²]` at `((m₁), (n₁))` are computed here. -/
theorem step2_rank_two (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp))
    (hρ : T.rho = (ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s)) :
    Module.finrank ℤ (carrierOf K s _ hB pStar hp).points = 2 := by
  have hz : (carrierOf K s _ hB pStar hp).zeta ^ 2 + (carrierOf K s _ hB pStar hp).zeta + 1 = 0 := zeta_eq K s
  have hell : (External.markedCurve ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)).IsElliptic :=
    model_isElliptic hB
  have hMW : Module.Finite ℤ (carrierOf K s _ hB pStar hp).points :=
    X.classical.mordellWeil (FF K s) (External.markedCurve _)
  set wm := placeOf m₁ hT.prime_m
  set wn := placeOf n₁ hT.prime_n
  -- valuations of the four factors at `(m₁)` and `(n₁)`
  have hρm : wm.valuation (FF K s) (ρ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm hT.rho_unit.1
  have hρn : wn.valuation (FF K s) (ρ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
  have hmm : wm.valuation (FF K s) (m₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    valuation_placeOf_self m₁ hT.prime_m
  have hnn : wn.valuation (FF K s) (n₁ : FF K s) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    valuation_placeOf_self n₁ hT.prime_n
  have hnm : wm.valuation (FF K s) (n₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_n hT.ne_mn)
  have hlm : wm.valuation (FF K s) (l₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wm (not_mem_span_of_ne hT.prime_m hT.prime_l hT.ne_ml)
  have hmn : wn.valuation (FF K s) (m₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
  have hln : wn.valuation (FF K s) (l₁ : FF K s) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
  -- the Kummer classes of `(0, -B)` and `P_*`
  have hTval : (kummerUnit (carrierOf K s _ hB pStar hp) (kernelPointNegB (carrierOf K s _ hB pStar hp)) : FF K s) =
      -((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
    change (if -((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) = 0 then _ else _) = _
    simp only [neg_eq_zero, hB, ↓reduceIte]
  have hy0 : T.point.2 ≠ 0 := by
    change T.rho * T.m1 * T.n1 ^ 2 ≠ 0
    exact mul_ne_zero (mul_ne_zero T.rho_ne_zero T.m1_ne_zero) (pow_ne_zero _ T.n1_ne_zero)
  have hPval : (kummerUnit (carrierOf K s _ hB pStar hp) (terminalPoint T) : FF K s) =
      (ρ : FF K s) * (m₁ : FF K s) * (n₁ : FF K s) ^ 2 := by
    change (if T.point.2 = 0 then _ else T.point.2) = _
    simp only [hy0, ↓reduceIte]
    change T.rho * T.m1 * T.n1 ^ 2 = _
    rw [hρ, hm, hn]
  have e2 : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) : WithZero (Multiplicative ℤ)) ^ 2 =
      WithZero.coe (Multiplicative.ofAdd (-(2 : ℤ))) := by
    rw [← WithZero.coe_pow]; rfl
  refine rank_two_of_selmer (carrierOf K s _ hB pStar hp) X.classical.kummerMap hz hSel wm wn (kernelPointNegB (carrierOf K s _ hB pStar hp))
    (terminalPoint T) ?_ ?_ ?_ ?_
  · rw [kummerHom_apply, cubeClassValuation_of_value wm _ 1]
    · simp
    · rw [hTval, Valuation.map_neg]; push_cast
      simp only [map_mul, hρm, hmm, hnm, hlm, one_mul, mul_one]
  · rw [kummerHom_apply, cubeClassValuation_of_value wn _ 1]
    · simp
    · rw [hTval, Valuation.map_neg]; push_cast
      simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]
  · rw [kummerHom_apply, cubeClassValuation_of_value wm _ 1]
    · simp
    · rw [hPval]
      simp only [map_mul, map_pow, hρm, hmm, hnm, one_mul, mul_one, one_pow]
  · rw [kummerHom_apply, cubeClassValuation_of_value wn _ 2]
    · simp
    · rw [hPval]
      simp only [map_mul, map_pow, hρn, hmn, hnn, one_mul, mul_one, e2]

end Step2Concrete

/-! ## Proposition 3.1: Frobenius-detecting primes -/

section Prop31

open Sec3_MarkedDetection Sec7_NativeIntegerExample
open scoped Classical

/-- Half of a finite set stable under a fixed-point-free involution: one representative of
each pair `{x, c x}`. -/
theorem exists_pair_reps {α : Type*} [DecidableEq α] (c : α → α) (hc : ∀ x, c (c x) = x)
    (hfix : ∀ x, c x ≠ x) :
    ∀ s : Finset α, (∀ x ∈ s, c x ∈ s) →
      ∃ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, c x ≠ y) ∧ 2 * t.card = s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · set u := (s.erase σ).erase (c σ) with hu
      have hcσ : c σ ∈ s.erase σ := Finset.mem_erase.2 ⟨hfix σ, hs σ hσ⟩
      have husub : u ⊂ s :=
        (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hσ)
      have huc : ∀ τ ∈ u, c τ ∈ u := by
        intro τ hτ
        simp only [hu, Finset.mem_erase] at hτ ⊢
        exact ⟨fun h => hτ.2.1 (by rw [← hc τ, h, hc]), fun h => hτ.1 (by rw [← hc τ, h]),
          hs _ hτ.2.2⟩
      obtain ⟨t, hts, htc, htcard⟩ := ih u husub huc
      have hσt : σ ∉ t := fun h => by
        have := hts h; simp [hu] at this
      have hcσt : c σ ∉ t := fun h => by
        have := hts h; simp [hu] at this
      refine ⟨insert σ t, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hσ (hts.trans (husub.subset))
      · intro x hx y hy
        rcases Finset.mem_insert.1 hx with hx' | hx' <;>
          rcases Finset.mem_insert.1 hy with hy' | hy'
        · rw [hx', hy']; exact hfix _
        · rw [hx']; exact fun h => hcσt (h ▸ hy')
        · rw [hy']; intro h
          apply hcσt
          rw [← h, hc]; exact hx'
        · exact htc x hx' y hy'
      · rw [Finset.card_insert_of_notMem hσt]
        have h1 := Finset.card_erase_add_one hcσ
        have h2 := Finset.card_erase_add_one hσ
        rw [← hu] at h1
        omega

variable {K' : TotallyRealField} (E : MarkedCarrier K') [NumberField E.F]

/-- **The `m/2` conjugate twist classes `[τ(σ(B)/B)]` are independent in `T^×/T^{×3}`**
(proof of Proposition 3.1, first paragraph). The representatives of the pairs `{τ, τσ}` are
constructed here; the split fibre `D` at `p_*` is the residual input "p_* splits completely
in `T`". -/
theorem twists_independent {T : Type} [Field T] [NumberField T]
    (hinv : Function.Involutive E.sigma) (hσ : E.sigma ≠ AlgEquiv.refl)
    (D : (E.F →ₐ[ℚ] T) → SplitEmbeddingFibre E.F T E.pStar) (hMark : SinglePlaceMark E)
    (hPlace : ∀ w : HeightOneSpectrum (𝓞 E.F),
      ((E.pStar : ℤ) : 𝓞 E.F) ∈ w.asIdeal →
      w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
      ∀ τ, ((D τ).restriction τ).val = w) :
    ∃ (n : ℕ) (reps : Fin n ↪ (E.F →ₐ[ℚ] T)),
      2 * n = Nat.card (E.F →ₐ[ℚ] T) ∧
      LinearIndependent (ZMod 3) (fun i => cubeClass (conjugateTwist (reps i))) := by
  have : Fintype (E.F →ₐ[ℚ] T) := Fintype.ofFinite _
  obtain ⟨t, -, htc, hcard⟩ := exists_pair_reps (conjugateEmbedding (E := E) (T := T))
    (conjugateEmbedding_involutive hinv) (conjugateEmbedding_ne hσ) Finset.univ
    (fun _ _ => Finset.mem_univ _)
  let reps : Fin t.card ↪ (E.F →ₐ[ℚ] T) :=
    ⟨fun i => (t.equivFin.symm i : E.F →ₐ[ℚ] T), fun i j h =>
      t.equivFin.symm.injective (Subtype.ext h)⟩
  have hsep : ∀ i j, conjugateEmbedding (reps i) ≠ reps j := fun i j =>
    htc _ (t.equivFin.symm i).2 _ (t.equivFin.symm j).2
  refine ⟨t.card, reps, ?_, markedTwists_linearIndependent t.card reps hsep D hMark hPlace⟩
  rw [hcard, Finset.card_univ, Nat.card_eq_fintype_card]

/-- **Residual bridge (Kummer theory + Frobenius at split primes, proof of Prop. 3.1).** The
Kummer field `M = T(∛τ(r) : τ)` is Galois over `ℚ`; `C ⊆ Gal(M/ℚ)` is the conjugation-stable set
of elements of `Gal(M/T) ≅ 𝔽₃ⁿ` acting nontrivially on every radical, identified with the
nowhere-zero vectors; a prime with Frobenius in `C` detects the cubic twist `r`. -/
structure KummerChebotarevData (F : Type) [Field F] [NumberField F] (r : F) (n : ℕ) where
  M : Type
  [fieldM : Field M]
  [numberFieldM : NumberField M]
  [galoisM : IsGalois ℚ M]
  C : Set (M ≃ₐ[ℚ] M)
  conj_stable : ∀ σ τ : M ≃ₐ[ℚ] M, σ ∈ C → τ * σ * τ⁻¹ ∈ C
  coord : C ≃ (Sec2_FieldSetupGenuine.nontrivialEverywhere n : Set (Fin n → ZMod 3))
  detects : ∀ p : External.Place ℚ, External.UnramifiedIn M p →
    (∃ P : External.Place M, External.LiesOver P p ∧ ∃ σ ∈ C, External.IsFrobeniusAt σ p P) →
    DetectsCubicTwist F r (Ideal.absNorm p.asIdeal)

attribute [instance] KummerChebotarevData.fieldM KummerChebotarevData.numberFieldM
  KummerChebotarevData.galoisM

/-- Natural density of a set of finite places of `ℚ` gives positive relative density of the
underlying rational primes. -/
theorem relDensity_of_natDensity {S : Set (External.Place ℚ)} {δ : ℝ} (hδ : 0 < δ)
    (hS : External.HasNaturalPrimeDensity ℚ S δ) (P : Set ℕ) (hPprime : ∀ p ∈ P, p.Prime)
    (hSP : ∀ p ∈ S, Ideal.absNorm p.asIdeal ∈ P) : HasPositiveRelativePrimeDensity P := by
  refine ⟨hPprime, δ / 2, by positivity, fun N₀ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hS.eventually (lt_mem_nhds (half_lt_self hδ)))
  refine ⟨max N₀ N₁, le_max_left _ _, ?_⟩
  set N := max N₀ N₁
  have h := hN₁ N (le_max_right _ _)
  have hnorm (q : Nat.Primes) : Ideal.absNorm (rationalPlacesEquiv q).asIdeal = q.val :=
    rational_place_norm q
  -- the denominator is `π(N)`
  have hD : Nat.card {p : External.Place ℚ // Ideal.absNorm p.asIdeal ≤ N} =
      ((Finset.range (N + 1)).filter Nat.Prime).card := by
    have e : {p : External.Place ℚ // Ideal.absNorm p.asIdeal ≤ N} ≃
        {n // n ∈ (Finset.range (N + 1)).filter Nat.Prime} :=
      { toFun := fun p => ⟨(rationalPlacesEquiv.symm p.1).val, by
          have := p.2
          rw [← Equiv.apply_symm_apply rationalPlacesEquiv p.1, hnorm] at this
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, (rationalPlacesEquiv.symm p.1).2⟩⟩
        invFun := fun n => ⟨rationalPlacesEquiv (⟨n.1, (Finset.mem_filter.1 n.2).2⟩ : Nat.Primes),
          by
            have := (Finset.mem_filter.1 n.2).1
            simp only [Finset.mem_range] at this
            exact (hnorm _).trans_le (show n.1 ≤ N by omega)⟩
        left_inv := fun p => Subtype.ext (rationalPlacesEquiv.apply_symm_apply p.1)
        right_inv := fun n => by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (rationalPlacesEquiv.symm_apply_apply _) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  -- the numerator injects into `P ∩ [0, N]`
  have hA : Nat.card {p : External.Place ℚ // p ∈ S ∧ Ideal.absNorm p.asIdeal ≤ N} ≤
      ((Finset.range (N + 1)).filter (fun n => n ∈ P)).card := by
    let f : {p : External.Place ℚ // p ∈ S ∧ Ideal.absNorm p.asIdeal ≤ N} →
        {n // n ∈ (Finset.range (N + 1)).filter (fun n => n ∈ P)} :=
      fun p => ⟨Ideal.absNorm p.1.asIdeal, by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, hSP _ p.2.1⟩⟩
    have hf : Function.Injective f := by
      intro p q hpq
      have h1 : Ideal.absNorm p.1.asIdeal = Ideal.absNorm q.1.asIdeal := congrArg Subtype.val hpq
      rw [← Equiv.apply_symm_apply rationalPlacesEquiv p.1,
        ← Equiv.apply_symm_apply rationalPlacesEquiv q.1, hnorm, hnorm] at h1
      apply Subtype.ext
      rw [← Equiv.apply_symm_apply rationalPlacesEquiv p.1,
        ← Equiv.apply_symm_apply rationalPlacesEquiv q.1, Subtype.ext h1]
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card (α := {n // n ∈ _}), Fintype.card_coe] at this
  rw [hD] at h
  set A := Nat.card {p : External.Place ℚ // p ∈ S ∧ Ideal.absNorm p.asIdeal ≤ N}
  set D := ((Finset.range (N + 1)).filter Nat.Prime).card
  have hDpos : (0 : ℝ) < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at h; linarith
    · exact_mod_cast h0
  rw [lt_div_iff₀ hDpos] at h
  have hA' : (A : ℝ) ≤ ((Finset.range (N + 1)).filter (fun n => n ∈ P)).card := by
    exact_mod_cast hA
  linarith

/-- **Proposition 3.1 (Frobenius-detecting primes of positive relative density).** From the
independence of the `n = m/2` conjugate twist classes (proved, via `twists_independent`), the
count `|C| = 2ⁿ` (`card_nontrivialEverywhere`) and Chebotarev (imported), the Kummer–Frobenius
bridge yields a set of rational primes of positive relative density, of natural density at
least `2ⁿ/[M:ℚ]` among places, each of which detects the twist `σ(B)/B` at every place above it. -/
theorem prop_3_1 (X : External.ExternalInputs) {T : Type} [Field T] [NumberField T]
    (hinv : Function.Involutive E.sigma) (hσ : E.sigma ≠ AlgEquiv.refl)
    (D : (E.F →ₐ[ℚ] T) → SplitEmbeddingFibre E.F T E.pStar) (hMark : SinglePlaceMark E)
    (hPlace : ∀ w : HeightOneSpectrum (𝓞 E.F),
      ((E.pStar : ℤ) : 𝓞 E.F) ∈ w.asIdeal →
      w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
      ∀ τ, ((D τ).restriction τ).val = w)
    (hBridge : ∀ (n : ℕ) (reps : Fin n ↪ (E.F →ₐ[ℚ] T)),
      LinearIndependent (ZMod 3) (fun i => cubeClass (conjugateTwist (reps i))) →
      Nonempty (KummerChebotarevData E.F (E.sigma E.B / E.B) n)) :
    ∃ P : Set ℕ, HasPositiveRelativePrimeDensity P ∧
      ∀ ℓ ∈ P, DetectsCubicTwist E.F (E.sigma E.B / E.B) ℓ := by
  obtain ⟨n, reps, -, hind⟩ := twists_independent E hinv hσ D hMark hPlace
  obtain ⟨B⟩ := hBridge n reps hind
  have hCcard : Nat.card B.C = 2 ^ n := by
    rw [Nat.card_congr B.coord, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Sec2_FieldSetupGenuine.card_nontrivialEverywhere]
  have hcheb := X.classical.chebotarev ℚ B.M B.C B.conj_stable
  rw [hCcard] at hcheb
  have hGpos : (0 : ℝ) < Nat.card (B.M ≃ₐ[ℚ] B.M) := by exact_mod_cast Nat.card_pos
  refine ⟨{ℓ | DetectsCubicTwist E.F (E.sigma E.B / E.B) ℓ}, relDensity_of_natDensity
    (div_pos (by positivity) hGpos) hcheb _ (fun p hp => hp.1) ?_, fun ℓ h => h⟩
  rintro p ⟨hun, hfrob⟩
  exact B.detects p hun hfrob

end Prop31

/-! ## End-to-end §2–§3 statement -/

section EndToEnd

open Sec2_FieldSetupGenuine Sec2_MarkedCurvePoints Sec3_MarkedDetection

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ) [Fact (¬ IsSquare (s : K))]

/-- **Theorem 2.3 (Steps 1–2) and Proposition 3.1 on `F = K(√s, ζ₃)` for a prime `p_*`.**
Step 1 is unconditional (from ABHS). Step 2 (`finrank ℤ E_B(F) = 2`) holds under the single
residual `SelmerUpperBound`. Proposition 3.1 holds under the split-fibre input at `p_*` and
the Kummer–Frobenius bridge. -/
theorem carrier_and_frobenius (X : External.ExternalInputs) (pStar : ℕ) (hp : pStar.Prime)
    (hbig : Module.finrank ℚ (FF K s) + 1 < pStar) :
    ∃ (ρ m₁ n₁ l₁ : 𝓞 (FF K s)) (C k : ℕ)
      (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0),
      C = 54 * pStar * (Algebra.norm ℤ ρ).natAbs ∧ ρ - 1 ∈ Ideal.span {(6 : 𝓞 (FF K s))} ∧
      TerminalTripleSpec pStar C k ρ m₁ n₁ l₁ ∧
      SinglePlaceMark (carrierOf K s _ hB pStar hp) ∧
      (∃ T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp),
        T.rho = (ρ : FF K s) ∧ T.m1 = (m₁ : FF K s) ∧ T.n1 = (n₁ : FF K s) ∧
        T.l1 = (l₁ : FF K s) ∧ terminalPoint T ≠ 0) ∧
      (SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s) →
        Module.finrank ℤ (carrierOf K s _ hB pStar hp).points = 2) ∧
      ∀ (T : Type) [Field T] [NumberField T]
        (D : (FF K s →ₐ[ℚ] T) → SplitEmbeddingFibre (FF K s) T pStar),
        (∀ w : HeightOneSpectrum (𝓞 (FF K s)),
          ((pStar : ℤ) : 𝓞 (FF K s)) ∈ w.asIdeal →
          w.valuation (FF K s) ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
          ∀ τ, ((D τ).restriction τ).val = w) →
        (∀ (n : ℕ) (reps : Fin n ↪ (FF K s →ₐ[ℚ] T)),
          LinearIndependent (ZMod 3)
            (fun i => cubeClass (conjugateTwist (E := carrierOf K s _ hB pStar hp) (reps i))) →
          Nonempty (KummerChebotarevData (FF K s)
            (sigma K s ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) /
              ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)) n)) →
        ∃ P : Set ℕ, HasPositiveRelativePrimeDensity P ∧
          ∀ ℓ ∈ P, (carrierOf K s _ hB pStar hp).isDetectingPrime ℓ := by
  obtain ⟨ρ, C, k, m₁, n₁, l₁, -, hC, hρ6, -, hT, hB, hMark, T, -, hTρ, hTm, hTn, hTl, hP⟩ :=
    step1_of_prime K s X.published.abhs pStar hp hbig
  refine ⟨ρ, m₁, n₁, l₁, C, k, hB, hC, hρ6, hT, hMark, ⟨T, hTρ, hTm, hTn, hTl, hP⟩,
    fun hSel => step2_rank_two K s X hp hT hB T hTρ hTm hTn hSel, ?_⟩
  intro T _ _ D hPlace hBridge
  exact prop_3_1 (carrierOf K s _ hB pStar hp) X (T := T) (sigma_sigma K s)
    (sigma_ne_refl K s) D hMark hPlace hBridge

end EndToEnd

/-- **§2.1 + Theorem 2.3, Step 1 for an arbitrary totally real `K`**: a prime `s ≡ 5 (mod 12)`,
`s ∤ disc K`, and arbitrarily large primes `p_*` with the full Step 1 output on `K(√s, ζ₃)`. -/
theorem theorem_2_3_step1 (X : External.ExternalInputs) (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] :
    ∃ (s : ℕ) (hs : ¬ IsSquare (s : K)), s.Prime ∧ s % 12 = 5 ∧ ¬ (s : ℤ) ∣ discr K ∧
      letI : Fact (¬ IsSquare (s : K)) := ⟨hs⟩
      ∀ N : ℕ, ∃ (pStar : ℕ) (hp : pStar.Prime), N < pStar ∧ Step1Output K s pStar hp := by
  obtain ⟨s, -, hs1, hmod, hdisc, -, hs⟩ :=
    Sec2_FieldSetupGenuine.exists_prime_mod_twelve_unramified_nonsquare K 0
  refine ⟨s, hs, hs1, hmod, hdisc, ?_⟩
  let _ : Fact (¬ IsSquare (s : K)) := ⟨hs⟩
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + Module.finrank ℚ (Sec2_FieldSetupGenuine.FF K s) + 2)
  exact ⟨p, hp, by omega, step1_of_prime K s X.published.abhs p hp (by omega)⟩

end TotallyRealH10.Wave3_CarrierAndFrobenius

open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms norm_pos_of_isTotallyComplex
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms norm_modEq_of_dvd_sub
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms terminalTriple_of_abhs
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms step1_of_prime
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms theorem_2_3_step1
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms kummerDesc_injective
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms rank_two_of_selmer
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms step2_rank_two
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms twists_independent
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms relDensity_of_natDensity
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms prop_3_1
open TotallyRealH10.Wave3_CarrierAndFrobenius in
#print axioms carrier_and_frobenius
