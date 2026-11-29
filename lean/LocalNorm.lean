import NormBaseChange
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Valuation.Extension

/-! # Norms on products of local integer rings

The notation `𝒪[K]` denotes the actual valuation ring inside a nonarchimedean
local field. An extension of valuations induces the algebra structure on these rings.
-/

namespace EtaleNorm

open ValuativeRel IsLocalRing

/-- Lift a finite set of residues to generators using adic completeness. -/
private theorem finite_of_finite_reduction {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (I : Ideal R) [IsPrecomplete I R]
    [IsHausdorff I M] [Finite (M ⧸ (I • ⊤ : Submodule R M))] : Module.Finite R M := by
  classical
  let Q := M ⧸ (I • ⊤ : Submodule R M)
  let _ : Fintype Q := Fintype.ofFinite Q
  have : IsPrecomplete I (Q → R) := by
    apply AdicCompletion.of_surjective_iff.mp
    intro x
    let e := AdicCompletion.piEquivOfFintype I (fun _ : Q ↦ R)
    choose c hc using fun i ↦ AdicCompletion.of_surjective I R (e x i)
    refine ⟨c, e.injective ?_⟩
    funext i
    simpa only [e, AdicCompletion.piEquivOfFintype_apply, AdicCompletion.pi,
      LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply] using hc i
  let f := Fintype.linearCombination R (Quotient.out : Q → M)
  apply Module.Finite.of_surjective f
  apply surjective_of_mkQ_comp_surjective (I := I)
  intro a
  refine ⟨Pi.single a 1, ?_⟩
  simpa only [f, LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
    Submodule.mkQ_apply] using Submodule.Quotient.mk_out a

/-- An injective local map from a complete DVR to a DVR with finite residue
field makes the upper ring module-finite over the lower ring. -/
private theorem finite_of_dvr {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsPrecomplete (maximalIdeal R) R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Finite (ResidueField S)]
    [Algebra R S] [FaithfulSMul R S] [IsLocalHom (algebraMap R S)] :
    Module.Finite R S := by
  have hR : maximalIdeal R ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField
    (maximalIdeal.isMaximal R) (IsDiscreteValuationRing.not_isField R)
  have hJ := Ideal.map_ne_bot_of_ne_bot (S := S) hR
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hπ
  have : Finite (S ⧸ (maximalIdeal R • ⊤ : Submodule R S)) := by
    rw [Ideal.smul_top_eq_map]
    change Finite (S ⧸ (maximalIdeal R).map (algebraMap R S))
    rw [hn, ← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq]
    infer_instance
  have : IsHausdorff (maximalIdeal R) S :=
    IsHausdorff.of_map (map_maximalIdeal_le (algebraMap R S))
  exact finite_of_finite_reduction (maximalIdeal R)

section Extension

variable (K L : Type*) [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [(valuation K).HasExtension (valuation L)]

/-- Finiteness for the valuation rings of compatible local fields. -/
theorem localInteger_finite : Module.Finite 𝒪[K] 𝒪[L] := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  exact finite_of_dvr

/-- The valuation ring of an upper local field is free over the lower valuation ring. -/
theorem localInteger_free : Module.Free 𝒪[K] 𝒪[L] := by
  have := localInteger_finite K L
  infer_instance

attribute [local instance] localInteger_finite localInteger_free

/-- Inverting the nonzero base integers recovers the entire upper field. -/
private theorem localInteger_localization :
    IsLocalization (Algebra.algebraMapSubmonoid 𝒪[L] (nonZeroDivisors 𝒪[K])) L := by
  have := isAlgebraic_of_isFractionRing 𝒪[K] 𝒪[L] K L
  exact IsIntegralClosure.isLocalization 𝒪[K] K L 𝒪[L]

/-- A compatible extension of nonarchimedean local fields is finite-dimensional. -/
theorem localField_finiteDimensional : FiniteDimensional K L := by
  have := localInteger_localization K L
  exact Module.Finite.of_isLocalization 𝒪[K] 𝒪[L] (nonZeroDivisors 𝒪[K])

/-- A basis of the integer lattice localizes to a basis of the upper field. -/
theorem localInteger_finrank : Module.finrank 𝒪[K] 𝒪[L] = Module.finrank K L := by
  have := localInteger_localization K L
  let b := (Module.Free.chooseBasis 𝒪[K] 𝒪[L]).localizationLocalization K
    (nonZeroDivisors 𝒪[K]) L
  rw [Module.finrank_eq_card_chooseBasisIndex, Module.finrank_eq_card_basis b]

/-- The valuation-ring determinant norm agrees with the field norm after inclusion. -/
theorem localInteger_coe_norm (b : 𝒪[L]) :
    (Algebra.norm 𝒪[K] b : K) = Algebra.norm K (b : L) := by
  have := localInteger_localization K L
  exact (Algebra.norm_localization 𝒪[K] (Sₘ := L) (Rₘ := K)
    (nonZeroDivisors 𝒪[K]) b).symm

end Extension

section Product

attribute [local instance] localInteger_finite localInteger_free localField_finiteDimensional

variable {ι : Type*} [Finite ι] (K : Type*) (L : ι → Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, Algebra K (L i)]
    [∀ i, (valuation K).HasExtension (valuation (L i))]

/-- A tuple of local integers componentwise congruent to one modulo `q` has
determinant norm congruent to one modulo `q` in the base valuation ring. -/
theorem localInteger_prod_norm_dvd_sub_one (q : 𝒪[K]) (b : ∀ i, 𝒪[L i])
    (h : ∀ i, algebraMap 𝒪[K] 𝒪[L i] q ∣ b i - 1) :
    q ∣ Algebra.norm 𝒪[K] b - 1 := by
  exact prod_norm_dvd_sub_one q b h

/-- Divisibility at one integral factor gives its full degree in the norm. -/
theorem localInteger_pow_dvd_prod_norm (q : 𝒪[K]) (b : ∀ i, 𝒪[L i]) (j : ι)
    (h : algebraMap 𝒪[K] 𝒪[L j] q ∣ b j) :
    q ^ Module.finrank K (L j) ∣ Algebra.norm 𝒪[K] b := by
  rw [← localInteger_finrank K (L j)]
  exact pow_dvd_prod_norm_of_factor q b j h

/-- Inclusion into the base field identifies the two product-algebra norms. -/
theorem localInteger_coe_prod_norm (b : ∀ i, 𝒪[L i]) :
    (Algebra.norm 𝒪[K] b : K) = Algebra.norm K (fun i ↦ (b i : L i)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [norm_pi 𝒪[K], norm_pi K]
  change algebraMap 𝒪[K] K (∏ i, Algebra.norm 𝒪[K] (b i)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ localInteger_coe_norm K (L i) (b i)

/-- The product field norm differs from one by a multiple of `q` with an
integral coefficient. -/
theorem localField_prod_norm_congr_one (q : 𝒪[K]) (b : ∀ i, 𝒪[L i])
    (h : ∀ i, algebraMap 𝒪[K] 𝒪[L i] q ∣ b i - 1) :
    ∃ c : 𝒪[K], Algebra.norm K (fun i ↦ (b i : L i)) - 1 = (q : K) * (c : K) := by
  obtain ⟨c, hc⟩ := localInteger_prod_norm_dvd_sub_one K L q b h
  refine ⟨c, ?_⟩
  rw [← localInteger_coe_prod_norm K L b]
  exact congrArg ((↑) : 𝒪[K] → K) hc

/-- The norm of an integral tuple has zero residue exactly when some component does. -/
theorem localInteger_prod_norm_mem_maximalIdeal_iff (b : ∀ i, 𝒪[L i]) :
    Algebra.norm 𝒪[K] b ∈ 𝓂[K] ↔ ∃ i, b i ∈ 𝓂[L i] := by
  simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using
    (prod_norm_mem_maximalIdeal_iff (R := 𝒪[K]) b)

end Product

end EtaleNorm
