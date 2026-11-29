import LocalNorm
import QuadraticComparison

/-! # Norms in the local and rational comparison algebras

The local decomposition takes place after extending scalars from the global
field. These statements transport the integral determinant back to the global norm.
-/

open scoped TensorProduct
open ValuativeRel

namespace EtaleNorm

variable {G D K : Type*} [Field G] [CommRing D] [Algebra G D]
    [Module.Free G D] [Module.Finite G D]
    [Field K] [Algebra G K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Finite ι] {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, Algebra K (L i)]
    [∀ i, (valuation K).HasExtension (valuation (L i))]

/-- In a local decomposition, integral coordinates identify the global norm with the
determinant on the whole integral product. -/
theorem norm_at_place (e : K ⊗[G] D ≃ₐ[K] ∀ i, L i) (x : D) (b : ∀ i, 𝒪[L i])
    (hx : e ((1 : K) ⊗ₜ[G] x) = fun i ↦ (b i : L i)) :
    algebraMap G K (Algebra.norm G x) = (Algebra.norm 𝒪[K] b : K) := by
  rw [← norm_baseChange_equiv G e, hx, localInteger_coe_prod_norm K L]

/-- Soundness, with an integral witness for the quotient by the base modulus. -/
theorem norm_at_place_congr_one (e : K ⊗[G] D ≃ₐ[K] ∀ i, L i) (x : D)
    (b : ∀ i, 𝒪[L i]) (hx : e ((1 : K) ⊗ₜ[G] x) = fun i ↦ (b i : L i))
    (q : 𝒪[K]) (h : ∀ i, algebraMap 𝒪[K] 𝒪[L i] q ∣ b i - 1) :
    ∃ c : 𝒪[K], algebraMap G K (Algebra.norm G x) - 1 = (q : K) * (c : K) := by
  rw [← norm_baseChange_equiv G e, hx]
  exact localField_prod_norm_congr_one K L q b h

/-- Completeness uses one vanishing component of an everywhere integral tuple. -/
theorem norm_at_place_zero_residue (e : K ⊗[G] D ≃ₐ[K] ∀ i, L i) (x : D)
    (b : ∀ i, 𝒪[L i]) (hx : e ((1 : K) ⊗ₜ[G] x) = fun i ↦ (b i : L i)) :
    (∃ a : 𝒪[K], a ∈ 𝓂[K] ∧ (a : K) = algebraMap G K (Algebra.norm G x)) ↔
      ∃ i, b i ∈ 𝓂[L i] := by
  rw [norm_at_place e x b hx, ← localInteger_prod_norm_mem_maximalIdeal_iff K L]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (Subtype.coe_injective heq) ▸ ha
  · intro h
    exact ⟨_, h, rfl⟩

/-- For the transfer using the norm of a difference, one divisible component suffices. -/
theorem norm_at_place_of_factor (e : K ⊗[G] D ≃ₐ[K] ∀ i, L i) (x : D)
    (b : ∀ i, 𝒪[L i]) (hx : e ((1 : K) ⊗ₜ[G] x) = fun i ↦ (b i : L i))
    (q : 𝒪[K]) (j : ι) (h : algebraMap 𝒪[K] 𝒪[L j] q ∣ b j) :
    ∃ c : 𝒪[K], algebraMap G K (Algebra.norm G x) =
      (q : K) ^ Module.finrank K (L j) * (c : K) := by
  obtain ⟨c, hc⟩ := localInteger_pow_dvd_prod_norm K L q b j h
  refine ⟨c, ?_⟩
  rw [norm_at_place e x b hx]
  exact congrArg ((↑) : 𝒪[K] → K) hc

end EtaleNorm
