import TotallyRealH10.Sec5_LocalGate

open scoped BigOperators TensorProduct WithZero
open ValuativeRel
namespace TotallyRealH10.Sec5_LocalGate

variable {G A K : Type*} [Field G] [CommRing A] [Algebra G A]
    [Module.Free G A] [Module.Finite G A]
    [Field K] [Algebra G K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι I J : Type*} [Finite ι] [Fintype I] [Fintype J] {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, Algebra K (L i)]
    [∀ i, (valuation K).HasExtension (valuation (L i))]

section Components

variable
    (e : K ⊗[G] A ≃ₐ[K] ∀ i, L i) (x : A) (q : 𝒪[K]) (Y : ∀ l, I → J → L l)
    (v : ∀ l, Valuation (L l) ℤᵐ⁰) [∀ l, (v l).Compatible]
    (hpos : ∀ l, 0 < additiveOrder (v l) (algebraMap 𝒪[K] 𝒪[L l] q : L l))
    (hodd : ∀ l, Sec5_GatedNormSoundness.IsOddInt
      (additiveOrder (v l) (algebraMap 𝒪[K] 𝒪[L l] q : L l)))
    (hden : ∀ l i j, (algebraMap 𝒪[K] 𝒪[L l] q : L l) + Y l i j ^ 2 ≠ 0)
    (hx : ∀ l, e ((1 : K) ⊗ₜ[G] x) l =
      1 - ∏ i, (1 - ∏ j, Sec5_GatedNormSoundness.gatedW
        (algebraMap 𝒪[K] 𝒪[L l] q : L l) (Y l i j)))

include e x q Y v hpos hodd hden hx

/-- A failed component of the gate gives an actual integral divisor of the
global determinant norm after passage to the completion. -/
theorem gate_norm_of_failed_component
    (l : ι) (hf : ∀ i, ∃ j, 1 ≤ v l (Y l i j)) :
    ∃ c : 𝒪[K], algebraMap G K (Algebra.norm G x) =
      (q : K) ^ Module.finrank K (L l) * (c : K) := by
  classical
  choose b hb hd using fun l => localComplementIntegral (v l)
    (algebraMap 𝒪[K] 𝒪[L l] q) (Y l) (hpos l) (hodd l) (hden l)
  exact EtaleNorm.norm_at_place_of_factor e x b (funext fun t => (hx t).trans (hb t).symm)
    q l (hd l hf)

/-- A solution of the square equation forces a passing group at each
component. A zero gate input has multiplicative valuation zero and passes. -/
theorem passing_group_at_each_component
    (vK : Valuation K ℤᵐ⁰) [vK.Compatible]
    (hKpos : 0 < additiveOrder vK (q : K))
    (hKodd : Sec5_GatedNormSoundness.IsOddInt (additiveOrder vK (q : K)))
    (h2 : additiveOrder vK (2 : K) = 0) (h2ne : (2 : K) ≠ 0)
    (hSquare : let c := gateParameter (q : K) (algebraMap G K (Algebra.norm G x))
      ∃ s t z : K, (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2) :
    ∀ l, ∃ i, ∀ j, v l (Y l i j) < 1 := by
  classical
  intro l
  by_contra! hfail
  obtain ⟨a, ha⟩ := gate_norm_of_failed_component e x q Y v hpos hodd hden hx l hfail
  let _ : FiniteDimensional K (L l) := EtaleNorm.localField_finiteDimensional K (L l)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Module.finrank_pos : 0 < Module.finrank K (L l)))
  apply no_square_witness_of_integral_multiple vK q _ _ hKpos hKodd h2 h2ne hSquare
  refine ⟨q ^ n * a, ?_⟩
  rw [ha, hn, pow_succ]
  change (q : K) ^ n * (q : K) * (a : K) = q * ((q : K) ^ n * (a : K))
  ring

end Components

/-- Restrict an element of the global algebra to one factor of its base change. -/
def atFactor (e : K ⊗[G] A ≃ₐ[K] ∀ i, L i) (l : ι) : A →+* L l :=
  (Pi.evalRingHom L l).comp (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)

/-- If the global gated norm has square witnesses, each local component of
the tensor algebra has a passing group. The inverse equations already imply
that every evaluated gate denominator is nonzero. -/
theorem gated_test_passes (e : K ⊗[G] A ≃ₐ[K] ∀ i, L i) (D : G)
    (Y B : I → J → A) (hB : ∀ i j, (algebraMap G A D + Y i j ^ 2) * B i j = 1)
    (q : 𝒪[K]) (hq : (q : K) = algebraMap G K D)
    (hbase : ∀ l, atFactor e l (algebraMap G A D) = (algebraMap 𝒪[K] 𝒪[L l] q : L l))
    (v : ∀ l, Valuation (L l) ℤᵐ⁰) [∀ l, (v l).Compatible]
    (hpos : ∀ l, 0 < additiveOrder (v l) (algebraMap 𝒪[K] 𝒪[L l] q : L l))
    (hodd : ∀ l, Sec5_GatedNormSoundness.IsOddInt
      (additiveOrder (v l) (algebraMap 𝒪[K] 𝒪[L l] q : L l)))
    (vK : Valuation K ℤᵐ⁰) [vK.Compatible]
    (hKpos : 0 < additiveOrder vK (q : K))
    (hKodd : Sec5_GatedNormSoundness.IsOddInt (additiveOrder vK (q : K)))
    (h2 : additiveOrder vK (2 : K) = 0) (h2ne : (2 : K) ≠ 0)
    (hs : let c := gateParameter D (gatedNorm D B)
      ∃ s t z : G, (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2) :
    ∀ l, ∃ i, ∀ j, v l (atFactor e l (Y i j)) < 1 := by
  refine passing_group_at_each_component e (gateComplement D B) q
    (fun l i j => atFactor e l (Y i j)) v hpos hodd ?_ ?_ vK hKpos hKodd h2 h2ne ?_
  · intro l i j hzero
    have h := congrArg (atFactor e l) (hB i j)
    simp only [map_add, map_mul, map_pow, map_one, hbase, hzero, zero_mul, zero_ne_one] at h
  · intro l
    have heval := map_gateComplement (atFactor e l) D Y B hB
    rw [hbase] at heval
    exact heval
  · obtain ⟨s, t, z, hh⟩ := hs
    refine ⟨algebraMap G K s, algebraMap G K t, algebraMap G K z, ?_⟩
    simpa [gateParameter, gatedNorm, hq, map_ofNat] using congrArg (algebraMap G K) hh

end TotallyRealH10.Sec5_LocalGate
