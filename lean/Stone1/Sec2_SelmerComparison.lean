import Stone1.ExternalInputs
import Mathlib

namespace Stone1.Sec2_SelmerComparison

open Stone1
open scoped BigOperators

/-- The prime field `𝔽₃`. -/
abbrev F3 : Type := ZMod 3

local instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The standard dot product on coordinate space over `𝔽₃`. -/
def dotProduct {V : Type*} [Fintype V] (x y : V → F3) : F3 :=
  ∑ v : V, x v * y v

/--
The abstract data in the Selmer comparison lemma.

`ev` is the joint evaluation map at the finite set `V` of tame primes,
`nu` is the valuation map for the second Selmer group, `kerDim_eq` is the
dimension form of `ker ν = ker ev`, and `orthDim` is the dimension form of
`im ν ⊆ (im ev)^⊥` obtained from Hilbert reciprocity.  `hilbert_reciprocity`
records the corresponding pointwise pairing vanishing.
-/
structure SelmerComparison (V S Sp : Type*)
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp] where
  ev : S →ₗ[F3] (V → F3)
  nu : Sp →ₗ[F3] (V → F3)
  kerDim_eq :
    Module.finrank F3 (LinearMap.ker ev) =
      Module.finrank F3 (LinearMap.ker nu)
  hilbert_reciprocity :
    ∀ s : S, ∀ s' : Sp, dotProduct (ev s) (nu s') = 0
  orthDim :
    Module.finrank F3 (LinearMap.range nu) +
        Module.finrank F3 (LinearMap.range ev) ≤ Fintype.card V

/-- The rank-nullity arithmetic underlying Lemma `lem:selmer-comp`. -/
private lemma selmer_comparison_arithmetic
    (dS dSp r k n j : ℕ)
    (hS : r + k = dS)
    (hSp : n + k = dSp)
    (horth : n + r ≤ j) :
    dSp ≤ dS + j - 2 * r := by
  omega

/--
Selmer comparison: if the evaluation kernels agree and the valuation image is
orthogonal to the evaluation image, then
`dim S(A') ≤ dim S(A) + j - 2 r₀`.
-/
theorem selmer_comparison
    {V S Sp : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp]
    (C : SelmerComparison V S Sp) :
    Module.finrank F3 Sp ≤
      Module.finrank F3 S + Fintype.card V -
        2 * Module.finrank F3 (LinearMap.range C.ev) := by
  have hS :
      Module.finrank F3 (LinearMap.range C.ev) +
        Module.finrank F3 (LinearMap.ker C.ev) =
        Module.finrank F3 S :=
    LinearMap.finrank_range_add_finrank_ker C.ev
  have hSp :
      Module.finrank F3 (LinearMap.range C.nu) +
        Module.finrank F3 (LinearMap.ker C.nu) =
        Module.finrank F3 Sp :=
    LinearMap.finrank_range_add_finrank_ker C.nu
  rw [← C.kerDim_eq] at hSp
  exact selmer_comparison_arithmetic
    (Module.finrank F3 S)
    (Module.finrank F3 Sp)
    (Module.finrank F3 (LinearMap.range C.ev))
    (Module.finrank F3 (LinearMap.ker C.ev))
    (Module.finrank F3 (LinearMap.range C.nu))
    (Fintype.card V)
    hS hSp C.orthDim

/-- Specialized arithmetic in the ray-class reduction: when `j = n_Sel + 1`
and `r₀ = n_Sel`, the comparison bound is at most one. -/
private lemma ray_class_arithmetic
    (dS dRho : ℕ)
    (h : dRho ≤ dS + (dS + 1) - 2 * dS) :
    dRho ≤ 1 := by
  omega

/--
The dimension estimate used in Proposition `prop:ray-class`: with
`j = n_Sel + 1` and `r₀ = n_Sel`, Selmer comparison gives
`dim S(ρ) ≤ 1`.
-/
theorem ray_class_selmer_dimension_bound
    {V S SRho : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup SRho] [Module F3 SRho] [FiniteDimensional F3 SRho]
    (C : SelmerComparison V S SRho)
    (hraw :
      Module.finrank F3 (LinearMap.range C.ev) =
        Module.finrank F3 S)
    (hj : Fintype.card V = Module.finrank F3 S + 1) :
    Module.finrank F3 SRho ≤ 1 := by
  have hle := selmer_comparison C
  rw [hraw, hj] at hle
  exact ray_class_arithmetic (Module.finrank F3 S) (Module.finrank F3 SRho) hle

/-- The exact one-dimensional conclusion: a nonzero Selmer class together with
the dimension bound `≤ 1` forces `dim S(ρ) = 1`. -/
theorem ray_class_reduction_to_one
    {V S SRho : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup SRho] [Module F3 SRho] [FiniteDimensional F3 SRho]
    (C : SelmerComparison V S SRho)
    (hraw :
      Module.finrank F3 (LinearMap.range C.ev) =
        Module.finrank F3 S)
    (hj : Fintype.card V = Module.finrank F3 S + 1)
    (hnonzero : 0 < Module.finrank F3 SRho) :
    Module.finrank F3 SRho = 1 := by
  have hle := ray_class_selmer_dimension_bound C hraw hj
  omega

/-- The condition `v_v(ρ) = 0` at every finite place above `6`. -/
def AwayFromSix (K : TotallyRealField) (x : K.carrier) : Prop :=
  ∀ w : K.Place,
    (K.ratPrime w = 2 ∨ K.ratPrime w = 3) → K.val w x = 0

/-- Exact marked `p_*`-fibre valuations `(1, 0, …, 0)`. -/
def MarkedFibreValuations (K : TotallyRealField) (E : MarkedCarrier K)
    (x : K.carrier) : Prop :=
  ∃ a : K.Place,
    K.ratPrime a = E.pStar ∧
      K.val a x = 1 ∧
        ∀ a' : K.Place,
          K.ratPrime a' = E.pStar → a' ≠ a → K.val a' x = 0

/-- The conclusion of the ray-class reduction for a chosen `ρ`. -/
def RayClassConclusion (K : TotallyRealField) (E : MarkedCarrier K)
    (rho : K.carrier) (selmerDim : ℕ) : Prop :=
  rho ≠ 0 ∧
    selmerDim = 1 ∧
      AwayFromSix K rho ∧
        MarkedFibreValuations K E rho

/--
Ray-class reduction: once the CRT/Chebotarev construction has produced `ρ`,
the Selmer comparison proves that its Selmer group has exact `𝔽₃`-dimension
one, while the marked valuations are unchanged.
-/
theorem ray_class_reduction
    {V S SRho : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup SRho] [Module F3 SRho] [FiniteDimensional F3 SRho]
    (K : TotallyRealField) (E : MarkedCarrier K)
    (C : SelmerComparison V S SRho)
    (hraw :
      Module.finrank F3 (LinearMap.range C.ev) =
        Module.finrank F3 S)
    (hj : Fintype.card V = Module.finrank F3 S + 1)
    (hnonzero : 0 < Module.finrank F3 SRho)
    {rho : K.carrier}
    (hrho : rho ≠ 0)
    (hSix : AwayFromSix K rho)
    (hMark : MarkedFibreValuations K E rho) :
    RayClassConclusion K E rho (Module.finrank F3 SRho) := by
  exact ⟨hrho, ray_class_reduction_to_one C hraw hj hnonzero, hSix, hMark⟩

/--
Existential form of the ray-class reduction, taking as input the `ρ` produced
by the CRT and Chebotarev construction from the proof.
-/
theorem exists_ray_class_reduction
    {V S SRho : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup SRho] [Module F3 SRho] [FiniteDimensional F3 SRho]
    (K : TotallyRealField) (E : MarkedCarrier K)
    (C : SelmerComparison V S SRho)
    (hraw :
      Module.finrank F3 (LinearMap.range C.ev) =
        Module.finrank F3 S)
    (hj : Fintype.card V = Module.finrank F3 S + 1)
    (hnonzero : 0 < Module.finrank F3 SRho)
    (hconstruction :
      ∃ rho : K.carrier,
        rho ≠ 0 ∧ AwayFromSix K rho ∧ MarkedFibreValuations K E rho) :
    ∃ rho : K.carrier,
      RayClassConclusion K E rho (Module.finrank F3 SRho) := by
  obtain ⟨rho, hrho, hSix, hMark⟩ := hconstruction
  exact ⟨rho, ray_class_reduction K E C hraw hj hnonzero hrho hSix hMark⟩

end Stone1.Sec2_SelmerComparison
