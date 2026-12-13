import TotallyRealH10.Wave4_FinalAssembly

/-!
# Wave 5 (Workstream 3A): elimination of `ResidualClassicalGlue.cmRankOne`

`Wave4_FinalAssembly.ResidualClassicalGlue` carries the field
`cmRankOne : ConcreteCMRankOne carrier` (Theorem 2.3: `[3]E_B(F)` has a `ℤ[ζ₃]`-basis
`P, Q = [ζ]P` on which `[ζ]` acts by `(a, b) ↦ (-b, a - b)`). This module derives it, for the
Step 1 carrier `E_B / F`, `F = K(√s, ζ₃)`, `B = ρ m₁ n₁ l₁`
(`Wave3_CarrierAndFrobenius.carrierOf`), from `External.ExternalInputs`, Mathlib and two
explicit residual hypotheses.

## What is proved

1. **Pure algebra** (`exists_eisenstein_generator`, `exists_cmBasis_three_smul`). A finitely
   generated abelian group `G` of rank `2` with an endomorphism `c`, `c² + c + 1 = 0`, whose
   torsion is killed by `3`, has `P ≠ 0` such that `(a, b) ↦ aP + b·c(P)` is a bijection
   `ℤ² → [3]G`. The proof makes the torsion-free group `[3]G` a module over
   `ℤ[ζ₃] = 𝓞 ℚ(ζ₃)`, which is a principal ideal domain
   (`IsCyclotomicExtension.Rat.three_pid`), so `[3]G` is free, of rank one by a count of
   `ℤ`-ranks.
2. **The CM relation** `[ζ]² + [ζ] + 1 = 0` on `E_B(F)` (`cm_relation`), and
   `ConcreteCMRankOne E ↔ (torsion of E_B(F) is killed by 3)` for a carrier of rank `2`
   (`concreteCMRankOne_iff_torsion`). The torsion condition is therefore necessary.
3. **Torsion at `3`** (`torsion_three_smul_eq_zero`). From the 3-isogeny Kummer map
   (`ExternalInputs`): `δ_φ(0, -B) = [B] ≠ 0` because `v_{(n₁)}(B) = 1`, hence
   `ker φ ∩ φ E_B(F) = 0` and the `3`-primary torsion is `ker φ`, killed by `3`.
4. **Torsion at `2`** (`two_torsion_free_carrierOf`). A point of order `2` has
   `(2x)³ = -2B²`, impossible at `(n₁)`, where `v(B) = 1` and `v(2) = 0`.
5. **The fields `carrier`, `ιb`, `basis`** of `ResidualClassicalGlue` and its instances
   (`fieldBasis`, `glueOfCarrier`): `carrier = carrierOf K s B hB pStar hp`, `ιb = Fin 4`,
   `basis` a `K`-basis of `K(√s, ζ₃)`.

## Main statements

* `cmRankOne_carrierOf`: `SelmerUpperBound → PrimeToSixTorsionFree → ConcreteCMRankOne`.
* `cmRankOne_carrierOf_of_rank`: the same from `finrank ℤ E_B(F) = 2`.
* `theorem_2_3_cmRankOne`: the existential form on top of
  `Wave3_CarrierAndFrobenius.carrier_and_frobenius`.
* `glueOfSelmer`, `theorem_1_1_of_selmer`: `ResidualClassicalGlue K` and Theorem 1.1 without the
  `cmRankOne` field.

## Residual hypotheses (for the integrator)

* `Wave3_CarrierAndFrobenius.SelmerUpperBound (carrierOf K s _ hB pStar hp)
  X.classical.kummerMap (zeta_eq K s)`: the Selmer bound `dim S(B) ≤ 2`, unchanged from Wave 3.
  A proof of it (sibling module `Wave5_SelmerAndFrobenius`) is passed as `hSel`.
* `PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp)`: `E_B(F)` has no point of prime order
  `p ≥ 5`. It is necessary (`primeToThreeTorsionFree_of_concreteCMRankOne`). The manuscript
  obtains it from the injectivity of prime-to-residue-characteristic torsion under reduction at
  places of good reduction, which neither Mathlib nor `External.ExternalInputs` provides.

No `sorry`, no `admit`, no `native_decide`, no custom `axiom`.
-/

set_option autoImplicit false

namespace TotallyRealH10.Wave5_CMRankOneElimination

open NumberField Polynomial

/-! ## 1. Pure algebra: `ℤ[ζ₃]`-modules of `ℤ`-rank two -/

section EisensteinModule

variable {L : Type*} [AddCommGroup L]

/-- The field `ℚ(ζ₃)`, whose ring of integers is `ℤ[ζ₃]`. -/
local notation "K" => CyclotomicField 3 ℚ

/-- The relation `c² + c + 1 = 0`, solved for `c²`. -/
theorem cm_sq_eq (c : L →+ L) (hc : ∀ x, c (c x) + c x + x = 0) (x : L) :
    c (c x) = -(c x) - x :=
  calc c (c x) = (c (c x) + c x + x) - c x - x := by abel
    _ = -(c x) - x := by rw [hc x]; abel

/-- **`P, [ζ]P` are `ℤ`-independent** for a non-torsion `P`: the norm form
`a² - ab + b²` of `ℤ[ζ₃]` is anisotropic. -/
theorem eisenstein_coords_eq_zero (c : L →+ L) (hc : ∀ x, c (c x) + c x + x = 0) {P : L}
    (hP : ∀ n : ℤ, n • P = 0 → n = 0) {a b : ℤ} (h : a • P + b • c P = 0) :
    a = 0 ∧ b = 0 := by
  have hcc := cm_sq_eq c hc P
  have key : (a ^ 2 - a * b + b ^ 2) • P =
      (a - b) • (a • P + b • c P) - b • c (a • P + b • c P) := by
    simp only [map_add, map_zsmul, hcc]
    module
  rw [h, map_zero, smul_zero, smul_zero, sub_zero] at key
  have h0 := hP _ key
  have hb : b = 0 := by
    have : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  subst hb
  have ha : a ^ 2 = 0 := by nlinarith
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp ha, rfl⟩

/-- **A torsion-free finitely generated `ℤ[ζ₃]`-module of `ℤ`-rank `2` is free of rank `1`.**
The module structure is given by an endomorphism `c` with `c² + c + 1 = 0`. The ring
`ℤ[ζ₃] = 𝓞 ℚ(ζ₃)` is a principal ideal domain (`IsCyclotomicExtension.Rat.three_pid`), so the
module is free; comparing `ℤ`-ranks gives rank one, and `{1, ζ₃}` is a `ℤ`-basis of `ℤ[ζ₃]`. -/
theorem exists_eisenstein_generator [Module.Finite ℤ L] [Module.IsTorsionFree ℤ L]
    (c : L →+ L) (hc : ∀ x, c (c x) + c x + x = 0) (hrank : Module.finrank ℤ L = 2) :
    ∃ P : L, ∀ x : L, ∃ a b : ℤ, x = a • P + b • c P := by
  classical
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  obtain ⟨pb, hgen, hdim⟩ : ∃ pb : PowerBasis ℤ (𝓞 K), pb.gen = hζ.toInteger ∧ pb.dim = 2 :=
    ⟨hζ.integralPowerBasis, hζ.integralPowerBasis_gen, by
      rw [hζ.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three]⟩
  have hmin : minpoly ℤ pb.gen = X ^ 2 + X + 1 := by
    rw [hgen, ← cyclotomic_three, cyclotomic_eq_minpoly hζ (by norm_num)]
    exact (minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K) K) hζ.toInteger).symm
  let cL : Module.End ℤ L := c.toIntLinearMap
  have hcL : aeval cL (minpoly ℤ pb.gen) = 0 := by
    have h1 : aeval cL (X ^ 2 + X + 1 : ℤ[X]) = cL ^ 2 + cL + 1 := by simp
    rw [hmin, h1]
    ext x
    simpa [pow_two, cL] using hc x
  let f : 𝓞 K →ₐ[ℤ] Module.End ℤ L := pb.lift cL hcL
  have hfη : f pb.gen = cL := pb.lift_gen cL hcL
  let : Module (𝓞 K) L := Module.compHom L (f : 𝓞 K →+* Module.End ℤ L)
  have hsmul : ∀ (r : 𝓞 K) (x : L), r • x = f r x := fun _ _ => rfl
  have hint : ∀ (n : ℤ) (x : L), (n : 𝓞 K) • x = n • x := fun n x =>
    Int.cast_smul_eq_zsmul (𝓞 K) n x
  have : Module.IsTorsionFree (𝓞 K) L := Module.IsTorsionFree.of_smul_eq_zero fun r x hrx => by
    by_contra! h
    obtain ⟨hr, hx⟩ := h
    have hmem : ((Ideal.absNorm (Ideal.span {r}) : ℕ) : 𝓞 K) ∈ Ideal.span {r} :=
      Ideal.absNorm_mem _
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have hn : Ideal.absNorm (Ideal.span {r}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact hr
    have h0 : (Ideal.absNorm (Ideal.span {r}) : ℤ) • x = 0 := by
      rw [← hint, Int.cast_natCast, ← ht, mul_smul, hrx, smul_zero]
    exact hx ((smul_eq_zero_iff_right (by exact_mod_cast hn)).mp h0)
  have : Module.Finite (𝓞 K) L := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) L
  have : Module.Free (𝓞 K) L := inferInstance
  have h2 : Module.finrank ℤ (𝓞 K) = 2 := by rw [pb.finrank, hdim]
  have h1 : Module.finrank (𝓞 K) L = 1 := by
    have := Module.finrank_mul_finrank ℤ (𝓞 K) L
    rw [h2, hrank] at this
    omega
  let bas : Module.Basis Unit (𝓞 K) L := Module.basisUnique Unit h1
  have hη : pb.gen • bas () = c (bas ()) := by rw [hsmul, hfη]; rfl
  refine ⟨bas (), fun x => ?_⟩
  have hx : x = bas.repr x () • bas () := by simpa using (bas.sum_repr x).symm
  obtain ⟨g, hgdeg, hg⟩ := pb.exists_eq_aeval (bas.repr x ())
  rw [hdim] at hgdeg
  obtain ⟨b', a', hga⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
  refine ⟨a', b', ?_⟩
  calc x = bas.repr x () • bas () := hx
    _ = ((b' : 𝓞 K) * pb.gen + (a' : 𝓞 K)) • bas () := by rw [hg, hga]; simp
    _ = a' • bas () + b' • c (bas ()) := by rw [add_smul, mul_smul, hη, hint, hint, add_comm]

/-- **The exact algebraic passage.** Let `G` be a finitely generated abelian group of rank `2`
with an endomorphism `c` satisfying `c² + c + 1 = 0`, whose torsion is killed by `3`. Then
`[3]G` is free of rank one over `ℤ[ζ₃]`: there is `P ≠ 0` such that `(a, b) ↦ aP + b·c(P)` is a
bijection `ℤ² → [3]G`. -/
theorem exists_cmBasis_three_smul {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (c : G →+ G) (hc : ∀ x, c (c x) + c x + x = 0) (hrank : Module.finrank ℤ G = 2)
    (htors : ∀ x : G, IsOfFinAddOrder x → (3 : ℕ) • x = 0) :
    ∃ P : G, P ≠ 0 ∧ Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • c P) ∧
      ∀ S : G, (∃ T : G, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • c P = S := by
  let Λ : AddSubgroup G := (nsmulAddMonoidHom (α := G) 3).range
  -- `Λ = [3]G` has no torsion
  have hnt : ∀ x ∈ Λ, ∀ n : ℤ, n • x = 0 → n = 0 ∨ x = 0 := by
    rintro x ⟨T, rfl⟩ n hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      apply htors
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n.natAbs * 3, Nat.mul_pos (Int.natAbs_pos.mpr h0) (by norm_num), ?_⟩
      rw [mul_nsmul']
      exact natAbs_nsmul_eq_zero.mpr hn
  have : Module.IsTorsionFree ℤ Λ := Module.IsTorsionFree.of_smul_eq_zero fun n x hx =>
    (hnt x.1 x.2 n (by simpa using congrArg Subtype.val hx)).imp id Subtype.ext
  let f : G →ₗ[ℤ] Λ := (nsmulAddMonoidHom (α := G) 3).rangeRestrict.toIntLinearMap
  have hf : Function.Surjective f := AddMonoidHom.rangeRestrict_surjective _
  have : Module.Finite ℤ Λ := Module.Finite.of_surjective f hf
  have hrankΛ : Module.finrank ℤ Λ = 2 := by
    have hker : LinearMap.ker f ≤ Submodule.torsion ℤ G := by
      intro x hx
      rw [Submodule.mem_torsion_iff]
      refine ⟨⟨3, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
      have h3 : (3 : ℕ) • x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      change (3 : ℤ) • x = 0
      exact_mod_cast h3
    rw [← (f.quotKerEquivOfSurjective hf).finrank_eq, finrank_quotient_eq_of_le_torsion hker,
      hrank]
  -- the endomorphism restricts to `Λ`
  let cΛ : Λ →+ Λ := (c.comp Λ.subtype).codRestrict Λ (fun x => by
    obtain ⟨T, hT⟩ := x.2
    exact ⟨c T, by rw [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, ← hT]; simp⟩)
  have hcΛ : ∀ x : Λ, cΛ (cΛ x) + cΛ x + x = 0 := fun x => Subtype.ext (hc x.1)
  obtain ⟨P₀, hgen⟩ := exists_eisenstein_generator cΛ hcΛ hrankΛ
  have hP0 : P₀ ≠ 0 := by
    rintro rfl
    have h0 : ∀ x : Λ, x = 0 := fun x => by
      obtain ⟨a, b, h⟩ := hgen x
      simpa using h
    have : Subsingleton Λ := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hrankΛ
    omega
  have hPnt : ∀ n : ℤ, n • P₀.1 = 0 → n = 0 := fun n hn =>
    (hnt _ P₀.2 n hn).resolve_right (fun h => hP0 (Subtype.ext h))
  refine ⟨P₀.1, fun h => hP0 (Subtype.ext h), ?_, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : (a - a') • P₀.1 + (b - b') • c P₀.1 = 0 := by
      have h'' : a • P₀.1 + b • c P₀.1 = a' • P₀.1 + b' • c P₀.1 := h
      rw [sub_smul, sub_smul]
      rw [← sub_eq_zero] at h''
      rw [← h'']
      abel
    obtain ⟨h1, h2⟩ := eisenstein_coords_eq_zero c hc hPnt h'
    exact Prod.ext (by simpa using sub_eq_zero.mp h1) (by simpa using sub_eq_zero.mp h2)
  · obtain ⟨a, b, h⟩ := hgen ⟨S, hS⟩
    exact ⟨(a, b), (congrArg Subtype.val h).symm⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact Λ.add_mem (Λ.zsmul_mem P₀.2 a) (Λ.zsmul_mem (cΛ P₀).2 b)

/-- **Torsion killed by `3`.** If `φ = 1 - c` satisfies `ker φ ∩ im φ = 0` and there is no
`p`-torsion for primes `p ≠ 3`, then every torsion element is killed by `3` (in fact by `φ`). -/
theorem three_smul_eq_zero_of_isOfFinAddOrder {G : Type*} [AddCommGroup G] (c : G →+ G)
    (hc : ∀ x, c (c x) + c x + x = 0)
    (hker : ∀ x y : G, x = y - c y → x - c x = 0 → x = 0)
    (hp : ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ x : G, p • x = 0 → x = 0) :
    ∀ x : G, IsOfFinAddOrder x → (3 : ℕ) • x = 0 := by
  -- `φ x = 0` implies `3x = 0`
  have hfix : ∀ x : G, x - c x = 0 → (3 : ℕ) • x = 0 := by
    intro x h
    have e : c x = x := (sub_eq_zero.mp h).symm
    have h3 := hc x
    rw [e, e] at h3
    calc (3 : ℕ) • x = x + x + x := by abel
      _ = 0 := h3
  -- `φ² = -3c`
  have hphi2 : ∀ x : G, (x - c x) - c (x - c x) = -(c ((3 : ℕ) • x)) := by
    intro x
    rw [map_sub, map_nsmul, cm_sq_eq c hc x]
    abel
  -- `3^k x = 0` implies `φ x = 0`
  have hpow : ∀ (k : ℕ) (x : G), (3 ^ k : ℕ) • x = 0 → x - c x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [pow_zero, one_nsmul] at hx
      rw [hx, map_zero, sub_zero]
    | succ k ih =>
      intro x hx
      have hy : (3 ^ k : ℕ) • ((x - c x) - c (x - c x)) = 0 := by
        rw [hphi2, smul_neg, ← map_nsmul, ← mul_nsmul, ← pow_succ', hx, map_zero, neg_zero]
      have hy0 := hker _ (x - c x) rfl (ih _ hy)
      exact hker _ x rfl hy0
  -- prime-to-`3` multiples act injectively
  have hcop : ∀ m : ℕ, ¬ 3 ∣ m → ∀ y : G, m • y = 0 → y = 0 := by
    intro m
    refine Nat.recOnMul (motive := fun m => ¬ 3 ∣ m → ∀ y : G, m • y = 0 → y = 0)
      ?_ ?_ ?_ ?_ m
    · intro h; exact absurd (dvd_zero 3) h
    · intro _ y hy; simpa using hy
    · intro p hpp h3 y hy
      exact hp p hpp (fun h => h3 (h ▸ dvd_rfl)) y hy
    · intro a b iha ihb hab y hy
      rw [mul_nsmul] at hy
      exact iha (fun h => hab (h.mul_right b)) y
        (ihb (fun h => hab (h.mul_left a)) _ hy)
  intro x hx
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
  rw [mul_nsmul] at hnx
  exact hfix x (hpow k x (hcop m hm _ hnx))

end EisensteinModule

/-! ## 2. The marked carrier: CM relation, torsion, and `ConcreteCMRankOne` -/

section Carrier

open Sec2_MarkedCurvePoints Sec3_MarkedDetection Wave3_CarrierAndFrobenius
open WeierstrassCurve.Affine
open scoped Classical

variable {K' : TotallyRealField} (E : MarkedCarrier K')

/-- **Residual torsion hypothesis (weak form).** `E_B(F)` has no point of prime order `p ≠ 3`. -/
def PrimeToThreeTorsionFree : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ P : E.points, p • P = 0 → P = 0

/-- **Residual torsion hypothesis (minimal form).** `E_B(F)` has no point of prime order
`p ≥ 5`. For the Step 1 carrier the primes `2` and `3` are handled in this file
(`two_torsion_free_carrierOf`, `torsion_three_smul_eq_zero`); the remaining statement is the
classical injectivity of prime-to-`p` torsion under reduction at two places of good reduction,
which Mathlib does not have. -/
def PrimeToSixTorsionFree : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ P : E.points, p • P = 0 → P = 0

/-- `ConcreteCMRankOne` forces the torsion of `E_B(F)` to be killed by `3`: the residual
torsion hypothesis cannot be dropped. -/
theorem three_smul_eq_zero_of_concreteCMRankOne (h : ConcreteCMRankOne E) :
    ∀ R : E.points, IsOfFinAddOrder R → (3 : ℕ) • R = 0 := by
  obtain ⟨P, Q, -, hinj, himg, -⟩ := h
  intro R hR
  obtain ⟨n, hn, hnR⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hR
  obtain ⟨⟨a, b⟩, hab⟩ := (himg ((3 : ℕ) • R)).mp ⟨R, rfl⟩
  have h0 : (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ((n : ℤ) * a, (n : ℤ) * b) =
      (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) (0, 0) := by
    change ((n : ℤ) * a) • P + ((n : ℤ) * b) • Q = (0 : ℤ) • P + (0 : ℤ) • Q
    rw [mul_smul, mul_smul, ← smul_add]
    change (n : ℤ) • (a • P + b • Q) = _
    rw [hab, natCast_zsmul, smul_comm, hnR, smul_zero, zero_smul, zero_smul, add_zero]
  have h1 := hinj h0
  have ha : a = 0 := by
    have := congrArg Prod.fst h1
    simpa [hn.ne'] using this
  have hb : b = 0 := by
    have := congrArg Prod.snd h1
    simpa [hn.ne'] using this
  rw [← hab, ha, hb]
  simp

/-- `ConcreteCMRankOne` implies both residual torsion hypotheses. -/
theorem primeToThreeTorsionFree_of_concreteCMRankOne (h : ConcreteCMRankOne E) :
    PrimeToThreeTorsionFree E := by
  intro p hp hp3 R hR
  have h3 := three_smul_eq_zero_of_concreteCMRankOne E h R
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, hR⟩)
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hR) (addOrderOf_dvd_of_nsmul_eq_zero h3)
  rw [(Nat.coprime_primes hp Nat.prime_three).mpr hp3] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

variable [CharZero E.F]

/-- **The CM relation `[ζ]² + [ζ] + 1 = 0` on `E_B(F)`.** -/
theorem cm_relation (hz : E.zeta ^ 2 + E.zeta + 1 = 0) (P : E.points) : cm E hz (cm E hz P) + cm E hz P + P = 0 := by
  rw [add_assoc, add_comm (cm E hz P) P, cm_add_rotate E hz P, add_neg_cancel]

/-- **`ConcreteCMRankOne` from rank two and torsion killed by `3`.** Pure algebra over
`ℤ[ζ₃]` (`exists_cmBasis_three_smul`); the basis is `P, Q = [ζ]P`. -/
theorem concreteCMRankOne_of_rank_two (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    [Module.Finite ℤ E.points]
    (hrank : Module.finrank ℤ E.points = 2)
    (htors : ∀ P : E.points, IsOfFinAddOrder P → (3 : ℕ) • P = 0) :
    ConcreteCMRankOne E := by
  obtain ⟨P, hP, hinj, himg⟩ :=
    exists_cmBasis_three_smul (cm E hz) (cm_relation E hz) hrank htors
  refine ⟨P, cm E hz P, hP, hinj, himg, fun a b => ?_⟩
  rw [cm_coordinates_iff E hz, map_add, map_zsmul, map_zsmul,
    cm_sq_eq (cm E hz) (cm_relation E hz) P]
  module

/-- For a carrier of Mordell–Weil rank `2`, `ConcreteCMRankOne` is **equivalent** to the
torsion of `E_B(F)` being killed by `3`. -/
theorem concreteCMRankOne_iff_torsion (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    [Module.Finite ℤ E.points]
    (hrank : Module.finrank ℤ E.points = 2) :
    ConcreteCMRankOne E ↔ ∀ P : E.points, IsOfFinAddOrder P → (3 : ℕ) • P = 0 :=
  ⟨three_smul_eq_zero_of_concreteCMRankOne E, concreteCMRankOne_of_rank_two E hz hrank⟩

/-- `-(0, 0) = (0, -B)`. -/
theorem neg_kernelPointZeroY : -kernelPointZeroY E = kernelPointNegB E := by
  refine (Point.neg_some (model_nonsingular E.B_ne_zero (by simp) :
    E.curve.toAffine.Nonsingular 0 0)).trans ?_
  change Point.some _ _ _ = Point.some _ _ _
  rw [Point.some.injEq]
  exact ⟨rfl, by simp [negY, model]⟩

/-- `ker φ ∩ im φ = 0` as soon as `(0, -B) ∉ φ E_B(F)`. -/
theorem phi_ker_inf_range (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (hT : kernelPointNegB E ∉ (phi E hz).range) :
    ∀ x y : E.points, x = y - cm E hz y → x - cm E hz x = 0 → x = 0 := by
  intro x y hxy hx
  have hxker : x ∈ (phi E hz).ker := hx
  rcases (phi_ker_iff E hz x).mp hxker with h | h | h
  · exact h
  · exfalso
    apply hT
    refine ⟨-y, ?_⟩
    change -y - cm E hz (-y) = _
    rw [map_neg, ← neg_kernelPointZeroY, ← h, hxy]
    abel
  · exfalso
    apply hT
    exact ⟨y, by rw [← h, hxy]; rfl⟩

/-- **The torsion of `E_B(F)` is killed by `3`**, from the 3-isogeny Kummer map
(`External.ThreeIsogenyKummerMap`), the nonvanishing `δ_φ(0, -B) = [B] ≠ 0` and the absence of
prime-to-`3` torsion. The `3`-primary torsion is exactly `ker φ = {O, (0, 0), (0, -B)}`. -/
theorem torsion_three_smul_eq_zero (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    (hK : External.ThreeIsogenyKummerMap)
    (hδ : kummerHom E hK hz (kernelPointNegB E) ≠ 0) (hp : PrimeToThreeTorsionFree E) :
    ∀ P : E.points, IsOfFinAddOrder P → (3 : ℕ) • P = 0 :=
  three_smul_eq_zero_of_isOfFinAddOrder (cm E hz) (cm_relation E hz)
    (phi_ker_inf_range E hz (fun h => hδ ((kummerHom_eq_zero_iff E hK hz _).mpr h))) hp

/-- **`ConcreteCMRankOne` from the rank, the Kummer class of `(0, -B)` and prime-to-`3`
torsion-freeness.** -/
theorem concreteCMRankOne_of_kummer (hz : E.zeta ^ 2 + E.zeta + 1 = 0)
    [Module.Finite ℤ E.points]
    (hK : External.ThreeIsogenyKummerMap) (hrank : Module.finrank ℤ E.points = 2)
    (hδ : kummerHom E hK hz (kernelPointNegB E) ≠ 0) (hp : PrimeToThreeTorsionFree E) :
    ConcreteCMRankOne E :=
  concreteCMRankOne_of_rank_two E hz hrank (torsion_three_smul_eq_zero E hz hK hδ hp)

end Carrier

/-! ## 3. The Step 1 carrier `E_B / K(√s, ζ₃)`: torsion at `2` and `3`, basis, glue -/

section Valuations

open IsDedekindDomain Wave3_CarrierAndFrobenius

variable {F : Type} [Field F] [NumberField F] {pStar C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 F}

/-- `v_{(n₁)}(B) = 1` for `B = ρ m₁ n₁ l₁`. -/
theorem valuation_B_at_n (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁) :
    (placeOf n₁ hT.prime_n).valuation F ((ρ * m₁ * n₁ * l₁ : 𝓞 F) : F) =
      WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
  set wn := placeOf n₁ hT.prime_n
  have hρn : wn.valuation F (ρ : F) = 1 := valuation_eq_one_of_not_mem wn hT.rho_unit.2.1
  have hnn : wn.valuation F (n₁ : F) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    valuation_placeOf_self n₁ hT.prime_n
  have hmn : wn.valuation F (m₁ : F) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_m hT.ne_mn.symm)
  have hln : wn.valuation F (l₁ : F) = 1 :=
    valuation_eq_one_of_not_mem wn (not_mem_span_of_ne hT.prime_n hT.prime_l hT.ne_nl)
  push_cast
  simp only [map_mul, hρn, hmn, hnn, hln, one_mul, mul_one]

/-- `v_{(n₁)}(2) = 0`: `2 ∣ C` and `n₁ ≡ 1 (mod C)`. -/
theorem valuation_two_at_n (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁) (h2C : 2 ∣ C) :
    (placeOf n₁ hT.prime_n).valuation F (2 : F) = 1 := by
  have hmax := span_isMaximal_of_prime_norm hT.prime_n
  have h2n : (2 : 𝓞 F) ∉ (placeOf n₁ hT.prime_n).asIdeal := by
    intro h
    have hC : (C : 𝓞 F) ∈ Ideal.span {n₁} := by
      obtain ⟨c, rfl⟩ := h2C
      push_cast
      exact Ideal.mul_mem_right _ _ h
    exact not_mem_of_unit_residue hmax.ne_top hC hT.res_n isCoprime_one_left
      (Ideal.mem_span_singleton_self _)
  have h2 : ((2 : 𝓞 F) : F) = 2 := map_ofNat (algebraMap (𝓞 F) F) 2
  rw [← h2]
  exact valuation_eq_one_of_not_mem (placeOf n₁ hT.prime_n) h2n

/-- The square of a uniformizer value is not a cube in the value group `ℤ`. -/
theorem withZero_cube_ne (t : WithZero (Multiplicative ℤ)) :
    t ^ 3 ≠ (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_pow (by norm_num)]
    exact (pow_ne_zero 2 WithZero.coe_ne_zero).symm
  · obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp ht
    rw [← WithZero.coe_pow, ← WithZero.coe_pow, Ne, WithZero.coe_inj]
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
    omega

end Valuations

section TwoTorsion

open IsDedekindDomain Sec2_MarkedCurvePoints WeierstrassCurve.Affine
open scoped Classical

variable {K' : TotallyRealField} (E : MarkedCarrier K') [NumberField E.F]

/-- **No `2`-torsion.** A point of order `2` on `y² + By = x³` has `(2x)³ = -2B²`; this is
impossible if some finite place `w ∤ 2` has `w(B) = 1`. -/
theorem two_torsion_free_of_valuation (w : HeightOneSpectrum (𝓞 E.F))
    (hB : w.valuation E.F E.B = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
    (h2 : w.valuation E.F (2 : E.F) = 1) : ∀ P : E.points, (2 : ℕ) • P = 0 → P = 0 := by
  intro P hP
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_nsmul] at hP
      exact eq_neg_of_add_eq_zero_left hP
    have hy0 := (Point.some.inj (hneg.trans (Point.neg_some h))).2
    have hy : 2 * y + E.B = 0 := by
      have : y = -y - E.B := by simpa [negY, MarkedCarrier.curve] using hy0
      linear_combination this
    have heq := (model_equation E.B x y).mp h.1
    have key : (2 * x) ^ 3 = -(2 * E.B ^ 2) := by
      linear_combination (-8) * heq + (4 * y + 2 * E.B) * hy
    have hL : w.valuation E.F ((2 * x) ^ 3) = w.valuation E.F (2 * x) ^ 3 := map_pow _ _ _
    have hR : w.valuation E.F (-(2 * E.B ^ 2)) =
        (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ 2 := by
      rw [Valuation.map_neg, map_mul, map_pow, h2, hB, one_mul]
    exact withZero_cube_ne _ (hL.symm.trans ((congrArg (w.valuation E.F) key).trans hR))

end TwoTorsion

section Concrete

open Sec2_FieldSetupGenuine Sec2_MarkedCurvePoints Sec3_MarkedDetection
open Wave3_CarrierAndFrobenius Wave3_SquaringAndRecognition
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (s : ℕ)
  [Fact (¬ IsSquare (s : K))]

/-- **`δ_φ(0, -B) = [B] ≠ 0`** on the Step 1 carrier: `v_{(n₁)}(B) = 1`. Hence
`(0, -B) ∉ φ E_B(F)` and the `3`-primary torsion of `E_B(F)` is `ker φ`. -/
theorem kummerHom_kernelPointNegB_ne_zero (X : External.ExternalInputs) {pStar : ℕ}
    (hp : pStar.Prime) {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)}
    (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0) :
    kummerHom (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s)
      (kernelPointNegB (carrierOf K s _ hB pStar hp)) ≠ 0 := by
  have hTval : (kummerUnit (carrierOf K s _ hB pStar hp)
      (kernelPointNegB (carrierOf K s _ hB pStar hp)) : FF K s) =
      -((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) := by
    change (if -((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) = 0 then _ else _) = _
    simp only [neg_eq_zero, hB, ↓reduceIte]
  have h1 : cubeClassValuation (placeOf n₁ hT.prime_n)
      (kummerHom (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s)
        (kernelPointNegB (carrierOf K s _ hB pStar hp))) = 1 := by
    rw [kummerHom_apply, cubeClassValuation_of_value _ _ 1]
    · simp
    · rw [hTval, Valuation.map_neg]
      exact valuation_B_at_n hT
  intro h0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **No `2`-torsion on the Step 1 carrier.** -/
theorem two_torsion_free_carrierOf {pStar : ℕ} (hp : pStar.Prime) {C k : ℕ}
    {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁) (h2C : 2 ∣ C)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0) :
    ∀ P : (carrierOf K s _ hB pStar hp).points, (2 : ℕ) • P = 0 → P = 0 :=
  two_torsion_free_of_valuation (carrierOf K s _ hB pStar hp) (placeOf n₁ hT.prime_n)
    (valuation_B_at_n hT) (valuation_two_at_n hT h2C)

/-- On the Step 1 carrier the minimal residual torsion hypothesis implies the weak one. -/
theorem primeToThreeTorsionFree_carrierOf {pStar : ℕ} (hp : pStar.Prime) {C k : ℕ}
    {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁) (h2C : 2 ∣ C)
    (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (hTors : PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp)) :
    PrimeToThreeTorsionFree (carrierOf K s _ hB pStar hp) := by
  intro p hpp hp3 P hP
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hpp
  have h2 := hpp.two_le
  rcases (by omega : p = 2 ∨ 5 ≤ p) with rfl | h5
  · exact two_torsion_free_carrierOf K s hp hT h2C hB P hP
  · exact hTors p hpp h5 P hP

/-- **Theorem 2.3, `ConcreteCMRankOne` from the rank.** On the Step 1 carrier, Mordell–Weil
and the Kummer map (both from `External.ExternalInputs`), the rank `finrank ℤ E_B(F) = 2`
and the absence of `p`-torsion for primes `p ≥ 5` give the `ℤ[ζ₃]`-basis `P, [ζ]P` of
`[3]E_B(F)`. -/
theorem cmRankOne_carrierOf_of_rank (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (h2C : 2 ∣ C) (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (hrank : Module.finrank ℤ (carrierOf K s _ hB pStar hp).points = 2)
    (hTors : PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp)) :
    ConcreteCMRankOne (carrierOf K s _ hB pStar hp) := by
  have hell : (External.markedCurve ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s)).IsElliptic :=
    model_isElliptic hB
  have hMW : Module.Finite ℤ (carrierOf K s _ hB pStar hp).points :=
    X.classical.mordellWeil (FF K s) (External.markedCurve _)
  exact concreteCMRankOne_of_kummer (carrierOf K s _ hB pStar hp) (zeta_eq K s)
    X.classical.kummerMap hrank (kummerHom_kernelPointNegB_ne_zero K s X hp hT hB)
    (primeToThreeTorsionFree_carrierOf K s hp hT h2C hB hTors)

/-- **Theorem 2.3, `ConcreteCMRankOne` from the Selmer bound.** The two residual hypotheses
are `Wave3_CarrierAndFrobenius.SelmerUpperBound` (Lemma 2.1 / Proposition 2.2) and
`PrimeToSixTorsionFree`. -/
theorem cmRankOne_carrierOf (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (h2C : 2 ∣ C) (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp))
    (hρ : T.rho = (ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s))
    (hTors : PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp)) :
    ConcreteCMRankOne (carrierOf K s _ hB pStar hp) :=
  cmRankOne_carrierOf_of_rank K s X hp hT h2C hB
    (step2_rank_two K s X hp hT hB T hρ hm hn hSel) hTors

/-- **Theorem 2.3 with its `ConcreteCMRankOne` conclusion, for a prime `p_* > [F:ℚ] + 1`.**
ABHS gives the terminal triple, `B = ρ m₁ n₁ l₁` and the single-place mark; under the Selmer
bound and the residual torsion hypothesis, `[3]E_B(F)` has the `ℤ[ζ₃]`-basis `P, [ζ]P`. -/
theorem theorem_2_3_cmRankOne (X : External.ExternalInputs) (pStar : ℕ) (hp : pStar.Prime)
    (hbig : Module.finrank ℚ (FF K s) + 1 < pStar) :
    ∃ (ρ m₁ n₁ l₁ : 𝓞 (FF K s)) (C k : ℕ)
      (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0),
      C = 54 * pStar * (Algebra.norm ℤ ρ).natAbs ∧
      TerminalTripleSpec pStar C k ρ m₁ n₁ l₁ ∧
      SinglePlaceMark (carrierOf K s _ hB pStar hp) ∧
      (SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s) →
        PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp) →
        ConcreteCMRankOne (carrierOf K s _ hB pStar hp)) := by
  obtain ⟨ρ, m₁, n₁, l₁, C, k, hB, hC, -, hT, hMark, ⟨T, hTρ, hTm, hTn, -, -⟩, -, -⟩ :=
    carrier_and_frobenius K s X pStar hp hbig
  have h2C : 2 ∣ C := ⟨27 * pStar * (Algebra.norm ℤ ρ).natAbs, by rw [hC]; ring⟩
  exact ⟨ρ, m₁, n₁, l₁, C, k, hB, hC, hT, hMark, fun hSel hTors =>
    cmRankOne_carrierOf K s X hp hT h2C hB T hTρ hTm hTn hSel hTors⟩

/-! ### The `carrier`, `basis` and `cmRankOne` fields of `ResidualClassicalGlue` -/

/-- A `K`-basis of `F = K(√s, ζ₃)`, indexed by `Fin 4` (`[F : K] = 4`). -/
noncomputable def fieldBasis : Module.Basis (Fin 4) K (FF K s) :=
  Module.finBasisOfFinrankEq K (FF K s) (finrank_FF K s)

/-- **`ResidualClassicalGlue` from the carrier `E_B / K(√s, ζ₃)`.** The fields `carrier`,
`ιb`, `basis` and the instances are constructed here; `cmRankOne` is supplied by
`cmRankOne_carrierOf`. -/
noncomputable def glueOfCarrier (B : FF K s) (hB : B ≠ 0) (pStar : ℕ) (hp : pStar.Prime)
    (hCM : ConcreteCMRankOne (carrierOf K s B hB pStar hp))
    (hTG : ∀ P Q : (carrierOf K s B hB pStar hp).points,
      CMBasis (carrierOf K s B hB pStar hp) P Q →
        TubeGateSquaringPremise (carrierOf K s B hB pStar hp) (fieldBasis K s) P Q)
    (hRec : ∀ P Q : (carrierOf K s B hB pStar hp).points,
      CMBasis (carrierOf K s B hB pStar hp) P Q →
        RecognitionPremise (carrierOf K s B hB pStar hp) (fieldBasis K s) P) :
    Wave4_FinalAssembly.ResidualClassicalGlue K where
  carrier := carrierOf K s B hB pStar hp
  ιb := Fin 4
  basis := fieldBasis K s
  cmRankOne := hCM
  tubeGate := hTG
  recognition := hRec

/-- **`ResidualClassicalGlue` without the `cmRankOne` field.** For the Step 1 carrier the glue
is built from the Selmer bound, the residual torsion hypothesis and the two remaining bridge
premises (Theorem 6.2 and Theorem 7.1). -/
noncomputable def glueOfSelmer (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (h2C : 2 ∣ C) (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp))
    (hρ : T.rho = (ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s))
    (hTors : PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp))
    (hTG : ∀ P Q : (carrierOf K s _ hB pStar hp).points,
      CMBasis (carrierOf K s _ hB pStar hp) P Q →
        TubeGateSquaringPremise (carrierOf K s _ hB pStar hp) (fieldBasis K s) P Q)
    (hRec : ∀ P Q : (carrierOf K s _ hB pStar hp).points,
      CMBasis (carrierOf K s _ hB pStar hp) P Q →
        RecognitionPremise (carrierOf K s _ hB pStar hp) (fieldBasis K s) P) :
    Wave4_FinalAssembly.ResidualClassicalGlue K :=
  glueOfCarrier K s _ hB pStar hp
    (cmRankOne_carrierOf K s X hp hT h2C hB T hρ hm hn hSel hTors) hTG hRec

/-- **Theorem 1.1 with `cmRankOne` eliminated.** For a totally real `K`, from
`External.ExternalInputs`, the Selmer bound, the residual torsion hypothesis and the bridge
premises of Theorems 6.2 and 7.1 on the Step 1 carrier. -/
theorem theorem_1_1_of_selmer (X : External.ExternalInputs) {pStar : ℕ} (hp : pStar.Prime)
    {C k : ℕ} {ρ m₁ n₁ l₁ : 𝓞 (FF K s)} (hT : TerminalTripleSpec pStar C k ρ m₁ n₁ l₁)
    (h2C : 2 ∣ C) (hB : ((ρ * m₁ * n₁ * l₁ : 𝓞 (FF K s)) : FF K s) ≠ 0)
    (T : TerminalPrimeTriple (ofNumberField K) (carrierOf K s _ hB pStar hp))
    (hρ : T.rho = (ρ : FF K s)) (hm : T.m1 = (m₁ : FF K s)) (hn : T.n1 = (n₁ : FF K s))
    (hSel : SelmerUpperBound (carrierOf K s _ hB pStar hp) X.classical.kummerMap (zeta_eq K s))
    (hTors : PrimeToSixTorsionFree (carrierOf K s _ hB pStar hp))
    (hTG : ∀ P Q : (carrierOf K s _ hB pStar hp).points,
      CMBasis (carrierOf K s _ hB pStar hp) P Q →
        TubeGateSquaringPremise (carrierOf K s _ hB pStar hp) (fieldBasis K s) P Q)
    (hRec : ∀ P Q : (carrierOf K s _ hB pStar hp).points,
      CMBasis (carrierOf K s _ hB pStar hp) P Q →
        RecognitionPremise (carrierOf K s _ hB pStar hp) (fieldBasis K s) P) :
    External.Theorem1_1_Statement K :=
  Wave4_FinalAssembly.theorem_1_1_master X
    (glueOfSelmer K s X hp hT h2C hB T hρ hm hn hSel hTors hTG hRec)

end Concrete

#print axioms exists_eisenstein_generator
#print axioms exists_cmBasis_three_smul
#print axioms three_smul_eq_zero_of_isOfFinAddOrder
#print axioms concreteCMRankOne_iff_torsion
#print axioms concreteCMRankOne_of_kummer
#print axioms primeToThreeTorsionFree_of_concreteCMRankOne
#print axioms two_torsion_free_of_valuation
#print axioms kummerHom_kernelPointNegB_ne_zero
#print axioms cmRankOne_carrierOf_of_rank
#print axioms cmRankOne_carrierOf
#print axioms theorem_2_3_cmRankOne
#print axioms glueOfCarrier
#print axioms glueOfSelmer
#print axioms theorem_1_1_of_selmer

end TotallyRealH10.Wave5_CMRankOneElimination
