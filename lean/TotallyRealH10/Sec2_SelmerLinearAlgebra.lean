import TotallyRealH10.ExternalInputs
import TotallyRealH10.Sec2_SelmerComparison
import TotallyRealH10.Sec2_KummerLocal
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

/-!
# §2 Selmer Linear Algebra, Kummer/CM Cube-Class Algebra, and §6 Eisenstein Polarization

This module collects three pure-algebra, zero-axiom building blocks:

1. **Pure `𝔽₃`-linear algebra for Lemma 2.1 (Selmer comparison)**:
   * `dotBilin`, `dotBilin_nondegenerate`, `finrank_orthogonal_range`,
   * `SelmerComparisonData`, `selmer_kernel_dimension_eq`,
     `selmer_image_orthogonal`, `selmer_comparison_via_bilinear`,
   * Local-line derivations of `ker ev ≃ₗ[F3] ker nu` (`kernel_eq_of_local_lines`
     and `LocalLineSelmerSetup.kerEquiv`), bridging local-line hypotheses
     directly to `TotallyRealH10.Sec2_SelmerComparison.SelmerComparison`.
2. **Pure-algebra CM action, cube classes, and Kummer map lemmas** on
   `TotallyRealH10.Sec2_KummerLocal.{EPoint, CubeClass}`:
   * `cubeClass_eq_one_iff`, `cubeClassOf_neg`, `deltaPhi_eq_cubeClassOf_y`,
   * `cmAction`, `cmAction_cube`, `cmAction_eq_self_iff`, `cmAction_fixed_points`,
   * `zeta_cubed_eq_one`, `one_sub_zeta_mul_one_sub_zeta_sq`,
     `one_sub_zeta_sq_eq_neg_zeta_sq_mul_one_sub_zeta`,
   * `deltaPhiOpt` (`deltaPhiOpt_threeTorsion`, `deltaPhiOpt_ramified`,
     `deltaPhiOpt_of_y_ne_zero`).
3. **Pure-algebra polarization on `TotallyRealH10.EisensteinInt`** and
   **`ℤ[√2]` Pell/norm identities**:
   * `polarization_identity`, `polarization_identity_doubled`,
     `mul_iff_polarized_sq`,
   * `CharZero EisensteinInt`, `NoZeroDivisors EisensteinInt`,
     `IsDomain EisensteinInt`,
   * `eisenstein_mul_iff_polarized_sq`, `eisenstein_mul_iff_exists_sq`,
   * `sqrt2Norm_mul`, `pell_norm_one_iff_unit`.

No custom axioms are introduced.
-/

namespace TotallyRealH10.Sec2_SelmerLinearAlgebra

open scoped BigOperators
open TotallyRealH10
open TotallyRealH10.Sec2_KummerLocal

/-! ## 1. Nondegenerate bilinear dot product over `𝔽₃` -/

/-- The prime field `𝔽₃`, definitionally equal to `Sec2_SelmerComparison.F3`. -/
abbrev F3 : Type := Sec2_SelmerComparison.F3

local instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma dotProduct_comm {V : Type*} [Fintype V] (x y : V → F3) :
    Sec2_SelmerComparison.dotProduct x y = Sec2_SelmerComparison.dotProduct y x := by
  simp only [Sec2_SelmerComparison.dotProduct]
  congr 1
  ext v
  exact mul_comm _ _

lemma dotProduct_add_left {V : Type*} [Fintype V] (x y z : V → F3) :
    Sec2_SelmerComparison.dotProduct (x + y) z =
      Sec2_SelmerComparison.dotProduct x z + Sec2_SelmerComparison.dotProduct y z := by
  simp only [Sec2_SelmerComparison.dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotProduct_smul_left {V : Type*} [Fintype V] (c : F3) (x y : V → F3) :
    Sec2_SelmerComparison.dotProduct (c • x) y = c * Sec2_SelmerComparison.dotProduct x y := by
  simp only [Sec2_SelmerComparison.dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  congr 1
  ext v
  ring

lemma dotProduct_add_right {V : Type*} [Fintype V] (x y z : V → F3) :
    Sec2_SelmerComparison.dotProduct x (y + z) =
      Sec2_SelmerComparison.dotProduct x y + Sec2_SelmerComparison.dotProduct x z := by
  simp only [Sec2_SelmerComparison.dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dotProduct_smul_right {V : Type*} [Fintype V] (c : F3) (x y : V → F3) :
    Sec2_SelmerComparison.dotProduct x (c • y) = c * Sec2_SelmerComparison.dotProduct x y := by
  simp only [Sec2_SelmerComparison.dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  congr 1
  ext v
  ring

/-- The standard dot product on `V → 𝔽₃` packaged as a bilinear form. -/
def dotBilin (V : Type*) [Fintype V] : LinearMap.BilinForm F3 (V → F3) :=
  LinearMap.mk₂ F3 (Sec2_SelmerComparison.dotProduct (V := V))
    (fun x y z => dotProduct_add_left x y z)
    (fun c x y => dotProduct_smul_left c x y)
    (fun x y z => dotProduct_add_right x y z)
    (fun c x y => dotProduct_smul_right c x y)

@[simp] lemma dotBilin_apply {V : Type*} [Fintype V] (x y : V → F3) :
    dotBilin V x y = Sec2_SelmerComparison.dotProduct x y := rfl

lemma dotProduct_single_right {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → F3) (i : V) :
    Sec2_SelmerComparison.dotProduct x (Pi.single i 1) = x i := by
  rw [Sec2_SelmerComparison.dotProduct, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma dotProduct_single_left {V : Type*} [Fintype V] [DecidableEq V]
    (y : V → F3) (i : V) :
    Sec2_SelmerComparison.dotProduct (Pi.single i 1) y = y i := by
  rw [Sec2_SelmerComparison.dotProduct, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The coordinate dot product bilinear form over `𝔽₃` is nondegenerate. -/
theorem dotBilin_nondegenerate (V : Type*) [Fintype V] :
    (dotBilin V).Nondegenerate := by
  classical
  constructor
  · intro x hx
    by_contra hx0
    have hx' : ∃ i : V, x i ≠ 0 := by
      simpa [funext_iff] using hx0
    obtain ⟨i, hi⟩ := hx'
    have h := hx (Pi.single i 1)
    rw [dotBilin_apply, dotProduct_single_right] at h
    exact hi h
  · intro y hy
    by_contra hy0
    have hy' : ∃ i : V, y i ≠ 0 := by
      simpa [funext_iff] using hy0
    obtain ⟨i, hi⟩ := hy'
    have h := hy (Pi.single i 1)
    rw [dotBilin_apply, dotProduct_single_left] at h
    exact hi h

/-- The orthogonal complement of `LinearMap.range e` under `dotBilin V` has the
exact complementary dimension: `dim (im e) + dim ((im e)⊥) = |V|`. -/
theorem finrank_orthogonal_range {V W : Type*} [Fintype V]
    [AddCommGroup W] [Module F3 W] [FiniteDimensional F3 W]
    (e : W →ₗ[F3] (V → F3)) :
    Module.finrank F3 (LinearMap.range e) +
      Module.finrank F3 ((dotBilin V).orthogonal (LinearMap.range e)) =
      Fintype.card V := by
  rw [LinearMap.BilinForm.finrank_orthogonal (dotBilin_nondegenerate V)]
  rw [Module.finrank_fintype_fun_eq_card]
  have hle : Module.finrank F3 (LinearMap.range e) ≤ Fintype.card V := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      (Submodule.finrank_le (LinearMap.range e) :
        Module.finrank F3 (LinearMap.range e) ≤ Module.finrank F3 (V → F3))
  exact Nat.add_sub_of_le hle

/-! ## 2. Lemma 2.1 Selmer comparison via bilinear orthogonality and local lines -/

/-- Strengthened Selmer comparison data carrying an actual `𝔽₃`-linear
equivalence `ker ev ≃ₗ[F3] ker nu` together with Hilbert reciprocity. -/
structure SelmerComparisonData (V S Sp : Type*)
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp] where
  ev : S →ₗ[F3] (V → F3)
  nu : Sp →ₗ[F3] (V → F3)
  kerEquiv : LinearMap.ker ev ≃ₗ[F3] LinearMap.ker nu
  reciprocity : ∀ s : S, ∀ s' : Sp, Sec2_SelmerComparison.dotProduct (ev s) (nu s') = 0

/-- First assertion of Lemma 2.1: the kernels `ker ev` and `ker nu` have equal
`𝔽₃`-dimension. -/
theorem selmer_kernel_dimension_eq
    {V S Sp : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp]
    (C : SelmerComparisonData V S Sp) :
    Module.finrank F3 (LinearMap.ker C.ev) =
      Module.finrank F3 (LinearMap.ker C.nu) :=
  C.kerEquiv.finrank_eq

/-- Second assertion of Lemma 2.1: `im ν ⊆ (im ev)⊥` under `dotBilin V`. -/
theorem selmer_image_orthogonal
    {V S Sp : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp]
    (C : SelmerComparisonData V S Sp) :
    LinearMap.range C.nu ≤
      (dotBilin V).orthogonal (LinearMap.range C.ev) := by
  rintro z ⟨s', rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  rcases hn with ⟨s, rfl⟩
  exact C.reciprocity s s'

/-- Bridge to `TotallyRealH10.Sec2_SelmerComparison.SelmerComparison`. -/
def SelmerComparisonData.toSec2SelmerComparison
    {V S Sp : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp]
    (C : SelmerComparisonData V S Sp) :
    Sec2_SelmerComparison.SelmerComparison V S Sp where
  ev := C.ev
  nu := C.nu
  kerDim_eq := selmer_kernel_dimension_eq C
  hilbert_reciprocity := C.reciprocity

/-- Third assertion of Lemma 2.1 derived directly via `dotBilin` and
`finrank_orthogonal_range`:
`dim S(A') ≤ dim S(A) + |V| - 2 dim (im ev)`. -/
theorem selmer_comparison_via_bilinear
    {V S Sp : Type*}
    [Fintype V]
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup Sp] [Module F3 Sp] [FiniteDimensional F3 Sp]
    (C : SelmerComparisonData V S Sp) :
    Module.finrank F3 Sp ≤
      Module.finrank F3 S + Fintype.card V -
        2 * Module.finrank F3 (LinearMap.range C.ev) := by
  have hker : Module.finrank F3 (LinearMap.ker C.ev) =
      Module.finrank F3 (LinearMap.ker C.nu) :=
    selmer_kernel_dimension_eq C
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
  have horth :
      Module.finrank F3 (LinearMap.range C.nu) +
        Module.finrank F3 (LinearMap.range C.ev) ≤ Fintype.card V := by
    have hmono :
        Module.finrank F3 (LinearMap.range C.nu) ≤
          Module.finrank F3 ((dotBilin V).orthogonal (LinearMap.range C.ev)) :=
      Submodule.finrank_mono (selmer_image_orthogonal C)
    have hdim := finrank_orthogonal_range (V := V) C.ev
    omega
  omega

/-- Local-line kernel comparison setup (from the valuation-disjointness argument
in Lemma 2.1): two Selmer submodules `S, S' ≤ G` characterized by "unit line
(valuation 0) or ramified line (valuation 1)" at each place `v ∈ Fin j`. -/
structure KummerKernelSetup (j : ℕ) where
  G : Type
  [addCommGroupG : AddCommGroup G]
  [moduleG : Module F3 G]
  val : G →ₗ[F3] (Fin j → F3)
  S : Submodule F3 G
  S' : Submodule F3 G
  ramA : Fin j → Set G
  ramA' : Fin j → Set G
  ramA_val : ∀ (v : Fin j) (g : G), g ∈ ramA v → val g v = 1
  ramA'_val : ∀ (v : Fin j) (g : G), g ∈ ramA' v → val g v = 1
  mem_S_iff : ∀ g : G, g ∈ S ↔ ∀ v : Fin j, val g v = 0 ∨ g ∈ ramA v
  mem_S'_iff : ∀ g : G, g ∈ S' ↔ ∀ v : Fin j, val g v = 0 ∨ g ∈ ramA' v

attribute [instance] KummerKernelSetup.addCommGroupG KummerKernelSetup.moduleG

/-- The part of a Selmer submodule on which all local valuations vanish. -/
def kerOn {G : Type*} [AddCommGroup G] [Module F3 G] {j : ℕ}
    (val : G →ₗ[F3] (Fin j → F3)) (S : Submodule F3 G) : Submodule F3 G :=
  S ⊓ LinearMap.ker val

/-- Kernel equality from valuation-disjointness of the unit and ramified lines:
a class with zero valuation at every `v` cannot lie on a ramified line
(valuation `1`), hence lies in both `S` and `S'`. -/
theorem kernel_eq_of_local_lines {j : ℕ} (D : KummerKernelSetup j) :
    kerOn D.val D.S = kerOn D.val D.S' := by
  ext g
  constructor
  · intro hg
    rw [kerOn, Submodule.mem_inf] at hg ⊢
    refine ⟨?_, hg.2⟩
    rw [D.mem_S'_iff]
    intro v
    rcases (D.mem_S_iff g).mp hg.1 v with h0 | hram
    · exact Or.inl h0
    · have h1 : D.val g v = 1 := D.ramA_val v g hram
      have h0 : D.val g v = 0 := congrFun (LinearMap.mem_ker.mp hg.2) v
      have h10 : (1 : F3) = 0 := by rw [← h1, h0]
      exact False.elim ((by decide : (1 : F3) ≠ 0) h10)
  · intro hg
    rw [kerOn, Submodule.mem_inf] at hg ⊢
    refine ⟨?_, hg.2⟩
    rw [D.mem_S_iff]
    intro v
    rcases (D.mem_S'_iff g).mp hg.1 v with h0 | hram
    · exact Or.inl h0
    · have h1 : D.val g v = 1 := D.ramA'_val v g hram
      have h0 : D.val g v = 0 := congrFun (LinearMap.mem_ker.mp hg.2) v
      have h10 : (1 : F3) = 0 := by rw [← h1, h0]
      exact False.elim ((by decide : (1 : F3) ≠ 0) h10)

/-- Faithful Lemma 2.1 local-line Selmer setup inside an ambient `𝔽₃`-vector
space `G` (representing `F^× / F^{×3}`):
* `S = S(A)` and `S' = S(A')` share the same off-`V` local conditions `offV`;
* at each `v ∈ V`, `S` satisfies `unitCond v` and `S'` satisfies `ramCond v`,
  both containing `localCube v`;
* on `S`, `ev g v = 0 ↔ localCube v g`, and on `S'`, `nu g' v = 0 ↔ localCube v g'`.
From this alone, `ker ev ≃ₗ[F3] ker nu` is derived without assuming `kerDim_eq`. -/
structure LocalLineSelmerSetup (V G : Type*)
    [Fintype V] [AddCommGroup G] [Module F3 G] where
  S : Submodule F3 G
  S' : Submodule F3 G
  ev : S →ₗ[F3] (V → F3)
  nu : S' →ₗ[F3] (V → F3)
  offV : G → Prop
  localCube : V → G → Prop
  unitCond : V → G → Prop
  ramCond : V → G → Prop
  mem_S_iff : ∀ g : G, g ∈ S ↔ offV g ∧ ∀ v : V, unitCond v g
  mem_S'_iff : ∀ g : G, g ∈ S' ↔ offV g ∧ ∀ v : V, ramCond v g
  localCube_subset_unit : ∀ (v : V) (g : G), localCube v g → unitCond v g
  localCube_subset_ram : ∀ (v : V) (g : G), localCube v g → ramCond v g
  ev_zero_iff : ∀ (g : S) (v : V), ev g v = 0 ↔ localCube v g.1
  nu_zero_iff : ∀ (g' : S') (v : V), nu g' v = 0 ↔ localCube v g'.1

namespace LocalLineSelmerSetup

variable {V G : Type*} [Fintype V] [AddCommGroup G] [Module F3 G]

/-- Every element of `ker ev` lies in `S'` and belongs to `ker nu`. -/
lemma ker_ev_mem_S' (L : LocalLineSelmerSetup V G)
    {g : L.S} (hg : g ∈ LinearMap.ker L.ev) :
    g.1 ∈ L.S' := by
  have hoff : L.offV g.1 := ((L.mem_S_iff g.1).mp g.2).1
  rw [L.mem_S'_iff]
  refine ⟨hoff, fun v => L.localCube_subset_ram v g.1 ?_⟩
  exact (L.ev_zero_iff g v).mp (congrFun (LinearMap.mem_ker.mp hg) v)

/-- Every element of `ker nu` lies in `S` and belongs to `ker ev`. -/
lemma ker_nu_mem_S (L : LocalLineSelmerSetup V G)
    {g' : L.S'} (hg' : g' ∈ LinearMap.ker L.nu) :
    g'.1 ∈ L.S := by
  have hoff : L.offV g'.1 := ((L.mem_S'_iff g'.1).mp g'.2).1
  rw [L.mem_S_iff]
  refine ⟨hoff, fun v => L.localCube_subset_unit v g'.1 ?_⟩
  exact (L.nu_zero_iff g' v).mp (congrFun (LinearMap.mem_ker.mp hg') v)

/-- Derivation of the `𝔽₃`-linear equivalence `ker ev ≃ₗ[F3] ker nu` from the
local-line hypotheses of Lemma 2.1. -/
def kerEquiv (L : LocalLineSelmerSetup V G) :
    LinearMap.ker L.ev ≃ₗ[F3] LinearMap.ker L.nu where
  toFun x :=
    ⟨⟨x.1.1, L.ker_ev_mem_S' x.2⟩, by
      rw [LinearMap.mem_ker]
      funext v
      exact (L.nu_zero_iff ⟨x.1.1, L.ker_ev_mem_S' x.2⟩ v).mpr
        ((L.ev_zero_iff x.1 v).mp (congrFun (LinearMap.mem_ker.mp x.2) v))⟩
  invFun y :=
    ⟨⟨y.1.1, L.ker_nu_mem_S y.2⟩, by
      rw [LinearMap.mem_ker]
      funext v
      exact (L.ev_zero_iff ⟨y.1.1, L.ker_nu_mem_S y.2⟩ v).mpr
        ((L.nu_zero_iff y.1 v).mp (congrFun (LinearMap.mem_ker.mp y.2) v))⟩
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

/-- Package a `LocalLineSelmerSetup` with Hilbert reciprocity into
`SelmerComparisonData`. -/
def toSelmerComparisonData (L : LocalLineSelmerSetup V G)
    [FiniteDimensional F3 L.S] [FiniteDimensional F3 L.S']
    (hRec : ∀ s : L.S, ∀ s' : L.S', Sec2_SelmerComparison.dotProduct (L.ev s) (L.nu s') = 0) :
    SelmerComparisonData V L.S L.S' where
  ev := L.ev
  nu := L.nu
  kerEquiv := L.kerEquiv
  reciprocity := hRec

/-- Full Lemma 2.1 Selmer comparison directly from local-line conditions and
Hilbert reciprocity. -/
theorem selmer_comparison (L : LocalLineSelmerSetup V G)
    [FiniteDimensional F3 L.S] [FiniteDimensional F3 L.S']
    (hRec : ∀ s : L.S, ∀ s' : L.S', Sec2_SelmerComparison.dotProduct (L.ev s) (L.nu s') = 0) :
    Module.finrank F3 L.S' ≤
      Module.finrank F3 L.S + Fintype.card V -
        2 * Module.finrank F3 (LinearMap.range L.ev) :=
  selmer_comparison_via_bilinear (L.toSelmerComparisonData hRec)

end LocalLineSelmerSetup

/-- Self-annihilation over `Fin j → 𝔽₃` gives the rank bound
`dim im ν + dim im ev ≤ j`. -/
theorem selfAnnihilating_orthogonal_dimension {S S' : Type*}
    [AddCommGroup S] [Module F3 S] [FiniteDimensional F3 S]
    [AddCommGroup S'] [Module F3 S'] [FiniteDimensional F3 S']
    {j : ℕ}
    (ev : S →ₗ[F3] (Fin j → F3))
    (nu : S' →ₗ[F3] (Fin j → F3))
    (hSelf : Sec2_KummerLocal.SelfAnnihilating ev nu) :
    Module.finrank F3 (LinearMap.range nu) +
      Module.finrank F3 (LinearMap.range ev) ≤ j := by
  have him : LinearMap.range nu ≤ (dotBilin (Fin j)).orthogonal (LinearMap.range ev) := by
    rintro y hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    exact hSelf x hx y hy
  have hmono := Submodule.finrank_mono him
  have hdim := finrank_orthogonal_range (V := Fin j) ev
  simp only [Fintype.card_fin] at hdim
  omega

/-- Arithmetic step in the ray-class reduction: when `j = n_Sel + 1` and
`r₀ = n_Sel`, the comparison bound is at most `1`. -/
theorem ray_class_dimension_bound (dS dRho : ℕ)
    (h : dRho ≤ dS + (dS + 1) - 2 * dS) : dRho ≤ 1 := by
  omega

/-! ## 3. Pure-algebra CM action, cube classes, and Kummer map lemmas -/

section KummerAndCM

variable {F : Type*} [Field F]

/-- Extensionality for finite points on `E_A : y(y + A) = x^3`. -/
theorem epoint_ext {A : F} {P Q : EPoint F A}
    (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; simp_all

/-- The ramified point `(0, -A)` is distinct from the `3`-torsion point `(0, 0)`
whenever `A ≠ 0`. -/
theorem ramifiedPoint_ne_threeTorsionPoint {A : F} (hA : A ≠ 0) :
    ramifiedPoint A ≠ threeTorsionPoint A := by
  intro h
  have hy : -A = 0 := congrArg EPoint.y h
  exact hA (neg_eq_zero.mp hy)

/-- Equality of cube classes is equivalent to `cubeRel`. -/
theorem cubeClass_eq_iff {a b : Fˣ} :
    cubeClass a = cubeClass b ↔ cubeRel F a b :=
  Quotient.eq (r := cubeSetoid F)

/-- A unit has trivial cube class iff it is a cube in `Fˣ`. -/
theorem cubeClass_eq_one_iff {a : Fˣ} :
    cubeClass a = cubeClass (1 : Fˣ) ↔ ∃ c : Fˣ, a = c ^ 3 := by
  rw [cubeClass_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa using hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa using hc⟩

/-- In any field, `-1 = (-1)^3`; hence `[-A] = [A]` in `Fˣ / Fˣ³`. -/
theorem cubeClassOf_neg {A : F} (hA : A ≠ 0) :
    cubeClassOf (-A) (neg_ne_zero.mpr hA) = cubeClassOf A hA := by
  apply cubeClass_eq_of_rel
  refine ⟨Units.mk0 (-1) (by norm_num), ?_⟩
  ext
  simp
  ring

/-- Compatibility of `Sec2_KummerLocal.deltaPhi` (`[-y]`) with `[y]`. -/
theorem deltaPhi_eq_cubeClassOf_y {A : F} (P : EPoint F A) (hy : P.y ≠ 0) :
    deltaPhi P hy = cubeClassOf P.y hy := by
  unfold deltaPhi
  exact cubeClassOf_neg hy

/-- A root of unity satisfying `ζ² + ζ + 1 = 0` satisfies `ζ³ = 1`. -/
theorem zeta_cubed_eq_one {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  have h : ζ ^ 3 - 1 = (ζ - 1) * (ζ ^ 2 + ζ + 1) := by ring
  rw [hζ, mul_zero] at h
  exact sub_eq_zero.mp h

/-- The isogeny degree identity `(1 - ζ)(1 - ζ²) = 3`. -/
theorem one_sub_zeta_mul_one_sub_zeta_sq {ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (1 - ζ) * (1 - ζ ^ 2) = 3 := by
  have hζ3 : ζ ^ 3 = 1 := zeta_cubed_eq_one hζ
  linear_combination hζ3 - hζ

/-- The dual isogeny identity `1 - ζ² = (-ζ²)(1 - ζ)`. -/
theorem one_sub_zeta_sq_eq_neg_zeta_sq_mul_one_sub_zeta {ζ : F}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    1 - ζ ^ 2 = (-ζ ^ 2) * (1 - ζ) := by
  have hζ3 : ζ ^ 3 = 1 := zeta_cubed_eq_one hζ
  linear_combination -hζ3

/-- The CM automorphism `[ζ](x, y) = (ζ x, y)` on affine points of `E_A`. -/
def cmAction {A : F} (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (P : EPoint F A) : EPoint F A where
  x := ζ * P.x
  y := P.y
  onCurve := by
    have hζ3 : ζ ^ 3 = 1 := zeta_cubed_eq_one hζ
    rw [P.onCurve, mul_pow, hζ3, one_mul]

/-- The CM automorphism has order dividing `3`: `[ζ]³ P = P`. -/
theorem cmAction_cube {A : F} (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (P : EPoint F A) :
    cmAction ζ hζ (cmAction ζ hζ (cmAction ζ hζ P)) = P := by
  apply epoint_ext
  · change ζ * (ζ * (ζ * P.x)) = P.x
    have hζ3 : ζ ^ 3 = 1 := zeta_cubed_eq_one hζ
    calc
      ζ * (ζ * (ζ * P.x)) = ζ ^ 3 * P.x := by ring
      _ = P.x := by rw [hζ3, one_mul]
  · rfl

/-- An affine point is fixed by `[ζ]` iff `x = 0`. -/
theorem cmAction_eq_self_iff {A ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1)
    (P : EPoint F A) :
    cmAction ζ hζ P = P ↔ P.x = 0 := by
  constructor
  · intro h
    have hx : ζ * P.x = P.x := congrArg EPoint.x h
    have hzero : (ζ - 1) * P.x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ1)
  · intro hx
    apply epoint_ext <;> simp [cmAction, hx]

/-- The affine fixed points of `[ζ]` (kernel of `1 - ζ`) are exactly `(0, 0)`
and `(0, -A)`. -/
theorem cmAction_fixed_points {A ζ : F} (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ1 : ζ ≠ 1)
    (P : EPoint F A) :
    cmAction ζ hζ P = P ↔ P = threeTorsionPoint A ∨ P = ramifiedPoint A := by
  constructor
  · intro h
    have hx : P.x = 0 := (cmAction_eq_self_iff hζ hζ1 P).mp h
    have hy : P.y * (P.y + A) = 0 := by simpa [hx] using P.onCurve
    rcases mul_eq_zero.mp hy with hy0 | hyA
    · left
      exact epoint_ext hx hy0
    · right
      exact epoint_ext hx (eq_neg_of_add_eq_zero_left hyA)
  · rintro (rfl | rfl)
    · exact (cmAction_eq_self_iff hζ hζ1 _).mpr rfl
    · exact (cmAction_eq_self_iff hζ hζ1 _).mpr rfl

/-- The full `3`-isogeny Kummer map `δ_φ` on `Option (EPoint F A)` (with `none`
representing the point at infinity): `δ(O) = [1]`, `δ(0, 0) = [A⁻¹]`, and
`δ(x, y) = [y]` for `y ≠ 0`. -/
noncomputable def deltaPhiOpt (A : F) (hA : A ≠ 0) :
    Option (EPoint F A) → CubeClass F
  | none => cubeClass (1 : Fˣ)
  | some P =>
      letI := Classical.dec (P.y = 0)
      if hy : P.y = 0 then cubeClassOf A⁻¹ (inv_ne_zero hA)
      else cubeClassOf P.y hy

@[simp] theorem deltaPhiOpt_none (A : F) (hA : A ≠ 0) :
    deltaPhiOpt A hA none = cubeClass (1 : Fˣ) := rfl

theorem deltaPhiOpt_of_y_ne_zero {A : F} (hA : A ≠ 0) {P : EPoint F A}
    (hy : P.y ≠ 0) :
    deltaPhiOpt A hA (some P) = cubeClassOf P.y hy := by
  unfold deltaPhiOpt
  simp [hy]

theorem deltaPhiOpt_some_eq_deltaPhi {A : F} (hA : A ≠ 0) {P : EPoint F A}
    (hy : P.y ≠ 0) :
    deltaPhiOpt A hA (some P) = deltaPhi P hy := by
  rw [deltaPhiOpt_of_y_ne_zero hA hy, deltaPhi_eq_cubeClassOf_y P hy]

theorem deltaPhiOpt_threeTorsion {A : F} (hA : A ≠ 0) :
    deltaPhiOpt A hA (some (threeTorsionPoint A)) =
      cubeClassOf A⁻¹ (inv_ne_zero hA) := by
  unfold deltaPhiOpt
  simp [threeTorsionPoint]

theorem deltaPhiOpt_ramified {A : F} (hA : A ≠ 0) :
    deltaPhiOpt A hA (some (ramifiedPoint A)) = cubeClassOf A hA := by
  have hy : (ramifiedPoint A).y ≠ 0 := by
    change -A ≠ 0
    exact neg_ne_zero.mpr hA
  rw [deltaPhiOpt_of_y_ne_zero hA hy]
  exact cubeClassOf_neg hA

end KummerAndCM

/-! ## 4. Pure-algebra polarization on `EisensteinInt` and `ℤ[√2]` Pell norm -/

section Polarization

variable {A : Type*} [CommRing A]

/-- The polarization identity `(a + b)² - a² - b² = 2ab` in any commutative ring. -/
theorem polarization_identity (a b : A) :
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = 2 * a * b := by
  ring

/-- The doubled polarization identity `(a + b)² - a² - b² = ab + ab`. -/
theorem polarization_identity_doubled (a b : A) :
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = a * b + a * b := by
  ring

/-- In any characteristic-zero integral domain, the polarized square relation
uniquely characterizes multiplication. -/
theorem mul_iff_polarized_sq [IsDomain A] [CharZero A] (a b c : A) :
    c = a * b ↔ c + c = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by
  rw [polarization_identity_doubled]
  constructor
  · intro h
    simp [h]
  · intro h
    have h' : (2 : A) * c = (2 : A) * (a * b) := by
      calc
        (2 : A) * c = c + c := by ring
        _ = a * b + a * b := h
        _ = (2 : A) * (a * b) := by ring
    have htwo : (2 : A) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by norm_num : (2 : ℕ) ≠ 0)
    exact mul_left_cancel₀ htwo h'

end Polarization

/-! ### Integral domain and polarization on `TotallyRealH10.EisensteinInt` -/

/-- The integer norm `N(re + im · ω) = re² - re · im + im²` on `EisensteinInt`. -/
def eisensteinNorm (x : EisensteinInt) : ℤ :=
  x.re ^ 2 - x.re * x.im + x.im ^ 2

theorem eisensteinNorm_mul (x y : EisensteinInt) :
    eisensteinNorm (x * y) = eisensteinNorm x * eisensteinNorm y := by
  simp only [eisensteinNorm, EisensteinInt.mul_re, EisensteinInt.mul_im]
  ring

theorem four_mul_eisensteinNorm (x : EisensteinInt) :
    4 * eisensteinNorm x = (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by
  simp only [eisensteinNorm]
  ring

theorem eisensteinNorm_nonneg (x : EisensteinInt) : 0 ≤ eisensteinNorm x := by
  have h := four_mul_eisensteinNorm x
  have hsq1 : 0 ≤ (2 * x.re - x.im) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ x.im ^ 2 := sq_nonneg _
  linarith

theorem eisensteinNorm_eq_zero_iff (x : EisensteinInt) :
    eisensteinNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by
      rw [← four_mul_eisensteinNorm, h, mul_zero]
    have hsq1 : 0 ≤ (2 * x.re - x.im) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x.im ^ 2 := sq_nonneg _
    have him2 : x.im ^ 2 = 0 := by nlinarith
    have him : x.im = 0 := sq_eq_zero_iff.mp him2
    have hre2 : (2 * x.re - x.im) ^ 2 = 0 := by nlinarith
    have hre : x.re = 0 := by
      have hlin : 2 * x.re - x.im = 0 := sq_eq_zero_iff.mp hre2
      omega
    ext <;> simp [hre, him]
  · rintro rfl
    simp [eisensteinNorm]

instance eisensteinInt_charZero : CharZero EisensteinInt where
  cast_injective m n h := by
    have hre : (m : ℤ) = (n : ℤ) := congrArg EisensteinInt.re h
    exact_mod_cast hre

instance eisensteinInt_nontrivial : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, fun h => by
    have := congrArg EisensteinInt.re h
    norm_num at this⟩⟩

instance eisensteinInt_noZeroDivisors : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : eisensteinNorm a * eisensteinNorm b = 0 := by
      rw [← eisensteinNorm_mul, hab, (eisensteinNorm_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((eisensteinNorm_eq_zero_iff a).mp ha)
    · exact Or.inr ((eisensteinNorm_eq_zero_iff b).mp hb)

instance eisensteinInt_isDomain : IsDomain EisensteinInt :=
  NoZeroDivisors.to_isDomain EisensteinInt

/-- Polarization identity specialized to `EisensteinInt`. -/
theorem eisenstein_polarization_identity (a b : EisensteinInt) :
    (a + b) ^ 2 - a ^ 2 - b ^ 2 = a * b + a * b :=
  polarization_identity_doubled a b

/-- Polarization equivalence on `EisensteinInt`: multiplication is uniquely
determined by addition and squaring. -/
theorem eisenstein_mul_iff_polarized_sq (a b c : EisensteinInt) :
    c = a * b ↔ c + c = (a + b) ^ 2 - a ^ 2 - b ^ 2 :=
  mul_iff_polarized_sq a b c

/-- Existential reduction of multiplication to addition and squaring on
`EisensteinInt`: `c = ab` iff there exist `s, t, u` with `s = (a + b)²`,
`t = a²`, `u = b²`, and `c + c = s - t - u`. -/
theorem eisenstein_mul_iff_exists_sq (a b c : EisensteinInt) :
    c = a * b ↔
      ∃ s t u : EisensteinInt,
        s = (a + b) ^ 2 ∧ t = a ^ 2 ∧ u = b ^ 2 ∧ c + c = s - t - u := by
  constructor
  · intro h
    refine ⟨(a + b) ^ 2, a ^ 2, b ^ 2, rfl, rfl, rfl, ?_⟩
    exact (eisenstein_mul_iff_polarized_sq a b c).mp h
  · rintro ⟨s, t, u, rfl, rfl, rfl, h⟩
    exact (eisenstein_mul_iff_polarized_sq a b c).mpr h

/-! ### Pell/norm identities in `ℤ[√2]` -/

/-- Coordinate multiplication in `ℤ[√2]`. -/
def sqrt2Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The norm form `N(x + y√2) = x² - 2y²`. -/
def sqrt2Norm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - 2 * x.2 ^ 2

/-- Multiplicativity of the Pell norm on `ℤ[√2]`. -/
theorem sqrt2Norm_mul (x y : ℤ × ℤ) :
    sqrt2Norm (sqrt2Mul x y) = sqrt2Norm x * sqrt2Norm y := by
  simp [sqrt2Norm, sqrt2Mul]
  ring

/-- Product of `x + y√2` with its conjugate `x - y√2`. -/
theorem sqrt2_conjugate_mul (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (x ^ 2 - 2 * y ^ 2, 0) := by
  ext <;> simp [sqrt2Mul] <;> ring

/-- `x + y√2` has inverse `x - y√2` iff `x² - 2y² = 1`. -/
theorem pell_norm_one_iff_unit (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) ↔ x ^ 2 - 2 * y ^ 2 = 1 := by
  rw [sqrt2_conjugate_mul]
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    ext
    · simpa using h
    · rfl

/-- A Pell solution gives a unit of `ℤ[√2]`. -/
theorem pell_unit_of_norm_one (x y : ℤ) (h : x ^ 2 - 2 * y ^ 2 = 1) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) :=
  (pell_norm_one_iff_unit x y).mpr h

/-- Conversely, a conjugate-invertible element has Pell norm `1`. -/
theorem pell_norm_one_of_mul_conj_one (x y : ℤ) :
    sqrt2Mul (x, y) (x, -y) = (1, 0) → sqrt2Norm (x, y) = 1 := by
  intro h
  exact (pell_norm_one_iff_unit x y).mp h

/-- Fundamental Pell unit `3 + 2√2`. -/
theorem pell_unit_example : sqrt2Mul (3, 2) (3, -2) = (1, 0) := by
  rw [pell_norm_one_iff_unit]
  norm_num

end TotallyRealH10.Sec2_SelmerLinearAlgebra
