import TotallyRealH10.External
import TotallyRealH10.Sec6_ZinEisenstein
import TotallyRealH10.Sec6_EllipticDiophantine
import TotallyRealH10.Sec6_MarkedSquaring
import TotallyRealH10.Sec6_SquaringSoundness
import TotallyRealH10.Sec6_SquaringCompleteness
import TotallyRealH10.Sec6_TruncatedLog
import TotallyRealH10.Sec7_NumeratorIdealNorm
import TotallyRealH10.Sec7_DegreeFourAndSubrings
import TotallyRealH10.MainTheorem

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Wave 3 (P1-W3-L3): §6–§7 integration

This module connects the frozen external interface `External.ExternalInputs` with the §6
interpretation of `(ℤ, +, ·)` inside `Λ = [3]E_B(F)` and the §7 assembly of the Diophantine
native-integer predicate `Nat_K`. Everything here is proved: no `sorry`, no `axiom`.

1. **Pell plug-in** (`interpretation_Z_diophK`). `Sec6_ZinEisenstein.isRationalIntPE_iff`
   discharges the hypothesis `hZ` of `Sec6_EllipticDiophantine.interpretation_diophK`, so from
   `ConcreteCMRankOne E` and *any* `K`-Diophantine squaring relation on `Λ`, the interpreted
   ring `(ℤ, +, ·)` on `ℤ · P ⊂ Λ ⊂ K^{3|ιb|}` is Diophantine over `K`, with no further premise.
2. **DPRM pullback** (`interpreted_dioph_of_re`). By induction on Mathlib's `IsPoly`, every
   Mathlib-`Dioph` subset of `ℕⁿ` transfers to the interpreted copy of `ℤ` (natural numbers are
   recognised by Lagrange's four squares, `Nat.sum_four_squares`). With
   `X.published.dprm : DPRM_REDiophantine` this covers every r.e. subset of `ℕⁿ`, and every
   subset of `ℤⁿ` that is r.e. in the difference encoding `z = a - b` (`IntREPred`).
3. **Theorem 6.2** (`theorem_6_2_bridge`). `X.classical.neronTate` gives a canonical height
   that is a quadratic form on multiples (`ĥ([n]P) = n² ĥ(P)`) and is *unique* (two such
   functions within bounded distance of `h(x)/2` coincide). The squaring relation is the
   manuscript's actual `Sec6_MarkedSquaring.Sq` on curve points. Its identity branch is
   handled here. Completeness for `z ≠ 0` reduces, via
   `Sec6_MarkedSquaring.sq_of_distinguished_common_shift`, to the §5 common-shift single tests.
   The remaining premises (the `K`-Diophantine presentation of the gate/tube test, the
   non-identity soundness, and the common-shift single tests) are collected in the explicit
   predicate `TubeGateSquaringPremise`, the interface owned by `Wave3_TubeAndGate`.
4. **Theorem 7.1 and Theorem 1.1** (`theorem_7_1_natK`, `theorem1_1_of_isDiophantine`,
   `theorem_1_1_of_bridges`). `Nat_K(x)` quantifies over curve points (via `pointCodingK`), a
   local condition supplied by the §7 recognition data (`RecognitionPremise`), and the r.e.
   6-index relation pulled back by `interpreted_dioph_of_re`. Soundness of `Nat_K` is reduced
   to `Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm` (the premise only has to
   produce its certificate); completeness at integers is a field of the premise (in the
   manuscript it comes from the formal group, `X.classical.formalLog`, which is not used
   here). Composing with
   `MainTheorem.polynomial_and_undecidability_of_native_definition` and
   `Sec7_DegreeFourAndSubrings.exists_degree_le_four_all_unital_subrings_totally_real` gives
   both `External.Theorem1_1_Statement` and the degree-`≤ 4` all-unital-subrings theorem.
-/

namespace TotallyRealH10.Wave3_SquaringAndRecognition

open TotallyRealH10 TotallyRealH10.FieldCoordinateEquations
open TotallyRealH10.Sec6_EllipticDiophantine

/-! ## 1. The Pell formula is the positive-existential definition of `ℤ ⊂ ℤ[ζ₃]` -/

/-- `Sec6_EllipticDiophantine.PellFormula` is literally `Sec6_ZinEisenstein.IsRationalIntPE`;
Proposition 6.3 therefore discharges the hypothesis `hZ`. -/
theorem pellFormula_iff (z : EisensteinInt) : PellFormula z ↔ ∃ n : ℤ, z = n :=
  Sec6_ZinEisenstein.isRationalIntPE_iff z


section MarkedCarrier

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- A CM basis `P, Q = [ζ₃]P` of `Λ = [3]E_B(F)`: the data that `ConcreteCMRankOne` provides. -/
def CMBasis (P Q : E.points) : Prop :=
  P ≠ 0 ∧ Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ∧
    ∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S

theorem exists_cmBasis (hE : ConcreteCMRankOne E) : ∃ P Q : E.points, CMBasis E P Q := by
  obtain ⟨P, Q, hP, hinj, hΛ, -⟩ := hE
  exact ⟨P, Q, hP, hinj, hΛ⟩

/-- A relation `Sq` on points is a `K`-Diophantine squaring relation on `Λ` (Theorem 6.2's
conclusion): its graph is Diophantine over `K` in the coordinates `pointCodingK`, and on
`Λ ≅ ℤ[ζ₃]` it is exactly the graph of `z ↦ z²`. -/
def IsDiophSquaring (P Q : E.points) (Sq : E.points → E.points → Prop) : Prop :=
  (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)) ∧
    ∀ z w : EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2

/-- **Interpretation of `(ℤ, +, ·)` over `K`, unconditional in the Pell step.** For a CM
basis `P, Q` and any `K`-Diophantine squaring relation on `Λ`, the set `ℤ · P` and the graphs of
`+` and `·` on it are Diophantine over `K`. -/
theorem interpretation_Z_diophK_of_basis (P Q : E.points) (hB : CMBasis E P Q)
    (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaring E b P Q Sq) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) :=
  interpretation_diophK E b P Q hB.2.1 hB.2.2 Sq hSq.1 hSq.2 pellFormula_iff

/-- **Target 1: `interpretation_Z_diophK`.** From `ConcreteCMRankOne E` alone there is a CM
basis `P, Q` of `Λ` such that, for *every* `K`-Diophantine squaring relation `Sq` on `Λ`, the
interpreted ring `(ℤ, +, ·)` on `ℤ · P ⊂ Λ ⊂ K^{3|ιb|}` is Diophantine over `K`. The Pell
hypothesis `hZ` of `interpretation_diophK_of_concreteCMRankOne` is discharged by
`Sec6_ZinEisenstein.isRationalIntPE_iff`. -/
theorem interpretation_Z_diophK (hE : ConcreteCMRankOne E) :
    ∃ P Q : E.points, CMBasis E P Q ∧
      ∀ Sq : E.points → E.points → Prop, IsDiophSquaring E b P Q Sq →
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hB⟩ := exists_cmBasis E hE
  exact ⟨P, Q, hB, fun Sq hSq => interpretation_Z_diophK_of_basis E b P Q hB Sq hSq⟩

end MarkedCarrier

/-! ## 2. Pulling Diophantine subsets of `ℕⁿ` back to an interpreted copy of `ℤ` -/

section Pullback

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}

/-- Finite conjunctions of coded Diophantine relations. -/
theorem dioph_forall {ι κ : Type*} [Finite ι] [Finite κ] {R : κ → (ι → α) → Prop}
    (h : ∀ j, C.Dioph (R j)) : C.Dioph (fun a => ∀ j, R j a) := by
  refine (IsDiophantineOn.and (Coding.Dioph.univ (C := C) ι) (dio_forall h)).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, hall⟩
    refine ⟨a, ha, fun j => ?_⟩
    obtain ⟨c, hc, hR⟩ := hall j
    rwa [Coding.eq_of_codes hc ha] at hR
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, fun j => ⟨a, ha, hR j⟩⟩

/-- The interpreted product on `ℤ · P`. -/
def IMul (P A B D : α) : Prop := ∃ m n : ℤ, A = m • P ∧ B = n • P ∧ D = (m * n) • P

/-- The interpreted natural numbers `ℕ · P`. -/
def INat (P A : α) : Prop := ∃ n : ℕ, A = (n : ℤ) • P

/-- An interpretation of `(ℤ, +, ·)` on `ℤ · P` that is Diophantine for the coding `C`. -/
structure IntInterp (C : Coding k α ρ) (P : α) : Prop where
  add : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)
  const : ∀ c : α, C.Dioph (fun a : Fin 1 → α => a 0 = c)
  mul : C.Dioph (fun a : Fin 3 → α => IMul P (a 0) (a 1) (a 2))
  inj : ∀ m n : ℤ, m • P = n • P → m = n

variable {P : α}

theorem IntInterp.natCast_inj (h : IntInterp C P) {m n : ℕ}
    (hmn : (m : ℤ) • P = (n : ℤ) • P) : m = n := by
  exact_mod_cast h.inj _ _ hmn

/-- **Lagrange.** `ℕ · P` is Diophantine: `A = n P` with `n ≥ 0` iff `A` is a sum of four
interpreted squares. -/
theorem natPt_dioph (h : IntInterp C P) : C.Dioph (fun a : Fin 1 → α => INat P (a 0)) := by
  have hM := h.mul
  have hA := h.add
  refine Coding.Dioph.congr (R := fun a => ∃ y1, ∃ s1, ∃ y2, ∃ s2, ∃ y3, ∃ s3, ∃ y4, ∃ s4,
      ∃ t1, ∃ t2, IMul P y1 y1 s1 ∧ IMul P y2 y2 s2 ∧ IMul P y3 y3 s3 ∧ IMul P y4 y4 s4 ∧
        t1 = s1 + s2 ∧ t2 = t1 + s3 ∧ a 0 = t2 + s4) ?_ fun a => ?_
  · repeat (first
      | exact hM.pull3 (Rel := IMul P) _ _ _
      | exact hA.add_at _ _ _
      | apply Coding.Dioph.and
      | (apply Coding.Dioph.exists_one; beta_reduce))
  · constructor
    · rintro ⟨_, _, _, _, _, _, _, _, t1, t2, ⟨m1, n1, rfl, h1, rfl⟩, ⟨m2, n2, rfl, h2, rfl⟩,
        ⟨m3, n3, rfl, h3, rfl⟩, ⟨m4, n4, rfl, h4, rfl⟩, rfl, rfl, ha⟩
      obtain rfl := h.inj _ _ h1
      obtain rfl := h.inj _ _ h2
      obtain rfl := h.inj _ _ h3
      obtain rfl := h.inj _ _ h4
      refine ⟨(m1 * m1 + m2 * m2 + m3 * m3 + m4 * m4).toNat, ?_⟩
      rw [ha, Int.toNat_of_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _)
        (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)), add_smul, add_smul, add_smul]
    · rintro ⟨n, hn⟩
      obtain ⟨p, q, r, s, hpqrs⟩ := Nat.sum_four_squares n
      refine ⟨(p : ℤ) • P, ((p : ℤ) * p) • P, (q : ℤ) • P, ((q : ℤ) * q) • P, (r : ℤ) • P,
        ((r : ℤ) * r) • P, (s : ℤ) • P, ((s : ℤ) * s) • P, _, _, ⟨_, _, rfl, rfl, rfl⟩,
        ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
      rw [hn, ← add_smul, ← add_smul, ← add_smul, ← hpqrs]
      congr 1
      push_cast
      ring

/-- The graph of a function `f : ℕ^ι → ℤ` on the interpreted copy: the `some i` coordinates
are `x i • P` with `x i ∈ ℕ`, and the `none` coordinate is `f x • P`. -/
def PolyRep (C : Coding k α ρ) (P : α) {ι : Type*} (f : (ι → ℕ) → ℤ) : Prop :=
  C.Dioph (fun a : Option ι → α =>
    ∃ x : ι → ℕ, (∀ i, a (some i) = (x i : ℤ) • P) ∧ a none = f x • P)

theorem vars_iff {ι : Type*} (a : Option ι → α) :
    (∀ i, INat P (a (some i))) ↔ ∃ x : ι → ℕ, ∀ i, a (some i) = (x i : ℤ) • P :=
  ⟨fun hv => ⟨fun i => (hv i).choose, fun i => (hv i).choose_spec⟩,
    fun ⟨x, hx⟩ i => ⟨x i, hx i⟩⟩

theorem vars_unique (h : IntInterp C P) {ι : Type*} {a : Option ι → α} {x y : ι → ℕ}
    (hx : ∀ i, a (some i) = (x i : ℤ) • P) (hy : ∀ i, a (some i) = (y i : ℤ) • P) : x = y :=
  funext fun i => h.natCast_inj ((hx i).symm.trans (hy i))

/-- The two maps placing a sub-term's output coordinate on an auxiliary variable. -/
def auxMap {ι : Type*} (j : Fin 2) : Option ι → Option ι ⊕ Fin 2 :=
  fun o => o.elim (Sum.inr j) (fun i => Sum.inl (some i))

@[simp] theorem auxMap_none {ι : Type*} (j : Fin 2) : auxMap (ι := ι) j none = Sum.inr j := rfl
@[simp] theorem auxMap_some {ι : Type*} (j : Fin 2) (i : ι) :
    auxMap j (some i) = Sum.inl (some i) := rfl

/-- **Every `IsPoly` function has a Diophantine interpreted graph.** -/
theorem polyRep_of_isPoly (h : IntInterp C P) {ι : Type*} [Finite ι] {f : (ι → ℕ) → ℤ}
    (hf : IsPoly f) : PolyRep C P f := by
  have hN := natPt_dioph h
  have hvars : C.Dioph (fun a : Option ι → α => ∀ i, INat P (a (some i))) :=
    dioph_forall fun i => hN.pull1 (Rel := INat P) (some i)
  induction hf with
  | proj j =>
    refine (hvars.and (Coding.Dioph.eq none (some j))).congr fun a => ?_
    rw [vars_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨x, hx, he.trans (hx j)⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, he.trans (hx j).symm⟩
  | const n =>
    refine (hvars.and ((h.const (n • P)).pull1 (Rel := fun X => X = n • P) none)).congr
      fun a => ?_
    rw [vars_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨x, hx, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, he⟩
  | @sub f g _ _ ihf ihg =>
    have hR : C.Dioph (fun c : Option ι ⊕ Fin 2 → α =>
        (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 0) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 0) none = f x • P) ∧
          (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 1) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 1) none = g x • P) ∧
          c (Sum.inr 0) = c (Sum.inl none) + c (Sum.inr 1)) :=
      (ihf.pullback (auxMap 0)).and ((ihg.pullback (auxMap 1)).and (h.add.add_at _ _ _))
    refine (Coding.Dioph.exists_ hR).congr fun a => ?_
    simp only [Function.comp_apply, auxMap_none, auxMap_some, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨c, ⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩, hsum⟩
      obtain rfl := vars_unique h hx hy
      refine ⟨x, hx, ?_⟩
      rw [sub_smul, ← hfx, ← hgy, hsum, add_sub_cancel_right]
    · rintro ⟨x, hx, he⟩
      refine ⟨![f x • P, g x • P], ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he, ← add_smul, sub_add_cancel]
  | @mul f g _ _ ihf ihg =>
    have hR : C.Dioph (fun c : Option ι ⊕ Fin 2 → α =>
        (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 0) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 0) none = f x • P) ∧
          (∃ x : ι → ℕ, (∀ i, (c ∘ auxMap 1) (some i) = (x i : ℤ) • P) ∧
            (c ∘ auxMap 1) none = g x • P) ∧
          IMul P (c (Sum.inr 0)) (c (Sum.inr 1)) (c (Sum.inl none))) :=
      (ihf.pullback (auxMap 0)).and ((ihg.pullback (auxMap 1)).and
        (h.mul.pull3 (Rel := IMul P) _ _ _))
    refine (Coding.Dioph.exists_ hR).congr fun a => ?_
    simp only [Function.comp_apply, auxMap_none, auxMap_some, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨c, ⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩, ⟨m, n, hm, hn, hmn⟩⟩
      obtain rfl := vars_unique h hx hy
      obtain rfl := h.inj _ _ (hfx.symm.trans hm)
      obtain rfl := h.inj _ _ (hgy.symm.trans hn)
      exact ⟨x, hx, hmn⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨![f x • P, g x • P], ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩, ⟨f x, g x, rfl, rfl, he⟩⟩

end Pullback

/-! ### From Mathlib's `Dioph` and DPRM to the interpreted integers -/

section DPRM

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}
  {P : α}

/-- An `IsPoly` function depends on finitely many variables. -/
theorem isPoly_finite_support {γ : Type*} {f : (γ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ s : Finset γ, ∀ x y : γ → ℕ, (∀ i ∈ s, x i = y i) → f x = f y := by
  classical
  induction hf with
  | proj i => exact ⟨{i}, fun x y h => by simp [h i (Finset.mem_singleton_self i)]⟩
  | const n => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun x y h => by
      beta_reduce
      rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
        ht x y fun i hi => h i (Finset.mem_union_right _ hi)]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨s, hs⟩ := ihf
    obtain ⟨t, ht⟩ := ihg
    exact ⟨s ∪ t, fun x y h => by
      beta_reduce
      rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
        ht x y fun i hi => h i (Finset.mem_union_right _ hi)]⟩

/-- Substituting polynomial functions for the variables of an `IsPoly` function. -/
theorem isPoly_comp {γ δ : Type*} {f : (γ → ℕ) → ℤ} (hf : IsPoly f)
    (φ : (δ → ℕ) → (γ → ℕ)) (hφ : ∀ i, IsPoly fun w => (φ w i : ℤ)) :
    IsPoly (fun w => f (φ w)) := by
  induction hf with
  | proj i => exact hφ i
  | const n => exact IsPoly.const n
  | sub _ _ ihf ihg => exact ihf.sub ihg
  | mul _ _ ihf ihg => exact ihf.mul ihg

/-- **Every Diophantine subset of `ℕⁿ` (Mathlib's `Dioph`) is Diophantine on the interpreted
copy `ℕ · P`.** -/
theorem interpreted_dioph_of_dioph (h : IntInterp C P) {n : ℕ} {S : Set (Fin n → ℕ)}
    (hS : Dioph S) :
    C.Dioph (fun a : Fin n → α => ∃ v ∈ S, ∀ i, a i = (v i : ℤ) • P) := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨s, hs⟩ := isPoly_finite_support p.isPoly
  let β' := {j : β // (Sum.inr j : Fin n ⊕ β) ∈ s}
  have : Finite β' := Finite.of_injective (fun j : β' => (⟨Sum.inr j.1, j.2⟩ : s))
    (fun j j' hjj => Subtype.ext (Sum.inr_injective (congrArg Subtype.val hjj)))
  let ext0 : (β' → ℕ) → β → ℕ := fun t j =>
    if hj : (Sum.inr j : Fin n ⊕ β) ∈ s then t ⟨j, hj⟩ else 0
  let φ : (Fin n ⊕ β' → ℕ) → (Fin n ⊕ β → ℕ) := fun w =>
    Sum.elim (fun i => w (Sum.inl i)) (ext0 (fun j => w (Sum.inr j)))
  let g : (Fin n ⊕ β' → ℕ) → ℤ := fun w => p (φ w)
  have hg : IsPoly g := isPoly_comp p.isPoly φ (fun i => by
    rcases i with i | j
    · exact IsPoly.proj (Sum.inl i)
    · by_cases hj : (Sum.inr j : Fin n ⊕ β) ∈ s
      · simpa [φ, ext0, hj] using IsPoly.proj (α := Fin n ⊕ β') (Sum.inr ⟨j, hj⟩)
      · simpa [φ, ext0, hj] using IsPoly.const (α := Fin n ⊕ β') 0)
  have hSg : ∀ v, v ∈ S ↔ ∃ t : β' → ℕ, g (Sum.elim v t) = 0 := by
    intro v
    rw [hp v]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun j => t j.1, ?_⟩
      rw [← ht]
      apply hs
      intro i hi
      rcases i with i | j
      · rfl
      · simp [φ, ext0, hi]
    · rintro ⟨t, ht⟩
      exact ⟨ext0 t, ht⟩
  have hR := polyRep_of_isPoly h hg
  let mapR : Option (Fin n ⊕ β') → Fin n ⊕ (β' ⊕ Unit) := fun o =>
    o.elim (Sum.inr (Sum.inr ())) (fun i => i.elim Sum.inl (fun j => Sum.inr (Sum.inl j)))
  have hR2 : C.Dioph (fun d : Fin n ⊕ (β' ⊕ Unit) → α =>
      (∃ x : Fin n ⊕ β' → ℕ, (∀ i, (d ∘ mapR) (some i) = (x i : ℤ) • P) ∧
        (d ∘ mapR) none = g x • P) ∧ d (Sum.inr (Sum.inr ())) = 0) :=
    (hR.pullback mapR).and ((h.const 0).pull1 (Rel := fun X => X = 0) _)
  refine (Coding.Dioph.exists_ hR2).congr fun a => ?_
  constructor
  · rintro ⟨c, ⟨x, hx, hnone⟩, hzero⟩
    simp only [Function.comp_apply, mapR, Option.elim, Sum.elim_inr] at hnone hzero
    have hg0 : g x = 0 := h.inj _ _ (by rw [← hnone, hzero, zero_smul])
    refine ⟨fun i => x (Sum.inl i), (hSg _).2 ⟨fun j => x (Sum.inr j), ?_⟩, fun i => ?_⟩
    · convert hg0 using 2
      funext i
      rcases i with i | j <;> rfl
    · simpa [mapR] using hx (Sum.inl i)
  · rintro ⟨v, hv, hav⟩
    obtain ⟨t, ht⟩ := (hSg v).1 hv
    refine ⟨Sum.elim (fun j => (t j : ℤ) • P) (fun _ => 0), ⟨Sum.elim v t, fun i => ?_, ?_⟩, ?_⟩
    · rcases i with i | j
      · simp [mapR, hav i]
      · simp [mapR]
    · simp [mapR, ht]
    · simp

/-- With DPRM: every r.e. subset of `ℕⁿ` is Diophantine on `ℕ · P`. -/
theorem interpreted_dioph_of_re_nat (hD : External.DPRM_REDiophantine) (h : IntInterp C P)
    {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred fun v : Fin n → ℕ => v ∈ S) :
    C.Dioph (fun a : Fin n → α => ∃ v ∈ S, ∀ i, a i = (v i : ℤ) • P) :=
  interpreted_dioph_of_dioph h (hD n S hS)

/-- Decoding `ℤⁿ` from `ℕ^{n+n}` as differences `z_i = w_i - w_{n+i}`. -/
def intDecode {n : ℕ} (w : Fin (n + n) → ℕ) : Fin n → ℤ :=
  fun i => (w (Fin.castAdd n i) : ℤ) - w (Fin.natAdd n i)

/-- A subset of `ℤⁿ` is r.e. if its preimage under the difference decoding `ℕ^{n+n} → ℤⁿ` is
r.e. (the standard notion, with integers encoded as differences of natural numbers). -/
def IntREPred {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  REPred fun w : Fin (n + n) → ℕ => intDecode w ∈ S

theorem intDecode_surj {n : ℕ} (z : Fin n → ℤ) :
    intDecode (Fin.append (fun i => (z i).toNat) (fun i => (-z i).toNat)) = z := by
  funext i
  simp only [intDecode, Fin.append_left, Fin.append_right]
  omega

/-- **Target 2: `interpreted_dioph_of_re`.** With DPRM, every r.e. subset of `ℤⁿ` is
Diophantine on the interpreted copy `ℤ · P`. Integers are differences of naturals, and naturals
are sums of four interpreted squares (`natPt_dioph`). -/
theorem interpreted_dioph_of_re (hD : External.DPRM_REDiophantine) (h : IntInterp C P)
    {n : ℕ} {S : Set (Fin n → ℤ)} (hS : IntREPred S) :
    C.Dioph (fun a : Fin n → α => ∃ z ∈ S, ∀ i, a i = z i • P) := by
  have hT := interpreted_dioph_of_re_nat hD h (S := {w | intDecode w ∈ S}) hS
  have hsum : C.Dioph (fun d : Fin n ⊕ Fin (n + n) → α => ∀ i : Fin n,
      d (Sum.inr (Fin.castAdd n i)) = d (Sum.inl i) + d (Sum.inr (Fin.natAdd n i))) :=
    dioph_forall fun i => h.add.add_at (Sum.inl i) (Sum.inr (Fin.natAdd n i))
      (Sum.inr (Fin.castAdd n i))
  have hR : C.Dioph (fun d : Fin n ⊕ Fin (n + n) → α =>
      (∃ w ∈ {w | intDecode w ∈ S}, ∀ j, (d ∘ Sum.inr) j = (w j : ℤ) • P) ∧
        ∀ i : Fin n,
          d (Sum.inr (Fin.castAdd n i)) = d (Sum.inl i) + d (Sum.inr (Fin.natAdd n i))) :=
    (hT.pullback Sum.inr).and hsum
  refine (Coding.Dioph.exists_ hR).congr fun a => ?_
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, ⟨w, hw, hc⟩, hs⟩
    refine ⟨intDecode w, hw, fun i => ?_⟩
    rw [intDecode, sub_smul, ← hc, ← hc, hs, add_sub_cancel_right]
  · rintro ⟨z, hz, haz⟩
    refine ⟨fun j => ((Fin.append (fun i => (z i).toNat) (fun i => (-z i).toNat) j : ℕ) : ℤ) • P,
      ⟨_, by rw [intDecode_surj]; exact hz, fun j => rfl⟩, fun i => ?_⟩
    simp only [Fin.append_left, Fin.append_right, haz i, ← add_smul]
    congr 1
    omega

end DPRM

/-! ## 3. Theorem 6.2: canonical heights and the squaring relation on `Λ` -/

section NeronTate

variable {G : Type*} [AddCommGroup G]

/-- The parallelogram law `q(P + Q) + q(P - Q) = 2q(P) + 2q(Q)`. -/
def IsParallelogram (q : G → ℝ) : Prop :=
  ∀ P Q : G, q (P + Q) + q (P - Q) = 2 * q P + 2 * q Q

namespace IsParallelogram

variable {q : G → ℝ}

theorem map_zero (h : IsParallelogram q) : q 0 = 0 := by
  have := h 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem map_neg (h : IsParallelogram q) (P : G) : q (-P) = q P := by
  have := h 0 P
  simp only [zero_add, zero_sub, h.map_zero] at this
  linarith

theorem map_nsmul (h : IsParallelogram q) (P : G) (k : ℕ) : q (k • P) = (k : ℝ) ^ 2 * q P := by
  have key : ∀ k : ℕ, q (k • P) = (k : ℝ) ^ 2 * q P ∧
      q ((k + 1) • P) = ((k + 1 : ℕ) : ℝ) ^ 2 * q P := by
    intro k
    induction k with
    | zero => exact ⟨by simp [h.map_zero], by simp⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hk := h ((k + 1) • P) P
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2, ih.1, ih.2] at hk
      push_cast at hk ⊢
      linear_combination hk
  exact (key k).1

/-- **Quadratic homogeneity** `q([n]P) = n² q(P)`. -/
theorem map_zsmul (h : IsParallelogram q) (P : G) (n : ℤ) : q (n • P) = (n : ℝ) ^ 2 * q P := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul, h.map_nsmul]
    push_cast
    ring
  · rw [neg_smul, h.map_neg, natCast_zsmul, h.map_nsmul]
    push_cast
    ring

theorem sub (h₁ : IsParallelogram q) {q' : G → ℝ} (h₂ : IsParallelogram q') :
    IsParallelogram (fun P => q P - q' P) := by
  intro P Q
  have := h₁ P Q
  have := h₂ P Q
  simp only
  linarith

/-- A function satisfying the parallelogram law and bounded on `G` is zero. -/
theorem eq_zero_of_bounded (h : IsParallelogram q) {C : ℝ} (hC : ∀ P, |q P| ≤ C) (P : G) :
    q P = 0 := by
  by_contra hne
  have hpos : 0 < |q P| := abs_pos.mpr hne
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |q P|)
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg hC0 hpos.le) hk
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at this)
  have hbig : C < (k : ℝ) ^ 2 * |q P| := by
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  have := hC (k • P)
  rw [h.map_nsmul, abs_mul, abs_of_nonneg (by positivity)] at this
  linarith

/-- **Uniqueness of the canonical height.** Two functions satisfying the parallelogram law
within bounded distance of each other coincide. -/
theorem eq_of_bounded_sub (h₁ : IsParallelogram q) {q' : G → ℝ} (h₂ : IsParallelogram q')
    {C : ℝ} (hC : ∀ P, |q P - q' P| ≤ C) : q = q' :=
  funext fun P => sub_eq_zero.mp ((h₁.sub h₂).eq_zero_of_bounded hC P)

end IsParallelogram

/-- **Néron–Tate from `X.classical.neronTate`.** The canonical height `ĥ` exists, satisfies the
parallelogram law, vanishes exactly on torsion, is within bounded distance of `½ h(x)`, is a
quadratic form on multiples (`ĥ([n]P) = n² ĥ(P)`; this gives `ĥ([λ]P) = |λ|²ĥ(P)` on
`ℤ ⊂ ℤ[ζ₃]`), and is the *unique* function with the first and third properties. -/
theorem neronTate_canonical (X : External.ExternalInputs) (F : Type) [Field F] [NumberField F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ hhat : W.toAffine.Point → ℝ,
      IsParallelogram hhat ∧
      (∀ P : W.toAffine.Point, hhat P = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • P = 0) ∧
      (∃ C : ℝ, ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
        |hhat (.some x y h) - genuineWeilHeight F x / 2| ≤ C) ∧
      (∀ (n : ℤ) (P : W.toAffine.Point), hhat (n • P) = (n : ℝ) ^ 2 * hhat P) ∧
      ∀ h' : W.toAffine.Point → ℝ, IsParallelogram h' →
        (∃ C' : ℝ, ∀ (x y : F) (h : W.toAffine.Nonsingular x y),
          |h' (.some x y h) - genuineWeilHeight F x / 2| ≤ C') → h' = hhat := by
  obtain ⟨hhat, hpar, htors, C, hC⟩ := X.classical.neronTate F W
  replace hpar : IsParallelogram hhat := hpar
  refine ⟨hhat, hpar, htors, ⟨C, hC⟩, fun n P => IsParallelogram.map_zsmul hpar P n, ?_⟩
  rintro h' hpar' ⟨C', hC'⟩
  refine hpar'.eq_of_bounded_sub hpar (C := |C'| + |C|) fun P => ?_
  cases P with
  | zero =>
    have e1 : hhat .zero = 0 := IsParallelogram.map_zero hpar
    have e2 : h' .zero = 0 := IsParallelogram.map_zero hpar'
    rw [e1, e2, sub_zero, abs_zero]
    positivity
  | some x y hxy =>
    have h1 := hC x y hxy
    have h2 := hC' x y hxy
    calc |h' (.some x y hxy) - hhat (.some x y hxy)|
        = |(h' (.some x y hxy) - genuineWeilHeight F x / 2) -
            (hhat (.some x y hxy) - genuineWeilHeight F x / 2)| := by ring_nf
      _ ≤ |h' (.some x y hxy) - genuineWeilHeight F x / 2| +
            |hhat (.some x y hxy) - genuineWeilHeight F x / 2| := abs_sub _ _
      _ ≤ |C'| + |C| := add_le_add (h2.trans (le_abs_self _)) (h1.trans (le_abs_self _))

end NeronTate

/-! ### The manuscript's squaring relation on actual curve points -/

theorem eisenstein_sq_ne_zero {z : EisensteinInt} (hz : z ≠ 0) : z ^ 2 ≠ 0 := by
  intro h
  have hn := congrArg Sec6_ZinEisenstein.nrm h
  rw [pow_two, Sec6_ZinEisenstein.nrm_mul] at hn
  have h0 : Sec6_ZinEisenstein.nrm (0 : EisensteinInt) = 0 := by simp [Sec6_ZinEisenstein.nrm]
  rw [h0, mul_self_eq_zero] at hn
  exact hz (Sec6_ZinEisenstein.eq_zero_of_nrm_eq_zero z hn)

section MarkedSquaring

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F] [Module.Finite ℚ E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- The finite rational offset set of the common shift for the pair `(P₁, P₂)`: `0` and the
nonleading characteristic-polynomial coefficients of `x([M₀]P₁)`, `x([M₀]P₂)`. -/
noncomputable def commonShiftOffsets (M0 : ℕ) (P1 P2 : E.points) : Finset ℚ :=
  Sec6_SquaringCompleteness.rationalOffsets (fun j : Fin 2 =>
    fun i : Fin (Module.finrank ℚ E.F) =>
      (Algebra.lmul ℚ E.F
        (Sec6_MarkedSquaring.xCoord (M0 • (![P1, P2] : Fin 2 → E.points) j))).charpoly.coeff i)

/-- **The tube/gate premise of Theorem 6.2 (interface of `Wave3_TubeAndGate`).** For a
height tube `T` and parameters `e, M₀`:

* `dioph`: the manuscript's relation `Sec6_MarkedSquaring.Sq T e M₀ P` (gated norms, Mahler
  lifts, truncated logarithms on `Λ`) is Diophantine over `K` in the coordinates `pointCodingK`;
* `sound`: on `Λ`, its non-identity branch only relates `[z]P` to `[z²]P` (the local
  congruence of `Sec6_SquaringSoundness` together with the Néron–Tate height descent);
* `shift`: for `z ≠ 0`, the §5 single-shift tests hold for one rational common shift of the
  finite offset set (`Sec5_CommonShiftCompleteness`, `Sec6_SquaringCompleteness`).

The identity branch, membership in `Λ`, non-vanishing and the passage from single tests to
`Sq` are proved here, not assumed. -/
def TubeGateSquaringPremise (P Q : E.points) : Prop :=
  ∃ (T : HeightTube K) (e M0 : ℕ),
    (pointCodingK E b).Dioph
        (fun a : Fin 2 → E.points => Sec6_MarkedSquaring.Sq T e M0 P (a 0) (a 1)) ∧
      (∀ z w : EisensteinInt, z ≠ 0 →
        Sec6_MarkedSquaring.Sq T e M0 P (phi P Q z) (phi P Q w) → w = z ^ 2) ∧
      ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
        ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
          Sec6_MarkedSquaring.SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T
            (algebraMap ℚ K.carrier (ξ + a))

variable {E}

theorem phi_mem_Lambda {P Q : E.points} (hB : CMBasis E P Q) (z : EisensteinInt) :
    phi P Q z ∈ Sec6_MarkedSquaring.Lambda E :=
  (Sec6_MarkedSquaring.mem_Lambda _).mpr ((hB.2.2 _).mpr ⟨(z.re, z.im), rfl⟩)

theorem phi_ne_zero {P Q : E.points} (hB : CMBasis E P Q) {z : EisensteinInt} (hz : z ≠ 0) :
    phi P Q z ≠ 0 := fun h => hz (phi_injective hB.2.1 (h.trans (map_zero (phi P Q)).symm))

variable (E)

/-- **Theorem 6.2 for the manuscript's `Sq` on `Λ = [3]E_B(F)`.** Under the tube/gate premise,
`Sec6_MarkedSquaring.Sq T e M₀ P` is a `K`-Diophantine squaring relation on `Λ`:
`Sq([z]P, [w]P) ↔ w = z²` for all `z, w ∈ ℤ[ζ₃]`. -/
theorem theorem_6_2_marked (P Q : E.points) (hB : CMBasis E P Q) (T : HeightTube K) (e M0 : ℕ)
    (hD : (pointCodingK E b).Dioph
      (fun a : Fin 2 → E.points => Sec6_MarkedSquaring.Sq T e M0 P (a 0) (a 1)))
    (hsound : ∀ z w : EisensteinInt, z ≠ 0 →
      Sec6_MarkedSquaring.Sq T e M0 P (phi P Q z) (phi P Q w) → w = z ^ 2)
    (hshift : ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
      ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
        Sec6_MarkedSquaring.SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T
          (algebraMap ℚ K.carrier (ξ + a))) :
    IsDiophSquaring E b P Q (Sec6_MarkedSquaring.Sq T e M0 P) := by
  refine ⟨hD, fun z w => ⟨fun hSq => ?_, ?_⟩⟩
  · by_cases hz : z = 0
    · subst hz
      rcases hSq with ⟨-, hw⟩ | ⟨-, -, h1, -⟩
      · have : w = 0 := phi_injective hB.2.1 (hw.trans (map_zero (phi P Q)).symm)
        rw [this]
        ring
      · exact absurd (map_zero (phi P Q)) h1
    · exact hsound z w hz hSq
  · rintro rfl
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow two_ne_zero, map_zero]
      exact Sec6_MarkedSquaring.sq_identity T e M0 P
    · obtain ⟨ξ, hξ⟩ := hshift z hz
      exact Sec6_MarkedSquaring.sq_of_distinguished_common_shift T e M0 P _ _
        (phi_mem_Lambda hB z) (phi_mem_Lambda hB (z ^ 2)) (phi_ne_zero hB hz)
        (phi_ne_zero hB (eisenstein_sq_ne_zero hz)) ⟨ξ, hξ⟩

/-- **Target 3: `theorem_6_2_bridge`.** From `ConcreteCMRankOne E` and the tube/gate premise,
there are a CM basis `P, Q` of `Λ` and parameters `T, e, M₀` such that the manuscript's
`Sq T e M₀ P` is a `K`-Diophantine squaring relation on `Λ`, and consequently `ℤ · P` with its
`+` and `·` is Diophantine over `K`. -/
theorem theorem_6_2_bridge (hE : ConcreteCMRankOne E)
    (hTG : ∀ P Q : E.points, CMBasis E P Q → TubeGateSquaringPremise E b P Q) :
    ∃ P Q : E.points, CMBasis E P Q ∧ ∃ (T : HeightTube K) (e M0 : ℕ),
      IsDiophSquaring E b P Q (Sec6_MarkedSquaring.Sq T e M0 P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hB⟩ := exists_cmBasis E hE
  obtain ⟨T, e, M0, hD, hsound, hshift⟩ := hTG P Q hB
  have hSq := theorem_6_2_marked E b P Q hB T e M0 hD hsound hshift
  obtain ⟨-, -, hZ, hA, hM⟩ := interpretation_Z_diophK_of_basis E b P Q hB _ hSq
  exact ⟨P, Q, hB, T, e, M0, hSq, hZ, hA, hM⟩

end MarkedSquaring

/-! ## 4. Theorem 7.1: the Diophantine native-integer predicate `Nat_K` -/

section Recognition

open IsDedekindDomain NumberField

/-- The data of `Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm` certifying
`x = n`: the two one-input tests for `α = ρ_E(P')` at `ξ₀` and `ξ₀ + x`, the size bound
`max(1, |n|) ≤ 2^H` with `H = A(α)^{d₁}`, and depth-`t₀H` agreement with `n` at the split fibre
above `p₀`. -/
def NumeratorNormCertificate {K : Type*} [Field K] [NumberField K] (x : K) (n : ℤ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : F) (ξ0 : K)
    (T0 T1 : Finset (HeightOneSpectrum (𝓞 K))) (L : Finset ℕ) (d1 : ℕ) (κ C_H : ℝ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p0 t0 : ℕ),
    (∀ p ∈ L, p.Prime) ∧
    (∀ w ∈ T0, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
    (∀ w ∈ T1, ∃ p ∈ L, (p : 𝓞 K) ∈ w.asIdeal) ∧
    (∀ p ∈ L, ∃ v : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v.asIdeal ∧ 0 < Sec7_NumberFieldRecognition.ord v α) ∧
    0 ≤ κ ∧ 0 ≤ C_H ∧ (Module.finrank ℚ K : ℝ) * κ ≤ d1 ∧
    genuineWeilHeight K ξ0 ≤ C_H * ((∏ w ∈ T0, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ ∧
    genuineWeilHeight K (ξ0 + x) ≤ C_H * ((∏ w ∈ T1, w.asIdeal.absNorm : ℕ) : ℝ) ^ κ ∧
    S.card = Module.finrank ℚ K ∧ (∀ w ∈ S, w.asIdeal.absNorm = p0) ∧ 1 ≤ p0 ∧
    (2 * C_H + Real.log 2) + 2 * Real.log 2 < (t0 : ℝ) * Real.log (p0 : ℝ) ∧
    max 1 n.natAbs ≤ 2 ^ (Sec7_NumeratorIdealNorm.numeratorIdealNorm α ^ d1) ∧
    (x ≠ (n : K) → ∀ w ∈ S,
      ((t0 * Sec7_NumeratorIdealNorm.numeratorIdealNorm α ^ d1 : ℕ) : ℤ) ≤
        Sec7_NumberFieldRecognition.ord w (x - n))

/-- **Soundness of `Nat_K`** (§7.1 + §7.2), by
`Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm`. -/
theorem eq_of_numeratorNormCertificate {K : Type*} [Field K] [NumberField K] {x : K} {n : ℤ}
    (h : NumeratorNormCertificate x n) : x = (n : K) := by
  obtain ⟨F, _, _, α, ξ0, T0, T1, L, d1, κ, C_H, S, p0, t0, hL, hT0, hT1, hcontact, hκ, hCH,
    hExp, hξ, hξx, hS, hNorm, hp0, ht0, hn, hDepth⟩ := h
  exact Sec7_NumeratorIdealNorm.native_integer_of_numeratorIdealNorm α x ξ0 T0 T1 L hL hT0 hT1
    hcontact d1 κ C_H hκ hCH hExp hξ hξx S p0 t0 hS hNorm hp0 ht0 n hn hDepth

variable {K : TotallyRealField} [NumberField K.carrier] (E : MarkedCarrier K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- **The §7 recognition premise.** `Loc x A` is the local part of `Nat_K(x)` on finitely many
curve points `A` (the points `P', W, W' ∈ Λ`, membership of the relevant field elements in the
semilocal ring at `p₀` via Daans, the two one-input tests). It is Diophantine over `K` jointly in
`x` and the `pointCodingK` coordinates of `A`. Six of the points carry the integers of the
r.e. 6-index relation `Rel`. Soundness only has to produce a numerator-norm certificate, which
`eq_of_numeratorNormCertificate` turns into `x = n`. Completeness at every integer is assumed
here; in the manuscript it uses the formal group (`X.classical.formalLog`). -/
structure RecognitionPremise (P : E.points) where
  ι : Type
  [fintype : Fintype ι]
  Loc : K.carrier → (ι → E.points) → Prop
  loc_dioph : IsDiophantineOn (fun v : Unit ⊕ (ι × (Fin 3 × ιb)) → K.carrier =>
    ∃ A : ι → E.points, (∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) ∧
      Loc (v (Sum.inl ())) A)
  idx : Fin 6 → ι
  Rel : Set (Fin 6 → ℤ)
  rel_re : IntREPred Rel
  sound : ∀ (x : K.carrier) (A : ι → E.points) (m : Fin 6 → ℤ), Loc x A →
    (∀ j, A (idx j) = m j • P) → m ∈ Rel → ∃ n : ℤ, NumeratorNormCertificate x n
  complete : ∀ n : ℤ, ∃ (A : ι → E.points) (m : Fin 6 → ℤ),
    Loc (n : K.carrier) A ∧ (∀ j, A (idx j) = m j • P) ∧ m ∈ Rel

attribute [instance] RecognitionPremise.fintype

variable {E b}

/-- The native-integer predicate `Nat_K(x)`. -/
def RecognitionPremise.NatK {P : E.points} (R : RecognitionPremise E b P) (x : K.carrier) :
    Prop :=
  ∃ A : R.ι → E.points, R.Loc x A ∧ ∃ m ∈ R.Rel, ∀ j, A (R.idx j) = m j • P

theorem RecognitionPremise.natK_iff {P : E.points} (R : RecognitionPremise E b P)
    (x : K.carrier) : R.NatK x ↔ ∃ n : ℤ, x = n := by
  constructor
  · rintro ⟨A, hL, m, hm, hA⟩
    obtain ⟨n, hn⟩ := R.sound x A m hL hA hm
    exact ⟨n, eq_of_numeratorNormCertificate hn⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨A, m, hL, hA, hm⟩ := R.complete n
    exact ⟨A, hL, m, hm, hA⟩

/-- A Diophantine predicate in one coordinate gives an `IsDiophantine` predicate. -/
theorem isDiophantine_of_unit {F : Type} [Field F] {Q : F → Prop}
    (h : IsDiophantineOn (fun v : Unit → F => Q (v ()))) : IsDiophantine Q := by
  obtain ⟨m, k, sys, hs⟩ := h
  refine ⟨m, k, fun i =>
    MvPolynomial.rename (Sum.elim (fun _ : Unit => (0 : Fin (m + 1))) Fin.succ) (sys i),
    fun x => (hs (fun _ => x)).trans ?_⟩
  have hc (y : Fin m → F) : (Fin.cons x y : Fin (m + 1) → F) ∘
      Sum.elim (fun _ : Unit => (0 : Fin (m + 1))) Fin.succ = Sum.elim (fun _ : Unit => x) y := by
    funext i
    rcases i with i | i <;> simp
  simp only [MvPolynomial.eval_rename, hc]

/-- **`Nat_K` is Diophantine over `K`.** -/
theorem natK_isDiophantine (hD : External.DPRM_REDiophantine) {P : E.points}
    (hI : IntInterp (pointCodingK E b) P) (R : RecognitionPremise E b P) :
    IsDiophantine R.NatK := by
  have hRel : (pointCodingK E b).Dioph
      (fun a : R.ι → E.points => ∃ m ∈ R.Rel, ∀ j, (a ∘ R.idx) j = m j • P) :=
    (interpreted_dioph_of_re hD hI R.rel_re).pullback R.idx
  have hJoint : IsDiophantineOn (fun v : Unit ⊕ (R.ι × (Fin 3 × ιb)) → K.carrier =>
      ∃ A : R.ι → E.points, (∀ i r, (pointCodingK E b).e (A i) r = v (Sum.inr (i, r))) ∧
        R.Loc (v (Sum.inl ())) A ∧ ∃ m ∈ R.Rel, ∀ j, A (R.idx j) = m j • P) := by
    refine (R.loc_dioph.and (hRel.reindex Sum.inr)).congr fun v => ?_
    constructor
    · rintro ⟨⟨A, hA, hL⟩, ⟨A', hA', hR⟩⟩
      obtain rfl := Coding.eq_of_codes (C := pointCodingK E b) hA' hA
      exact ⟨A', hA, hL, hR⟩
    · rintro ⟨A, hA, hL, hR⟩
      exact ⟨⟨A, hA, hL⟩, ⟨A, hA, hR⟩⟩
  refine isDiophantine_of_unit ((IsDiophantineOn.exists_tuple hJoint).congr fun x => ?_)
  constructor
  · rintro ⟨y, A, -, hL, hR⟩
    exact ⟨A, hL, hR⟩
  · rintro ⟨A, hL, hR⟩
    exact ⟨fun p => (pointCodingK E b).e (A p.1) p.2, A, fun _ _ => rfl, hL, hR⟩

variable (E b)

/-- The interpreted ring of §6 is an `IntInterp` for `pointCodingK`. -/
theorem intInterp_of_squaring (P Q : E.points) (hB : CMBasis E P Q)
    (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaring E b P Q Sq) :
    IntInterp (pointCodingK E b) P := by
  obtain ⟨-, -, -, -, hM⟩ := interpretation_Z_diophK_of_basis E b P Q hB Sq hSq
  refine ⟨add_diophK E b, const_diophK E b, hM, fun m n hmn => ?_⟩
  have := @hB.2.1 (m, 0) (n, 0) (by simp only [zero_smul, add_zero]; exact hmn)
  exact (Prod.mk.inj this).1

/-- **Target 4a: Theorem 7.1.** With DPRM, a CM basis, a `K`-Diophantine squaring relation on
`Λ` and the §7 recognition premise, the native integers `ℤ ⊂ K` are Diophantine over `K`. -/
theorem theorem_7_1_natK (hD : External.DPRM_REDiophantine) (P Q : E.points)
    (hB : CMBasis E P Q) (Sq : E.points → E.points → Prop) (hSq : IsDiophSquaring E b P Q Sq)
    (R : RecognitionPremise E b P) :
    IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = n) := by
  have h := natK_isDiophantine hD (intInterp_of_squaring E b P Q hB Sq hSq) R
  obtain ⟨m, k, sys, hs⟩ := h
  exact ⟨m, k, sys, fun x => (R.natK_iff x).symm.trans (hs x)⟩

end Recognition

/-! ## 5. Theorem 1.1 and the degree-`≤ 4` all-unital-subrings theorem -/

section Assembly

/-- A minimal record with carrier `K`, used only to read off `HasFieldSolution`. -/
noncomputable def carrierRecord (K : Type) [Field K] [CharZero K] : TotallyRealField where
  carrier := K
  deg := 1
  deg_pos := Nat.one_pos
  hasSqrtThree := false
  height _ := 0
  height_nonneg _ := le_rfl
  Place := Empty
  normPlace p := Empty.elim p
  normPlace_ge_two p := Empty.elim p
  val p := Empty.elim p
  ratPrime p := Empty.elim p
  ratPrime_prime p := Empty.elim p
  oddContactNorm _ _ := 1
  oddContactNorm_ge_one _ _ := le_rfl

/-- **Theorem 1.1 from a Diophantine definition of `ℤ`.** For a totally real number field `K`,
`IsDiophantine ℤ` and `X.published.h10Z` give `External.Theorem1_1_Statement K`. -/
theorem theorem1_1_of_isDiophantine (X : External.ExternalInputs) (K : Type) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K]
    (h : IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    External.Theorem1_1_Statement K := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  let f := NumberField.InfinitePlace.embedding_of_isReal
    (NumberField.IsTotallyReal.isReal (K := K) v)
  obtain ⟨r, hr, D, hD⟩ := Sec7_IntegerCoefficients.exists_native_polynomial f h
  refine ⟨⟨r, hr, D, hD⟩, ?_⟩
  let _ : LinearOrder (carrierRecord K).carrier := LinearOrder.lift' f f.injective
  let _ : IsStrictOrderedRing (carrierRecord K).carrier := Function.Injective.isStrictOrderedRing
    f f.map_zero f.map_one f.map_add f.map_mul (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  exact Sec7_IntegerReductionComputable.field_solvability_undecidable (K := carrierRecord K)
    (Sec7_IntegerReduction.polynomialCode D)
    (Sec7_IntegerReduction.polynomialCode_defines_integers hD) X.published.h10Z

variable {K : TotallyRealField} [NumberField K.carrier] (E : MarkedCarrier K) [CharZero E.F]
  [Module.Finite ℚ E.F] {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- **Target 4b: Theorem 1.1, end to end, for a genuine totally real field record.** From
`X : ExternalInputs`, `ConcreteCMRankOne E`, the tube/gate premise of Theorem 6.2 and the §7
recognition premise:

1. there is `D_K ∈ ℤ[X, Y₁, …, Y_r]`, `r ≥ 1`, defining `ℤ` in `K`;
2. Hilbert's tenth problem over `K` is undecidable;
3. `External.Theorem1_1_Statement K`;
4. there is `D₄` of total degree `≤ 4` defining `ℤ` in `K`, with integer witnesses at every
   `n ∈ ℤ`, that defines `ℤ` in **every** unital subring of `K`. -/
theorem theorem_1_1_of_bridges (X : External.ExternalInputs) (hGen : GenuineTotallyReal K)
    (hE : ConcreteCMRankOne E)
    (hTG : ∀ P Q : E.points, CMBasis E P Q → TubeGateSquaringPremise E b P Q)
    (hRec : ∀ P Q : E.points, CMBasis E P Q → RecognitionPremise E b P) :
    ((∃ r : ℕ, 0 < r ∧ ∃ D : MvPolynomial (Fin (r + 1)) ℤ,
        Sec7_IntegerReduction.DefinesNativeIntegers (K := K.carrier) D) ∧
      ¬ ComputablePred (HasFieldSolution K)) ∧
    (haveI : NumberField.IsTotallyReal K.carrier := ⟨hGen.totallyReal⟩;
      External.Theorem1_1_Statement K.carrier) ∧
    (∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K.carrier) D4 ∧
      (∀ n : ℤ, ∃ w : Fin s → ℤ, D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K.carrier) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0)) := by
  obtain ⟨P, Q, hB, T, e, M0, hSq, -⟩ := theorem_6_2_bridge E b hE hTG
  have hNat := theorem_7_1_natK E b X.published.dprm P Q hB _ hSq (hRec P Q hB)
  have : NumberField.IsTotallyReal K.carrier := ⟨hGen.totallyReal⟩
  exact ⟨MainTheorem.polynomial_and_undecidability_of_native_definition K hGen hNat
      X.published.h10Z,
    theorem1_1_of_isDiophantine X K.carrier hNat,
    Sec7_DegreeFourAndSubrings.exists_degree_le_four_all_unital_subrings_totally_real K hGen
      hNat⟩

end Assembly

end TotallyRealH10.Wave3_SquaringAndRecognition

#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.interpretation_Z_diophK
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.interpreted_dioph_of_dioph
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.interpreted_dioph_of_re
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.neronTate_canonical
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.theorem_6_2_marked
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.theorem_6_2_bridge
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.eq_of_numeratorNormCertificate
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.natK_isDiophantine
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.theorem_7_1_natK
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.theorem1_1_of_isDiophantine
#print axioms TotallyRealH10.Wave3_SquaringAndRecognition.theorem_1_1_of_bridges
