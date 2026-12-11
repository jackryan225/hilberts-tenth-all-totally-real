import TotallyRealH10.FieldCoordinateEquations
import TotallyRealH10.Sec6_FieldRestriction
import TotallyRealH10.Sec2_MarkedCurvePoints

set_option autoImplicit false

/-!
# §6, Lane L1: the elliptic curve group law is Diophantine

Points of `E_B : y(y + B) = x³` over `F` are coded by triples `(flag, x, y) ∈ F³`
(`flag = 0` for the point at infinity, `flag = 1` for an affine point). We prove:

* the set of codes of points, the graph of Mathlib's addition (all cases), negation,
  the CM action and multiplication by `3` (hence `Λ = [3]E_B(F)`) are Diophantine over `F`;
* restriction of scalars: every such relation is Diophantine over `K` for a finite
  extension `F/K` (with coordinates in a `K`-basis of `F`);
* interpretation: from a `ConcreteCMRankOne` basis and a Diophantine squaring relation on
  `Λ`, the graph of `EisensteinInt` multiplication on `Λ` (by polarization), the subgroup
  `ℤ · P₀` (by the positive-existential Pell formula) and hence `(ℤ, +, ·)` are
  Diophantine over `K`.
-/

namespace TotallyRealH10.Sec6_EllipticDiophantine

open MvPolynomial
open TotallyRealH10.FieldCoordinateEquations

/-! ## Polynomial functions and a small Diophantine toolkit -/

section Toolkit

variable {F : Type*} [Field F] {σ : Type*}

/-- A function of a coordinate tuple that is given by a polynomial. -/
def IsPolyFn (f : (σ → F) → F) : Prop :=
  ∃ p : MvPolynomial σ F, ∀ x, eval x p = f x

namespace IsPolyFn

theorem const (c : F) : IsPolyFn (σ := σ) (fun _ => c) := ⟨C c, fun _ => eval_C _⟩

theorem var (i : σ) : IsPolyFn (fun x : σ → F => x i) := ⟨X i, fun _ => eval_X _⟩

theorem add {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem sub {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by simp [hp, hq]⟩

theorem mul {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem neg {f : (σ → F) → F} (hf : IsPolyFn f) : IsPolyFn (fun x => -f x) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun x => by simp [hp]⟩

theorem pow {f : (σ → F) → F} (hf : IsPolyFn f) (n : ℕ) : IsPolyFn (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by simp [hp]⟩

end IsPolyFn

theorem dio_eq {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDiophantineOn (fun x => f x = g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact (IsDiophantineOn.equation (p - q)).congr fun x => by simp [hp, hq, sub_eq_zero]

theorem dio_ne {f g : (σ → F) → F} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsDiophantineOn (fun x => f x ≠ g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact (IsDiophantineOn.inequation (p - q)).congr fun x => by simp [hp, hq, sub_eq_zero]

theorem dio_true : IsDiophantineOn (fun _ : σ → F => True) :=
  (IsDiophantineOn.equation (0 : MvPolynomial σ F)).congr fun x => by simp

/-- One existential field variable. -/
theorem dio_exists {P : (σ → F) → F → Prop}
    (h : IsDiophantineOn (fun z : σ ⊕ Unit → F => P (fun i => z (Sum.inl i)) (z (Sum.inr ())))) :
    IsDiophantineOn (fun x => ∃ t, P x t) := by
  refine (IsDiophantineOn.exists_tuple (τ := Unit) h).congr fun x => ?_
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y (), hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩

theorem dio_forall_fin : ∀ (n : ℕ) {P : Fin n → (σ → F) → Prop},
    (∀ i, IsDiophantineOn (P i)) → IsDiophantineOn (fun x => ∀ i, P i x)
  | 0, _, _ => dio_true.congr fun x => by simp
  | n + 1, _, h => ((h 0).and (dio_forall_fin n fun i => h i.succ)).congr fun x => by
      rw [Fin.forall_fin_succ]

theorem dio_forall {ι : Type*} [Finite ι] {P : ι → (σ → F) → Prop}
    (h : ∀ i, IsDiophantineOn (P i)) : IsDiophantineOn (fun x => ∀ i, P i x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine (dio_forall_fin n fun j => h (e.symm j)).congr fun x => ?_
  exact ⟨fun hx i => by simpa using hx (e i), fun hx j => hx _⟩

/-- Restriction of scalars for a single Diophantine predicate: a Diophantine predicate on
`F`-tuples becomes a Diophantine predicate on their `K`-coordinates in a basis. -/
theorem dio_restrict {K : Type*} [Field K] [Algebra K F] {ι : Type*} [Fintype ι] [Finite σ]
    (b : Module.Basis ι K F) {P : (σ → F) → Prop} (h : IsDiophantineOn P) :
    IsDiophantineOn (fun x : σ × ι → K => P (Sec6_FieldRestriction.assemble b x)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨m, k, sys, hs⟩ := h
  let g : (σ ⊕ Fin m) × ι → (σ × ι) ⊕ (Fin m × ι) :=
    fun p => p.1.elim (fun a => Sum.inl (a, p.2)) (fun a => Sum.inr (a, p.2))
  refine IsDiophantineOn.of_system (ι := Fin m × ι) (κ := Fin k × ι)
    (fun ji => rename g (Sec6_FieldRestriction.coefficientComponent (b.coord ji.2)
      (Sec6_FieldRestriction.expandVariables b (sys ji.1)))) fun x => ?_
  rw [hs, Sec6_FieldRestriction.exists_system_iff b sys x]
  simp only [eval_rename, Prod.forall]
  have hg (z : Fin m × ι → K) : (Sum.elim x z ∘ g) =
      fun ji : (σ ⊕ Fin m) × ι => ji.1.elim (fun a => x (a, ji.2)) (fun a => z (a, ji.2)) := by
    funext ⟨j, i⟩
    cases j <;> rfl
  simp only [hg]

end Toolkit

/-- Prove `IsPolyFn f` for an explicit polynomial expression `f`. -/
macro "polyfn" : tactic => `(tactic| repeat (first
  | exact IsPolyFn.var _
  | exact IsPolyFn.const _
  | apply IsPolyFn.sub
  | apply IsPolyFn.add
  | apply IsPolyFn.mul
  | apply IsPolyFn.neg
  | apply IsPolyFn.pow))

/-- Prove `IsDiophantineOn P` for a positive-existential combination of polynomial
equations and inequations. -/
macro "dioph" : tactic => `(tactic| repeat (first
  | exact dio_true
  | apply IsDiophantineOn.and
  | apply IsDiophantineOn.or
  | (apply dio_exists; beta_reduce)
  | (apply dio_ne <;> polyfn)
  | (apply dio_eq <;> polyfn)))


/-! ## Diophantine relations between coded objects -/

/-- An injective coding of objects of type `α` by `ρ`-tuples over `k`, whose image is
Diophantine. -/
structure Coding (k : Type*) [Field k] (α : Type*) (ρ : Type*) where
  e : α → ρ → k
  inj : Function.Injective e
  im : IsDiophantineOn (fun v : ρ → k => ∃ a, e a = v)

namespace Coding

variable {k : Type*} [Field k] {α ρ : Type*} (C : Coding k α ρ)

/-- A relation between `ι`-indexed coded objects is Diophantine if the set of codes of
its solutions is Diophantine. -/
def Dioph {ι : Type*} (R : (ι → α) → Prop) : Prop :=
  IsDiophantineOn (fun x : ι × ρ → k => ∃ a : ι → α, (∀ i r, C.e (a i) r = x (i, r)) ∧ R a)

variable {C}

theorem Dioph.congr {ι : Type*} {R S : (ι → α) → Prop} (h : C.Dioph R) (hRS : ∀ a, R a ↔ S a) :
    C.Dioph S :=
  IsDiophantineOn.congr h fun _ => exists_congr fun a => and_congr_right' (hRS a)

theorem Dioph.or {ι : Type*} {R S : (ι → α) → Prop} (hR : C.Dioph R) (hS : C.Dioph S) :
    C.Dioph (fun a => R a ∨ S a) := by
  refine (IsDiophantineOn.or hR hS).congr fun x => ?_
  constructor
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    · exact ⟨a, ha, Or.inl h⟩
    · exact ⟨a, ha, Or.inr h⟩
  · rintro ⟨a, ha, h | h⟩
    · exact Or.inl ⟨a, ha, h⟩
    · exact Or.inr ⟨a, ha, h⟩

theorem eq_of_codes {ι : Type*} {a b : ι → α} {x : ι × ρ → k} (ha : ∀ i r, C.e (a i) r = x (i, r))
    (hb : ∀ i r, C.e (b i) r = x (i, r)) : a = b :=
  funext fun i => C.inj (funext fun r => (ha i r).trans (hb i r).symm)

theorem Dioph.and {ι : Type*} {R S : (ι → α) → Prop} (hR : C.Dioph R) (hS : C.Dioph S) :
    C.Dioph (fun a => R a ∧ S a) := by
  refine (IsDiophantineOn.and hR hS).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, h⟩, ⟨b, hb, h'⟩⟩
    obtain rfl := eq_of_codes ha hb
    exact ⟨a, ha, h, h'⟩
  · rintro ⟨a, ha, h, h'⟩
    exact ⟨⟨a, ha, h⟩, ⟨a, ha, h'⟩⟩

theorem Dioph.univ (ι : Type*) [Finite ι] : C.Dioph (fun _ : ι → α => True) := by
  classical
  refine (dio_forall fun i => C.im.reindex (fun r : ρ => (i, r))).congr fun x => ?_
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, fun i r => congrFun (ha i) r, trivial⟩
  · rintro ⟨a, ha, -⟩ i
    exact ⟨a i, funext fun r => ha i r⟩

/-- Diophantine conditions on the codes give Diophantine relations. -/
theorem Dioph.of_code {ι : Type*} [Finite ι] {R : (ι → α) → Prop} {P : (ι × ρ → k) → Prop}
    (hP : IsDiophantineOn P) (hR : ∀ a, R a ↔ P (fun p => C.e (a p.1) p.2)) : C.Dioph R := by
  refine (IsDiophantineOn.and (Dioph.univ (C := C) ι) hP).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, hx⟩
    refine ⟨a, ha, (hR a).mpr ?_⟩
    convert hx using 1
    funext p
    exact ha p.1 p.2
  · rintro ⟨a, ha, hRa⟩
    refine ⟨⟨a, ha, trivial⟩, ?_⟩
    convert (hR a).mp hRa using 1
    funext p
    exact (ha p.1 p.2).symm

theorem Dioph.pullback {ι κ : Type*} [Finite ι] {R : (κ → α) → Prop} (h : C.Dioph R)
    (f : κ → ι) : C.Dioph (fun a : ι → α => R (a ∘ f)) := by
  refine (IsDiophantineOn.and (Dioph.univ (C := C) ι)
    (h.reindex (fun p : κ × ρ => (f p.1, p.2)))).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, ⟨b, hb, hR⟩⟩
    refine ⟨a, ha, ?_⟩
    have : b = a ∘ f := funext fun j => C.inj (funext fun r => (hb j r).trans (ha (f j) r).symm)
    show R (a ∘ f)
    rwa [← this]
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, ⟨a ∘ f, fun j r => ha (f j) r, hR⟩⟩

theorem Dioph.exists_ {ι κ : Type*} [Finite κ] [Finite ρ] {R : (ι ⊕ κ → α) → Prop}
    (h : C.Dioph R) : C.Dioph (fun a : ι → α => ∃ b : κ → α, R (Sum.elim a b)) := by
  have h' := IsDiophantineOn.exists_tuple (τ := κ × ρ) (h.reindex (Equiv.sumProdDistrib ι κ ρ))
  refine h'.congr fun x => ?_
  constructor
  · rintro ⟨y, a, ha, hR⟩
    refine ⟨a ∘ Sum.inl, fun i r => ha (Sum.inl i) r, a ∘ Sum.inr, ?_⟩
    simpa using hR
  · rintro ⟨a, ha, b, hR⟩
    refine ⟨fun p => C.e (b p.1) p.2, Sum.elim a b, ?_, hR⟩
    rintro (i | j) r
    · exact ha i r
    · rfl

/-- One existentially quantified coded object. -/
theorem Dioph.exists_one {ι : Type*} [Finite ρ] {R : (ι → α) → α → Prop}
    (h : C.Dioph (fun a : ι ⊕ Unit → α => R (fun i => a (Sum.inl i)) (a (Sum.inr ())))) :
    C.Dioph (fun a : ι → α => ∃ t, R a t) :=
  (Dioph.exists_ (κ := Unit) h).congr fun _ =>
    ⟨fun ⟨b, hb⟩ => ⟨b (), hb⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩⟩

theorem Dioph.pull1 {ι : Type*} [Finite ι] {Rel : α → Prop}
    (h : C.Dioph (fun a : Fin 1 → α => Rel (a 0))) (i : ι) :
    C.Dioph (fun a : ι → α => Rel (a i)) :=
  (h.pullback ![i]).congr fun _ => by simp

theorem Dioph.pull2 {ι : Type*} [Finite ι] {Rel : α → α → Prop}
    (h : C.Dioph (fun a : Fin 2 → α => Rel (a 0) (a 1))) (i j : ι) :
    C.Dioph (fun a : ι → α => Rel (a i) (a j)) :=
  (h.pullback ![i, j]).congr fun _ => by simp

theorem Dioph.pull3 {ι : Type*} [Finite ι] {Rel : α → α → α → Prop}
    (h : C.Dioph (fun a : Fin 3 → α => Rel (a 0) (a 1) (a 2))) (i j l : ι) :
    C.Dioph (fun a : ι → α => Rel (a i) (a j) (a l)) :=
  (h.pullback ![i, j, l]).congr fun _ => by simp

theorem Dioph.eq {ι : Type*} [Finite ι] [Finite ρ] (i j : ι) :
    C.Dioph (fun a : ι → α => a i = a j) :=
  Dioph.of_code (dio_forall fun r => dio_eq (IsPolyFn.var (i, r)) (IsPolyFn.var (j, r)))
    fun a => ⟨fun h r => by simp only [h], fun h => C.inj (funext h)⟩

end Coding

/-! ## Points of `E_B : y (y + B) = x³` and their codes -/

section Curve

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (B : F)

/-- The CM curve `E_B : y² + B y = x³` (the model `⟨0, 0, B, 0, 0⟩`). -/
abbrev cmCurve : WeierstrassCurve F := Sec2_MarkedCurvePoints.model B

/-- The nonsingular points of `E_B` over `F`, with Mathlib's group law. -/
abbrev Pt := (cmCurve B).toAffine.Point

/-- The code `(flag, x, y) ∈ F³` of a point: `(0,0,0)` for `0`, `(1, x, y)` for `(x, y)`. -/
def enc : Pt B → Fin 3 → F
  | .zero => ![0, 0, 0]
  | .some x y _ => ![1, x, y]

@[simp] lemma enc_zero : enc B .zero = ![0, 0, 0] := rfl

@[simp] lemma enc_zero' : enc B 0 = ![0, 0, 0] := rfl

@[simp] lemma enc_some {x y : F} (h : (cmCurve B).toAffine.Nonsingular x y) :
    enc B (.some x y h) = ![1, x, y] := rfl

theorem enc_injective : Function.Injective (enc B) := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPQ
  · rfl
  · simpa using congrFun hPQ 0
  · simpa using congrFun hPQ 0
  · have h1 := congrFun hPQ 1
    have h2 := congrFun hPQ 2
    simp only [enc_some, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h1 h2
    subst h1 h2
    rfl

/-- The polynomial conditions cutting out the codes of points. -/
def ValidCode (v : Fin 3 → F) : Prop :=
  (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 1 ∧ v 2 * (v 2 + B) = v 1 ^ 3)

theorem exists_enc_iff [NeZero (3 : F)] (hB : B ≠ 0) (v : Fin 3 → F) :
    (∃ P, enc B P = v) ↔ ValidCode B v := by
  constructor
  · rintro ⟨_ | ⟨x, y, h⟩, rfl⟩
    · left
      simp
    · right
      refine ⟨by simp, ?_⟩
      simpa using (Sec2_MarkedCurvePoints.model_equation B x y).mp h.1
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h⟩)
    · exact ⟨.zero, by funext i; fin_cases i <;> simp [h0, h1, h2]⟩
    · exact ⟨.some (v 1) (v 2) (Sec2_MarkedCurvePoints.model_nonsingular hB h),
        by funext i; fin_cases i <;> simp [h0]⟩

theorem validCode_dioph : IsDiophantineOn (ValidCode B) := by
  unfold ValidCode
  dioph

/-- The coding of points of `E_B(F)` by `F³`. -/
def ptCoding [NeZero (3 : F)] (hB : B ≠ 0) : Coding F (Pt B) (Fin 3) where
  e := enc B
  inj := enc_injective B
  im := (validCode_dioph B).congr fun v => (exists_enc_iff B hB v).symm

variable [NeZero (3 : F)] (hB : B ≠ 0)

/-! ### The point at infinity, constant points, negation, CM -/

theorem zero_dioph : (ptCoding B hB).Dioph (fun a : Fin 1 → Pt B => a 0 = 0) := by
  refine Coding.Dioph.of_code (P := fun x => x (0, 0) = 0) (by dioph) fun a => ?_
  show a 0 = 0 ↔ enc B (a 0) 0 = 0
  rcases a 0 with _ | ⟨x, y, h⟩
  · simp [Point.zero_def]
  · simp only [enc_some, Matrix.cons_val_zero, one_ne_zero, iff_false]
    exact Point.some_ne_zero h

theorem const_dioph (P₀ : Pt B) : (ptCoding B hB).Dioph (fun a : Fin 1 → Pt B => a 0 = P₀) :=
  Coding.Dioph.of_code (P := fun x => ∀ r, x (0, r) = enc B P₀ r)
    (dio_forall fun r => dio_eq (IsPolyFn.var _) (IsPolyFn.const _))
    fun a => ⟨fun h r => by show enc B (a 0) r = enc B P₀ r; rw [h], fun h => enc_injective B (funext h)⟩

/-- Coordinates of negation: `-(x, y) = (x, -y - B)`. -/
def NegCode (u v : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 = 1 ∧ v 0 = 1 ∧ v 1 = u 1 ∧ v 2 = -u 2 - B)

omit [NeZero (3 : F)] in
theorem neg_iff (P Q : Pt B) : Q = -P ↔ NegCode B (enc B P) (enc B Q) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · simp [NegCode, ← Point.zero_def]
  · simp [NegCode, ← Point.zero_def]
  · simp [NegCode, Point.neg_some]
  · simp [NegCode, Point.neg_some, Sec2_MarkedCurvePoints.model]

theorem neg_dioph : (ptCoding B hB).Dioph (fun a : Fin 2 → Pt B => a 1 = -a 0) :=
  Coding.Dioph.of_code
    (P := fun x => NegCode B (fun r => x (0, r)) (fun r => x (1, r))) (by unfold NegCode; dioph)
    fun a => neg_iff B (a 0) (a 1)

/-- The coordinate formula of the CM action `[ζ](x, y) = (ζ x, y)` (cf.
`MarkedCarrier.CMCoordinates`). -/
def CMRel (ζ : F) : Pt B → Pt B → Prop
  | .zero, .zero => True
  | .some x y _, .some x' y' _ => x' = ζ * x ∧ y' = y
  | _, _ => False

def CMCode (ζ : F) (u v : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 = 1 ∧ v 0 = 1 ∧ v 1 = ζ * u 1 ∧ v 2 = u 2)

omit [NeZero (3 : F)] in
theorem cm_iff (ζ : F) (P Q : Pt B) : CMRel B ζ P Q ↔ CMCode ζ (enc B P) (enc B Q) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩ <;> simp [CMRel, CMCode]

theorem cm_dioph (ζ : F) : (ptCoding B hB).Dioph (fun a : Fin 2 → Pt B => CMRel B ζ (a 0) (a 1)) :=
  Coding.Dioph.of_code
    (P := fun x => CMCode ζ (fun r => x (0, r)) (fun r => x (1, r))) (by unfold CMCode; dioph)
    fun a => cm_iff B ζ (a 0) (a 1)

end Curve

/-! ### The graph of addition -/

section Addition

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (B : F)

/-- The slope of the chord/tangent, as a Diophantine condition. -/
def SlopeCode (x₁ x₂ y₁ y₂ l : F) : Prop :=
  (x₁ ≠ x₂ ∧ l * (x₁ - x₂) = y₁ - y₂) ∨
  (x₁ = x₂ ∧ ((2 * y₁ + B ≠ 0 ∧ l * (2 * y₁ + B) = 3 * x₁ ^ 2) ∨ (2 * y₁ + B = 0 ∧ l = 0)))

/-- Coordinates of `w = u + v`, covering `u = 0`, `v = 0`, `u = -v`, doubling and the chord. -/
def AddCode (u v w : Fin 3 → F) : Prop :=
  (u 0 = 0 ∧ w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = v 2) ∨
  (v 0 = 0 ∧ w 0 = u 0 ∧ w 1 = u 1 ∧ w 2 = u 2) ∨
  (u 0 = 1 ∧ v 0 = 1 ∧ u 1 = v 1 ∧ u 2 = -v 2 - B ∧ w 0 = 0) ∨
  (u 0 = 1 ∧ v 0 = 1 ∧ (u 1 ≠ v 1 ∨ u 2 ≠ -v 2 - B) ∧
    ∃ l, SlopeCode B (u 1) (v 1) (u 2) (v 2) l ∧
      w 0 = 1 ∧ w 1 = l ^ 2 - u 1 - v 1 ∧ w 2 = -(l * (w 1 - u 1) + u 2) - B)

variable [DecidableEq F]

theorem slopeCode_iff {x₁ x₂ y₁ y₂ l : F} (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂ - B)) :
    SlopeCode B x₁ x₂ y₁ y₂ l ↔ l = (cmCurve B).toAffine.slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (cmCurve B).toAffine.negY x₁ y₂ := by
      simpa [Sec2_MarkedCurvePoints.model] using fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl hy]
    have hden : y₁ - (cmCurve B).toAffine.negY x₁ y₁ = 2 * y₁ + B := by
      simp [Sec2_MarkedCurvePoints.model]; ring
    have hnum : 3 * x₁ ^ 2 + 2 * (cmCurve B).a₂ * x₁ + (cmCurve B).a₄ - (cmCurve B).a₁ * y₁ =
        3 * x₁ ^ 2 := by
      simp [Sec2_MarkedCurvePoints.model]
    rw [hden, hnum]
    simp only [SlopeCode, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    by_cases hd : 2 * y₁ + B = 0
    · simp [hd]
    · simp only [hd, not_false_eq_true, true_and, false_and, or_false]
      exact ⟨fun h => eq_div_of_mul_eq hd h, fun h => by rw [h, div_mul_cancel₀ _ hd]⟩
  · rw [slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [SlopeCode, hx, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    exact ⟨fun h => eq_div_of_mul_eq hd h, fun h => by rw [h, div_mul_cancel₀ _ hd]⟩

omit [DecidableEq F] in
@[simp] lemma zero_add' (P : Pt B) [DecidableEq F] : (Point.zero : Pt B) + P = P := zero_add P

omit [DecidableEq F] in
@[simp] lemma add_zero' (P : Pt B) [DecidableEq F] : P + (Point.zero : Pt B) = P := add_zero P

/-- The graph of Mathlib's addition on `E_B(F)` in coordinates. -/
theorem add_iff (P Q R : Pt B) : R = P + Q ↔ AddCode B (enc B P) (enc B Q) (enc B R) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode]
  · by_cases hxy : x₁ = x₂ ∧ y₁ = -y₂ - B
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl (by simp [Sec2_MarkedCurvePoints.model])]
      rcases R with _ | ⟨x, y, h⟩ <;> simp [AddCode, Point.zero_def]
    · have hxy' : ¬(x₁ = x₂ ∧ y₁ = (cmCurve B).toAffine.negY x₂ y₂) := by
        simpa [Sec2_MarkedCurvePoints.model] using hxy
      rw [Point.add_some hxy']
      have hor : x₁ ≠ x₂ ∨ y₁ ≠ -y₂ - B := by tauto
      rcases R with _ | ⟨x, y, h⟩
      · simp only [enc_zero, enc_some, AddCode]
        simp [hxy]
      · simp only [enc_some, Point.some.injEq]
        generalize hℓ : (cmCurve B).toAffine.slope x₁ x₂ y₁ y₂ = ℓ
        have hl : ∀ l, SlopeCode B x₁ x₂ y₁ y₂ l ↔ l = ℓ := fun l => hℓ ▸ slopeCode_iff B hxy
        have hX : (cmCurve B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
          simp [Sec2_MarkedCurvePoints.model]
        have hY : (cmCurve B).toAffine.addY x₁ x₂ y₁ ℓ =
            -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) - B := by
          simp [addY, Sec2_MarkedCurvePoints.model]
        rw [hX, hY]
        unfold AddCode
        constructor
        · rintro ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simpa using hor, ℓ, (hl ℓ).mpr rfl,
            by simp, by simp, by simp⟩))
        · rintro (⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, -, -, h0⟩ | ⟨-, -, -, l, hl', -, h1, h2⟩)
          · simp at h0
          · simp at h0
          · simp at h0
          · obtain rfl := (hl l).mp hl'
            simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, Matrix.cons_val_zero] at h1 h2
            exact ⟨h1, by rw [h2, h1]⟩

variable [NeZero (3 : F)] (hB : B ≠ 0)

theorem add_dioph : (ptCoding B hB).Dioph (fun a : Fin 3 → Pt B => a 2 = a 0 + a 1) :=
  Coding.Dioph.of_code
    (P := fun x => AddCode B (fun r => x (0, r)) (fun r => x (1, r)) (fun r => x (2, r)))
    (by unfold AddCode SlopeCode; dioph)
    fun a => add_iff B (a 0) (a 1) (a 2)

end Addition

/-! ## Relations derived from the group law (over any coding) -/

namespace Coding

variable {k : Type*} [Field k] {α ρ : Type*} {C : Coding k α ρ}

theorem Dioph.add_at [Add α] {ι : Type*} [Finite ι]
    (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) (i j l : ι) :
    C.Dioph (fun a : ι → α => a l = a i + a j) :=
  hadd.pull3 (Rel := fun x y z => z = x + y) i j l

theorem three_nsmul_eq {G : Type*} [AddMonoid G] (T : G) : (3 : ℕ) • T = T + T + T := by
  rw [succ_nsmul, two_nsmul]

variable [Finite ρ]

/-- Multiplication by `3`: `[3] P = Q`. -/
theorem Dioph.triple_of_add [AddMonoid α] (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 2 → α => (3 : ℕ) • a 0 = a 1) := by
  refine (Dioph.exists_one (R := fun a t => t = a 0 + a 0 ∧ a 1 = t + a 0)
    ((hadd.add_at _ _ _).and (hadd.add_at _ _ _))).congr fun a => ?_
  rw [three_nsmul_eq]
  exact ⟨fun ⟨t, ht, h⟩ => by rw [h, ht], fun h => ⟨_, rfl, h.symm⟩⟩

/-- Membership in `Λ = [3] E(F)`. -/
theorem Dioph.mem_three_of_add [AddMonoid α]
    (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 1 → α => ∃ T, (3 : ℕ) • T = a 0) :=
  Dioph.exists_one (R := fun a t => (3 : ℕ) • t = a 0)
    ((hadd.triple_of_add).pull2 (Rel := fun x y => (3 : ℕ) • x = y) _ _)

/-- Negation from addition. -/
theorem Dioph.neg_of_add [AddGroup α] (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1)) :
    C.Dioph (fun a : Fin 2 → α => a 1 = -a 0) := by
  refine (Dioph.exists_one (R := fun a t => t = t + t ∧ t = a 0 + a 1)
    ((hadd.add_at _ _ _).and (hadd.add_at _ _ _))).congr fun a => ?_
  constructor
  · rintro ⟨t, ht, h⟩
    have : t = 0 := by simpa using ht
    subst this
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  · intro h
    exact ⟨0, by simp, by rw [h, add_neg_cancel]⟩

end Coding

/-! ## Restriction of scalars from `F` to `K` -/

section Restriction

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ιb : Type*} [Fintype ιb]
  (b : Module.Basis ιb K F)

theorem eq_sum_basis_iff (v : F) (c : ιb → K) :
    v = ∑ j, c j • b j ↔ ∀ j, b.repr v j = c j := by
  rw [← b.equivFun_symm_apply, LinearEquiv.eq_symm_apply, funext_iff]
  simp [Module.Basis.equivFun_apply]

variable {α ρ : Type*} [Finite ρ]

theorem dioph_restrict_raw (C : Coding F α ρ) {ι : Type*} [Finite ι] {R : (ι → α) → Prop}
    (h : C.Dioph R) :
    IsDiophantineOn (fun x : ι × (ρ × ιb) → K =>
      ∃ a : ι → α, (∀ i r, b.repr (C.e (a i) r.1) r.2 = x (i, r)) ∧ R a) := by
  have h1 := (dio_restrict (σ := ι × ρ) b h).reindex
    (fun p : (ι × ρ) × ιb => (p.1.1, (p.1.2, p.2)))
  refine h1.congr fun x => exists_congr fun a => and_congr_left' ?_
  simp only [Sec6_FieldRestriction.assemble, Function.comp_apply, eq_sum_basis_iff, Prod.forall]

/-- The `K`-coordinates (in the basis `b`) of a coding over `F`. -/
noncomputable def Coding.restrict (C : Coding F α ρ) : Coding K α (ρ × ιb) where
  e a r := b.repr (C.e a r.1) r.2
  inj _ _ h := C.inj (funext fun r => b.repr.injective (Finsupp.ext fun j =>
    congrFun h (r, j)))
  im := ((dioph_restrict_raw b C (Coding.Dioph.univ (C := C) Unit)).reindex
      (fun r : Unit × (ρ × ιb) => r.2)).congr fun _ =>
    ⟨fun ⟨a, ha, _⟩ => ⟨a (), funext fun r => ha () r⟩,
      fun ⟨a, ha⟩ => ⟨fun _ => a, fun _ r => congrFun ha r, trivial⟩⟩

/-- **Restriction of scalars.** A relation Diophantine over `F` is Diophantine over `K`. -/
theorem Coding.Dioph.restrict {C : Coding F α ρ} {ι : Type*} [Finite ι] {R : (ι → α) → Prop}
    (h : C.Dioph R) : (C.restrict b).Dioph R :=
  dioph_restrict_raw b C h

end Restriction

/-! ## Interpretation of `(ℤ, +, ·)` inside `Λ = ℤ[ζ₃] · P₀` -/

section Interpretation

local notation "R" => TotallyRealH10.EisensteinInt

lemma eis_eq_of_add_self_eq {c d : R} (h : c + c = d + d) : c = d := by
  have h1 := congrArg TotallyRealH10.EisensteinInt.re h
  have h2 := congrArg TotallyRealH10.EisensteinInt.im h
  simp only [TotallyRealH10.EisensteinInt.add_re, TotallyRealH10.EisensteinInt.add_im] at h1 h2
  exact TotallyRealH10.EisensteinInt.ext (by omega) (by omega)

lemma eis_intCast_re (n : ℤ) : ((n : R)).re = n := rfl
lemma eis_intCast_im (n : ℤ) : ((n : R)).im = 0 := rfl

/-- The positive-existential formula for `ℤ ⊂ ℤ[ζ₃]`; it is literally the formula
`Sec6_ZinEisenstein.IsRationalIntPE`, so `Sec6_ZinEisenstein.isRationalIntPE_iff`
discharges the hypothesis `hZ` below. -/
def PellFormula (z : R) : Prop :=
  z = 0 ∨
  ∃ x y q u v w a b c : R,
    x ^ 2 - 2 * y ^ 2 = 1 ∧
    y * a = (2 * b - 1) * (3 * c - 1) ∧
    y = z * q ∧
    u ^ 2 - 2 * (2 * x * y * v) ^ 2 = 1 ∧
    z - v = 4 * y ^ 2 * w

/-- The Pell formula flattened into atomic graphs `Mul a b c` (`c = a b`), `Add a b c`
(`c = a + b`), `One o` and `Zero z`, all variables ranging over `L`. -/
def PellShape {β : Type*} (L : β → Prop) (Mul Add : β → β → β → Prop) (One Zero : β → Prop)
    (z : β) : Prop :=
  Zero z ∨
  ∃ x, L x ∧ ∃ y, L y ∧ ∃ q, L q ∧ ∃ u, L u ∧ ∃ v, L v ∧ ∃ w, L w ∧ ∃ a, L a ∧ ∃ b, L b ∧
  ∃ c, L c ∧ ∃ o, L o ∧ One o ∧
  -- `x² = 1 + 2 y²`
  ∃ x2, L x2 ∧ Mul x x x2 ∧ ∃ y2, L y2 ∧ Mul y y y2 ∧ ∃ s1, L s1 ∧ Add o y2 s1 ∧
  Add s1 y2 x2 ∧
  -- `y a = (2 b - 1)(3 c - 1)`
  ∃ m, L m ∧ Mul y a m ∧ ∃ b1, L b1 ∧ ∃ bb, L bb ∧ Add b b bb ∧ Add b1 o bb ∧
  ∃ c1, L c1 ∧ ∃ cc, L cc ∧ Add c c cc ∧ ∃ ccc, L ccc ∧ Add cc c ccc ∧ Add c1 o ccc ∧
  Mul b1 c1 m ∧
  -- `y = z q`
  Mul z q y ∧
  -- `u² = 1 + 2 (2 x y v)²`
  ∃ u2, L u2 ∧ Mul u u u2 ∧ ∃ xy, L xy ∧ Mul x y xy ∧ ∃ xyv, L xyv ∧ Mul xy v xyv ∧
  ∃ t, L t ∧ Add xyv xyv t ∧ ∃ t2, L t2 ∧ Mul t t t2 ∧ ∃ s2, L s2 ∧ Add o t2 s2 ∧
  Add s2 t2 u2 ∧
  -- `z = v + 4 y² w`
  ∃ g, L g ∧ Mul y2 w g ∧ ∃ g2, L g2 ∧ Add g g g2 ∧ ∃ g4, L g4 ∧ Add g2 g2 g4 ∧ Add v g4 z

/-- Transport of `PellShape` along a bijection onto `L` respecting the atoms. -/
theorem pellShape_transfer {β γ : Type*} (φ : γ → β) (L : β → Prop)
    (Mb Ab : β → β → β → Prop) (Ob Zb : β → Prop) (Mr Ar : γ → γ → γ → Prop) (Or Zr : γ → Prop)
    (hL : ∀ (Φ : β → Prop), (∃ X, L X ∧ Φ X) ↔ ∃ r, Φ (φ r))
    (hM : ∀ a b c, Mb (φ a) (φ b) (φ c) ↔ Mr a b c) (hA : ∀ a b c, Ab (φ a) (φ b) (φ c) ↔ Ar a b c)
    (hO : ∀ a, Ob (φ a) ↔ Or a) (hZ : ∀ a, Zb (φ a) ↔ Zr a) (z : γ) :
    PellShape L Mb Ab Ob Zb (φ z) ↔ PellShape (fun _ => True) Mr Ar Or Zr z := by
  simp only [PellShape, hL, hM, hA, hO, hZ, true_and]

/-- The ring version of `PellShape` is the Pell formula. -/
theorem pellShape_ring_iff (z : R) :
    PellShape (fun _ => True) (fun a b c => c = a * b) (fun a b c => c = a + b) (fun o => o = 1)
      (fun z => z = z + z) z ↔ PellFormula z := by
  simp only [PellShape, PellFormula, true_and]
  constructor
  · rintro (h0 | ⟨x, y, q, u, v, w, a, b, c, o, rfl, x2, rfl, y2, rfl, s1, rfl, hx2, m, rfl,
      b1, bb, rfl, hbb, c1, cc, rfl, ccc, rfl, hccc, hm, hy, u2, rfl, xy, rfl, xyv, rfl, t, rfl,
      t2, rfl, s2, rfl, hu2, g, rfl, g2, rfl, g4, rfl, hz⟩)
    · left
      linear_combination -h0
    · right
      have hb1 : b1 = 2 * b - 1 := by linear_combination -hbb
      have hc1 : c1 = 3 * c - 1 := by linear_combination -hccc
      subst hb1 hc1
      exact ⟨x, y, q, u, v, w, a, b, c, by linear_combination hx2, hm, hy,
        by linear_combination hu2, by linear_combination hz⟩
  · rintro (h0 | ⟨x, y, q, u, v, w, a, b, c, h1, h2, h3, h4, h5⟩)
    · left
      rw [h0]
      ring
    · right
      refine ⟨x, y, q, u, v, w, a, b, c, 1, rfl, _, rfl, _, rfl, _, rfl, ?_, _, rfl,
        2 * b - 1, _, rfl, by ring, 3 * c - 1, _, rfl, _, rfl, by ring, h2, h3, _, rfl, _, rfl,
        _, rfl, _, rfl, _, rfl, _, rfl, ?_, _, rfl, _, rfl, _, rfl, ?_⟩
      · linear_combination h1
      · linear_combination h4
      · linear_combination h5

variable {α : Type*} [AddCommGroup α] (P Q : α)

/-- `a + b ω ↦ a • P + b • Q`: the identification `ℤ[ζ₃] ≅ Λ` given by a CM basis. -/
def phi : R →+ α where
  toFun z := z.re • P + z.im • Q
  map_zero' := by simp
  map_add' z w := by
    simp only [TotallyRealH10.EisensteinInt.add_re, TotallyRealH10.EisensteinInt.add_im,
      add_zsmul]
    abel

theorem phi_apply (z : R) : phi P Q z = z.re • P + z.im • Q := rfl

theorem phi_intCast (n : ℤ) : phi P Q n = n • P := by
  rw [phi_apply, eis_intCast_re, eis_intCast_im, zero_smul, add_zero]

theorem phi_one : phi P Q 1 = P := by
  simpa using phi_intCast P Q 1

variable {P Q}

theorem phi_injective (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) :
    Function.Injective (phi P Q) := by
  intro z w h
  have := @hinj (z.re, z.im) (w.re, w.im) h
  simp only [Prod.mk.injEq] at this
  exact TotallyRealH10.EisensteinInt.ext this.1 this.2

variable (P Q)

/-- Membership in `Λ = φ(ℤ[ζ₃])`. -/
def InLam (A : α) : Prop := ∃ z, A = phi P Q z

/-- The graph of `ℤ[ζ₃]`-multiplication transported to `Λ`. -/
def MulG (A B C : α) : Prop := ∃ z w, A = phi P Q z ∧ B = phi P Q w ∧ C = phi P Q (z * w)

theorem exists_inLam (Φ : α → Prop) : (∃ X, InLam P Q X ∧ Φ X) ↔ ∃ r, Φ (phi P Q r) :=
  ⟨fun ⟨_, ⟨r, hr⟩, h⟩ => ⟨r, hr ▸ h⟩, fun ⟨r, h⟩ => ⟨_, ⟨r, rfl⟩, h⟩⟩

theorem inLam_iff_mem_three (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔
      ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) (A : α) :
    (∃ T : α, (3 : ℕ) • T = A) ↔ InLam P Q A := by
  rw [hΛ]
  exact ⟨fun ⟨v, hv⟩ => ⟨⟨v.1, v.2⟩, hv.symm⟩, fun ⟨z, hz⟩ => ⟨(z.re, z.im), hz.symm⟩⟩

variable {P Q}

theorem mulG_phi (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (a b c : R) :
    MulG P Q (phi P Q a) (phi P Q b) (phi P Q c) ↔ c = a * b := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨z, w, hz, hw, hc⟩
    rw [inj hz, inj hw]
    exact inj hc
  · rintro rfl
    exact ⟨a, b, rfl, rfl, rfl⟩

theorem add_phi (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (a b c : R) :
    phi P Q c = phi P Q a + phi P Q b ↔ c = a + b := by
  rw [← map_add]
  exact (phi_injective hinj).eq_iff

/-- The polarization formula on `Λ` defining the graph of multiplication from squaring. -/
def MulFormula (Sq : α → α → Prop) (A B C : α) : Prop :=
  InLam P Q A ∧ InLam P Q B ∧ InLam P Q C ∧
  ∃ S, InLam P Q S ∧ S = A + B ∧ ∃ T, InLam P Q T ∧ Sq S T ∧
  ∃ U, InLam P Q U ∧ Sq A U ∧ ∃ V, InLam P Q V ∧ Sq B V ∧
  ∃ W, InLam P Q W ∧ W = U + V ∧ ∃ X, InLam P Q X ∧ X = W + C ∧ T = X + C

/-- **Polarization** `2ab = (a + b)² - a² - b²`. -/
theorem mulFormula_iff (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSq : ∀ z w : R, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) (A B C : α) :
    MulFormula (P := P) (Q := Q) Sq A B C ↔ MulG P Q A B C := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, _, ⟨s, rfl⟩, hS, _, ⟨t, rfl⟩, hT, _, ⟨u, rfl⟩, hU,
      _, ⟨v, rfl⟩, hV, _, ⟨w, rfl⟩, hW, _, ⟨x, rfl⟩, hX, hTX⟩
    rw [add_phi hinj] at hS hW hX hTX
    rw [hSq] at hT hU hV
    subst hS hT hU hV hW hX
    refine (mulG_phi hinj a b c).mpr (eis_eq_of_add_self_eq ?_)
    linear_combination -hTX
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    refine ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨_, rfl⟩, phi P Q (a + b), ⟨_, rfl⟩, map_add _ _ _,
      phi P Q ((a + b) ^ 2), ⟨_, rfl⟩, (hSq _ _).mpr rfl, phi P Q (a ^ 2), ⟨_, rfl⟩,
      (hSq _ _).mpr rfl, phi P Q (b ^ 2), ⟨_, rfl⟩, (hSq _ _).mpr rfl, phi P Q (a ^ 2 + b ^ 2),
      ⟨_, rfl⟩, map_add _ _ _, phi P Q (a ^ 2 + b ^ 2 + a * b), ⟨_, rfl⟩, map_add _ _ _, ?_⟩
    rw [← map_add]
    congr 1
    ring

/-- The Pell formula on `Λ`. -/
def PtPell (A : α) : Prop :=
  PellShape (InLam P Q) (MulG P Q) (fun A B C => C = A + B) (fun X => X = P) (fun X => X = X + X) A

theorem ptPell_phi_iff (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q)) (z : R) :
    PtPell (P := P) (Q := Q) (phi P Q z) ↔ PellFormula z := by
  rw [PtPell, pellShape_transfer (phi P Q) (InLam P Q) _ _ _ _
    (fun a b c => c = a * b) (fun a b c => c = a + b) (fun o => o = 1) (fun z => z = z + z)
    (exists_inLam P Q) (mulG_phi hinj) (add_phi hinj) ?_ ?_ z, pellShape_ring_iff]
  · intro a
    exact ⟨fun h => phi_injective hinj (h.trans (phi_one P Q).symm),
      fun h => h ▸ phi_one P Q⟩
  · intro a
    exact add_phi hinj a a a

end Interpretation

/-! ## Diophantine definability of the interpreted structures -/

section InterpretationDioph

local notation "𝓔" => TotallyRealH10.EisensteinInt

variable {k : Type*} [Field k] {α ρ : Type*} [AddCommGroup α] [Finite ρ] {C : Coding k α ρ}
  {P Q : α}

theorem mulG_phi_left (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (a b : 𝓔) (Z : α) : MulG P Q (phi P Q a) (phi P Q b) Z ↔ Z = phi P Q (a * b) := by
  have inj := phi_injective hinj
  constructor
  · rintro ⟨z, w, hz, hw, rfl⟩
    rw [inj hz, inj hw]
  · rintro rfl
    exact ⟨a, b, rfl, rfl, rfl⟩

/-- `Λ` is Diophantine (as `[3] E(F)`), in its `ℤ[ζ₃]`-parametrized form. -/
theorem inLam_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) :
    C.Dioph (fun a : Fin 1 → α => InLam P Q (a 0)) :=
  hadd.mem_three_of_add.congr fun a => inLam_iff_mem_three P Q hΛ (a 0)

/-- **The graph of `ℤ[ζ₃]`-multiplication on `Λ` is Diophantine** (polarization). -/
theorem mulG_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) :
    C.Dioph (fun a : Fin 3 → α => MulG P Q (a 0) (a 1) (a 2)) := by
  have hL := inLam_dioph hadd hΛ
  refine Coding.Dioph.congr
    (R := fun a => MulFormula (P := P) (Q := Q) Sq (a 0) (a 1) (a 2)) ?_
    fun a => mulFormula_iff hinj Sq hSq _ _ _
  unfold MulFormula
  repeat (first
    | exact hL.pull1 (Rel := InLam P Q) _
    | exact hSqD.pull2 (Rel := Sq) _ _
    | exact hadd.add_at _ _ _
    | apply Coding.Dioph.and
    | (apply Coding.Dioph.exists_one; beta_reduce))

/-- **The rational integers `ℤ · P ⊂ Λ` are Diophantine** (Pell formula). -/
theorem zset_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hP : C.Dioph (fun a : Fin 1 → α => a 0 = P))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : 𝓔, PellFormula z ↔ ∃ n : ℤ, z = n) :
    C.Dioph (fun a : Fin 1 → α => ∃ n : ℤ, a 0 = n • P) := by
  have hL := inLam_dioph hadd hΛ
  have hM := mulG_dioph hadd hΛ hinj Sq hSqD hSq
  refine Coding.Dioph.congr
    (R := fun a => InLam P Q (a 0) ∧ PtPell (P := P) (Q := Q) (a 0)) ?_ fun a => ?_
  · unfold PtPell PellShape
    repeat (first
      | exact hL.pull1 (Rel := InLam P Q) _
      | exact hM.pull3 (Rel := MulG P Q) _ _ _
      | exact hP.pull1 (Rel := fun X => X = P) _
      | exact hadd.add_at _ _ _
      | apply Coding.Dioph.and
      | apply Coding.Dioph.or
      | (apply Coding.Dioph.exists_one; beta_reduce))
  · constructor
    · rintro ⟨⟨z, hz⟩, h⟩
      rw [hz] at h ⊢
      obtain ⟨n, rfl⟩ := (hZ z).mp ((ptPell_phi_iff hinj z).mp h)
      exact ⟨n, phi_intCast P Q n⟩
    · rintro ⟨n, hn⟩
      rw [hn, ← phi_intCast P Q n]
      exact ⟨⟨_, rfl⟩, (ptPell_phi_iff hinj _).mpr ((hZ _).mpr ⟨n, rfl⟩)⟩

/-- **The interpreted ring `(ℤ, +, ·)` on `ℤ · P ⊂ Λ` is Diophantine**: its domain, the graph
of addition and the graph of multiplication. -/
theorem intRing_dioph (hadd : C.Dioph (fun a : Fin 3 → α => a 2 = a 0 + a 1))
    (hP : C.Dioph (fun a : Fin 1 → α => a 0 = P))
    (hΛ : ∀ S : α, (∃ T : α, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (Sq : α → α → Prop) (hSqD : C.Dioph (fun a : Fin 2 → α => Sq (a 0) (a 1)))
    (hSq : ∀ z w : 𝓔, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : 𝓔, PellFormula z ↔ ∃ n : ℤ, z = n) :
    C.Dioph (fun a : Fin 1 → α => ∃ n : ℤ, a 0 = n • P) ∧
    C.Dioph (fun a : Fin 3 → α =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    C.Dioph (fun a : Fin 3 → α =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  have hZs := zset_dioph hadd hP hΛ hinj Sq hSqD hSq hZ
  have hM := mulG_dioph hadd hΛ hinj Sq hSqD hSq
  have h0 := hZs.pull1 (Rel := fun X => ∃ n : ℤ, X = n • P) (0 : Fin 3)
  have h1 := hZs.pull1 (Rel := fun X => ∃ n : ℤ, X = n • P) (1 : Fin 3)
  refine ⟨hZs, ((h0.and h1).and (hadd.add_at 0 1 2)).congr fun a => ?_,
    ((h0.and h1).and (hM.pull3 (Rel := MulG P Q) 0 1 2)).congr fun a => ?_⟩
  · constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, h⟩
      exact ⟨m, n, hm, hn, by rw [h, hm, hn, add_zsmul]⟩
    · rintro ⟨m, n, hm, hn, h⟩
      exact ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, by rw [h, hm, hn, add_zsmul]⟩
  · have key : ∀ m n : ℤ, MulG P Q (m • P) (n • P) (a 2) ↔ a 2 = (m * n) • P := by
      intro m n
      rw [← phi_intCast P Q m, ← phi_intCast P Q n, mulG_phi_left hinj, ← phi_intCast P Q,
        Int.cast_mul]
    constructor
    · rintro ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, h⟩
      rw [hm, hn, key] at h
      exact ⟨m, n, hm, hn, h⟩
    · rintro ⟨m, n, hm, hn, h⟩
      refine ⟨⟨⟨m, hm⟩, ⟨n, hn⟩⟩, ?_⟩
      rw [hm, hn, key]
      exact h

end InterpretationDioph

/-! ## The marked carrier: everything over `K` -/

section MarkedCarrier

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- The coding of `E_B(F)` by `F³` (flag, `x`, `y`). -/
noncomputable def pointCodingF : Coding E.F E.points (Fin 3) :=
  ptCoding E.B E.B_ne_zero

/-- The coding of `E_B(F)` by `K^{3 [F : K]}`: the `b`-coordinates of `(flag, x, y)`. -/
noncomputable def pointCodingK : Coding K.carrier E.points (Fin 3 × ιb) :=
  (pointCodingF E).restrict b

/-- **The graph of addition on `E_B(F)` is Diophantine over `F`.** -/
theorem add_diophF :
    (pointCodingF E).Dioph (fun a : Fin 3 → E.points => a 2 = a 0 + a 1) := by
  classical
  exact add_dioph E.B E.B_ne_zero

/-- **Negation, `[3]`, `Λ = [3] E_B(F)` and the CM action are Diophantine over `F`.** -/
theorem neg_diophF : (pointCodingF E).Dioph (fun a : Fin 2 → E.points => a 1 = -a 0) :=
  (add_diophF E).neg_of_add

theorem triple_diophF :
    (pointCodingF E).Dioph (fun a : Fin 2 → E.points => (3 : ℕ) • a 0 = a 1) :=
  (add_diophF E).triple_of_add

theorem lambda_diophF :
    (pointCodingF E).Dioph (fun a : Fin 1 → E.points => ∃ T : E.points, (3 : ℕ) • T = a 0) :=
  (add_diophF E).mem_three_of_add

theorem cm_diophF :
    (pointCodingF E).Dioph (fun a : Fin 2 → E.points => E.CMCoordinates (a 0) (a 1)) := by
  refine (cm_dioph E.B E.B_ne_zero E.zeta).congr fun a => ?_
  rcases a 0 with _ | ⟨x, y, h⟩ <;> rcases a 1 with _ | ⟨x', y', h'⟩ <;> rfl

/-- **The graph of addition on `E_B(F)` is Diophantine over `K`.** -/
theorem add_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => a 2 = a 0 + a 1) :=
  (add_diophF E).restrict b

/-- **The set of points of `E_B(F)` is Diophantine over `K`.** -/
theorem points_diophK :
    IsDiophantineOn (fun v : Fin 3 × ιb → K.carrier => ∃ P : E.points, (pointCodingK E b).e P = v) :=
  (pointCodingK E b).im

/-- **Negation is Diophantine over `K`.** -/
theorem neg_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => a 1 = -a 0) :=
  (add_diophK E b).neg_of_add

/-- **Multiplication by `3` is Diophantine over `K`.** -/
theorem triple_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => (3 : ℕ) • a 0 = a 1) :=
  (add_diophK E b).triple_of_add

/-- **`Λ = [3] E_B(F)` is Diophantine over `K`.** -/
theorem lambda_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ T : E.points, (3 : ℕ) • T = a 0) :=
  (add_diophK E b).mem_three_of_add

/-- **The CM action `[ζ₃]` is Diophantine over `K`.** -/
theorem cm_diophK :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => E.CMCoordinates (a 0) (a 1)) :=
  (cm_diophF E).restrict b

/-- **Fixed points are Diophantine over `K`.** -/
theorem const_diophK (P₀ : E.points) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => a 0 = P₀) :=
  (const_dioph E.B E.B_ne_zero P₀).restrict b

/-- **Interpretation of `ℤ[ζ₃]` and of `(ℤ, +, ·)` in `Λ`, Diophantine over `K`.**
Given a CM basis `P, Q` of `Λ = [3] E_B(F)`, a squaring relation `Sq` on `Λ` that is
Diophantine over `K`, and the Pell definition of `ℤ ⊂ ℤ[ζ₃]`
(`hZ := Sec6_ZinEisenstein.isRationalIntPE_iff`), the graph of `ℤ[ζ₃]`-multiplication on `Λ`,
the subgroup `ℤ · P`, and the graphs of `+` and `·` on `ℤ · P` are all Diophantine over `K`. -/
theorem interpretation_diophK (P Q : E.points)
    (hinj : Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q))
    (hΛ : ∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S)
    (Sq : E.points → E.points → Prop)
    (hSqD : (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)))
    (hSq : ∀ z w : TotallyRealH10.EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2)
    (hZ : ∀ z : TotallyRealH10.EisensteinInt, PellFormula z ↔ ∃ n : ℤ, z = n) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
      ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) :=
  ⟨inLam_dioph (add_diophK E b) hΛ,
    mulG_dioph (add_diophK E b) hΛ hinj Sq hSqD hSq,
    intRing_dioph (add_diophK E b) (const_diophK E b P) hΛ hinj Sq hSqD hSq hZ⟩

/-- The same conclusion directly from `ConcreteCMRankOne E`. -/
theorem interpretation_diophK_of_concreteCMRankOne (hE : ConcreteCMRankOne E) :
    ∃ P Q : E.points, P ≠ 0 ∧
      Function.Injective (fun v : ℤ × ℤ => v.1 • P + v.2 • Q) ∧
      (∀ S : E.points, (∃ T : E.points, (3 : ℕ) • T = S) ↔ ∃ v : ℤ × ℤ, v.1 • P + v.2 • Q = S) ∧
      ∀ (Sq : E.points → E.points → Prop),
        (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq (a 0) (a 1)) →
        (∀ z w : TotallyRealH10.EisensteinInt, Sq (phi P Q z) (phi P Q w) ↔ w = z ^ 2) →
        (∀ z : TotallyRealH10.EisensteinInt, PellFormula z ↔ ∃ n : ℤ, z = n) →
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => InLam P Q (a 0)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => MulG P Q (a 0) (a 1) (a 2)) ∧
        (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
        (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
          ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hP, hinj, hΛ, -⟩ := hE
  exact ⟨P, Q, hP, hinj, hΛ, fun Sq hSqD hSq hZ =>
    interpretation_diophK E b P Q hinj hΛ Sq hSqD hSq hZ⟩

end MarkedCarrier

end TotallyRealH10.Sec6_EllipticDiophantine
