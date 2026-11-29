import Stone1.ExternalInputs
import Mathlib

set_option autoImplicit false

namespace Stone1.Sec7_ParamElimination

universe u

open Classical

/-!
# Section 7: primitive-element parameter elimination and single-polynomial assembly

This file formalizes the algebraic and logical reductions used at the end of the
totally-real transfer argument:

* replacing inequalities by inverse witnesses;
* clearing rational denominators;
* encoding finite disjunctions by products;
* encoding finite conjunctions by sums of squares over a totally real (linearly
  ordered) field;
* eliminating the primitive-element parameter using conjugation invariance;
* assembling the final DPRM undecidability statement.
-/

/-! ## Elementary algebraic encodings -/

/-- A linearly ordered field, packaged with the elementary order facts used for
the sum-of-squares encoding.  This local interface mirrors the usual
`LinearOrderedField` axioms and keeps the file independent of the precise
Mathlib version's ordered-algebra class names. -/
class LinearOrderedField (K : Type u) extends Field K, LinearOrder K where
  sq_nonneg' : ∀ a : K, 0 ≤ a ^ 2
  add_nonneg' : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a + b
  add_eq_zero_of_nonneg' :
    ∀ a b : K, 0 ≤ a → 0 ≤ b → a + b = 0 → a = 0 ∧ b = 0

lemma list_sum_sq_nonneg {K : Type u} [LinearOrderedField K] (l : List K) :
    0 ≤ (l.map (fun x => x ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 0 ≤ a ^ 2 := LinearOrderedField.sq_nonneg' a
      have ht : 0 ≤ (t.map (fun x => x ^ 2)).sum := ih
      simpa using
        (LinearOrderedField.add_nonneg' (a ^ 2) ((t.map (fun x => x ^ 2)).sum) ha ht)

lemma list_sum_sq_eq_zero_iff {K : Type u} [LinearOrderedField K] (l : List K) :
    (l.map (fun x => x ^ 2)).sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      constructor
      · intro h x hx
        simp only [List.map_cons, List.sum_cons] at h
        have ha2_nonneg : 0 ≤ a ^ 2 := LinearOrderedField.sq_nonneg' a
        have ht_nonneg : 0 ≤ (t.map (fun x => x ^ 2)).sum :=
          list_sum_sq_nonneg t
        obtain ⟨ha2, ht0⟩ :=
          LinearOrderedField.add_eq_zero_of_nonneg'
            (a ^ 2) ((t.map (fun x => x ^ 2)).sum)
            ha2_nonneg ht_nonneg h
        have ha : a = 0 := by
          have hmul : a * a = 0 := by simpa [pow_two] using ha2
          rcases mul_eq_zero.mp hmul with h0 | h0 <;> exact h0
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact ih.mp ht0 x hx'
      · intro h
        have ha : a = 0 := h a (by simp)
        have ht : ∀ x ∈ t, x = 0 := by
          intro x hx
          exact h x (by simp [hx])
        have hsum : (t.map (fun x => x ^ 2)).sum = 0 := ih.mpr ht
        simp [ha, hsum]

lemma list_prod_eq_zero_iff {K : Type u} [Field K] (l : List K) :
    l.prod = 0 ↔ ∃ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons, mul_eq_zero, ih]
      constructor
      · rintro (ha | ⟨x, hx, hx0⟩)
        · exact ⟨a, by simp, ha⟩
        · exact ⟨x, by simp [hx], hx0⟩
      · rintro ⟨x, hx, hx0⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl hx0
        · exact Or.inr ⟨x, hx', hx0⟩

lemma ne_zero_iff_exists_inv_mul {K : Type u} [Field K] (a : K) :
    a ≠ 0 ↔ ∃ b : K, a * b = 1 := by
  constructor
  · intro ha
    exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩
  · rintro ⟨b, hb⟩ h0
    rw [h0, zero_mul] at hb
    exact zero_ne_one hb

lemma ne_zero_iff_exists_mul_sub_one {K : Type u} [Field K] (a : K) :
    a ≠ 0 ↔ ∃ b : K, a * b - 1 = 0 := by
  rw [ne_zero_iff_exists_inv_mul]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [hb]; ring⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, sub_eq_zero.mp hb⟩

/-- A single rational coefficient can be cleared by its denominator. -/
lemma rat_clear_denominator (c : ℚ) :
    ∃ (a : ℤ) (D : ℕ), 0 < D ∧ (D : ℚ) * c = (a : ℚ) := by
  refine ⟨c.num, c.den, c.den_pos, ?_⟩
  have hden : (c.den : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt c.den_pos)
  calc
    (c.den : ℚ) * c = (c.den : ℚ) * ((c.num : ℚ) / (c.den : ℚ)) := by
      rw [Rat.num_div_den]
    _ = (c.den : ℚ) * ((c.num : ℚ) * (c.den : ℚ)⁻¹) := by
      rw [div_eq_mul_inv]
    _ = (c.num : ℚ) * ((c.den : ℚ) * (c.den : ℚ)⁻¹) := by ring
    _ = (c.num : ℚ) := by rw [mul_inv_cancel₀ hden, mul_one]

/-! ## Integer polynomial syntax

We use an expression-tree presentation of integer polynomials.  It is
interchangeable with `MvPolynomial`, but permits very lightweight syntactic
reasoning for variable renamings and for the sum-of-squares/product encodings.
-/

inductive IntPoly (α : Type u) : Type u where
  | var : α → IntPoly α
  | const : ℤ → IntPoly α
  | add : IntPoly α → IntPoly α → IntPoly α
  | mul : IntPoly α → IntPoly α → IntPoly α
  | neg : IntPoly α → IntPoly α

namespace IntPoly

variable {α β : Type u} {K : Type u}

/-- Evaluation of an integer polynomial expression. -/
def eval [Field K] (x : α → K) : IntPoly α → K
  | var a => x a
  | const c => (c : K)
  | add p q => eval x p + eval x q
  | mul p q => eval x p * eval x q
  | neg p => - eval x p

/-- Renaming of variables. -/
def mapVars (f : α → β) : IntPoly α → IntPoly β
  | var a => var (f a)
  | const c => const c
  | add p q => add (mapVars f p) (mapVars f q)
  | mul p q => mul (mapVars f p) (mapVars f q)
  | neg p => neg (mapVars f p)

@[simp] theorem eval_mapVars [Field K] (f : α → β) (p : IntPoly α)
    (x : β → K) :
    (p.mapVars f).eval x = p.eval (fun a => x (f a)) := by
  induction p with
  | var a => rfl
  | const c => rfl
  | add p q ihp ihq => simp [mapVars, eval, ihp, ihq]
  | mul p q ihp ihq => simp [mapVars, eval, ihp, ihq]
  | neg p ih => simp [mapVars, eval, ih]

/-- Integer polynomial expressions are fixed by field automorphisms of the
coefficient field, once the variables are moved by the automorphism. -/
theorem eval_comp_ringEquiv [Field K] (σ : K ≃+* K) (p : IntPoly α)
    (x : α → K) :
    p.eval (fun a => σ (x a)) = σ (p.eval x) := by
  induction p with
  | var a => rfl
  | const c =>
      change (c : K) = σ (c : K)
      exact (map_intCast (σ : K →+* K) c).symm
  | add p q ihp ihq =>
      simp only [eval]
      rw [ihp, ihq]
      exact (map_add σ _ _).symm
  | mul p q ihp ihq =>
      simp only [eval]
      rw [ihp, ihq]
      exact (map_mul σ _ _).symm
  | neg p ih =>
      simp only [eval]
      rw [ih]
      exact (map_neg σ _).symm

/-- The polynomial `∑ pᵢ²`. -/
def sumSquares : List (IntPoly α) → IntPoly α
  | [] => const 0
  | p :: ps => add (mul p p) (sumSquares ps)

@[simp] theorem eval_sumSquares [Field K] (x : α → K)
    (ps : List (IntPoly α)) :
    (sumSquares ps).eval x = (ps.map (fun p => (p.eval x) ^ 2)).sum := by
  induction ps with
  | nil => simp [sumSquares, eval]
  | cons p ps ih => simp [sumSquares, eval, ih, pow_two]

/-- The polynomial `∏ pᵢ`. -/
def productList : List (IntPoly α) → IntPoly α
  | [] => const 1
  | p :: ps => mul p (productList ps)

@[simp] theorem eval_productList [Field K] (x : α → K)
    (ps : List (IntPoly α)) :
    (productList ps).eval x = (ps.map (fun p => p.eval x)).prod := by
  induction ps with
  | nil => simp [productList, eval]
  | cons p ps ih => simp [productList, eval, ih]

/-- Over a totally real (linearly ordered) field, a finite conjunction of
equations is encoded by the single equation `∑ pᵢ² = 0`. -/
theorem eval_sumSquares_eq_zero_iff [LinearOrderedField K] (x : α → K)
    (ps : List (IntPoly α)) :
    (sumSquares ps).eval x = 0 ↔ ∀ p ∈ ps, p.eval x = 0 := by
  rw [eval_sumSquares]
  have hmap : ps.map (fun p => (p.eval x) ^ 2)
      = (ps.map (fun p => p.eval x)).map (fun y => y ^ 2) := by
    simp [List.map_map, Function.comp_apply]
  constructor
  · intro h p hp
    have h' : ((ps.map (fun p => p.eval x)).map (fun y => y ^ 2)).sum = 0 := by
      rw [← hmap]
      exact h
    exact (list_sum_sq_eq_zero_iff (ps.map (fun p => p.eval x))).mp h'
      (p.eval x) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro h
    have h' : ((ps.map (fun p => p.eval x)).map (fun y => y ^ 2)).sum = 0 := by
      apply (list_sum_sq_eq_zero_iff (ps.map (fun p => p.eval x))).mpr
      intro z hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      exact h p hp
    rw [hmap]
    exact h'

/-- A finite disjunction of equations is encoded by the product equation
`∏ pᵢ = 0`. -/
theorem eval_productList_eq_zero_iff [Field K] (x : α → K)
    (ps : List (IntPoly α)) :
    (productList ps).eval x = 0 ↔ ∃ p ∈ ps, p.eval x = 0 := by
  rw [eval_productList]
  constructor
  · intro h
    rcases (list_prod_eq_zero_iff (ps.map (fun p => p.eval x))).mp h with
      ⟨z, hz, hz0⟩
    rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
    exact ⟨p, hp, hz0⟩
  · rintro ⟨p, hp, hp0⟩
    exact (list_prod_eq_zero_iff (ps.map (fun p => p.eval x))).mpr
      ⟨p.eval x, List.mem_map.mpr ⟨p, hp, rfl⟩, hp0⟩

end IntPoly

/-! ## Rational polynomial expressions and denominator clearing -/

inductive RatPoly (α : Type u) : Type u where
  | const : ℚ → RatPoly α
  | var : α → RatPoly α
  | add : RatPoly α → RatPoly α → RatPoly α
  | mul : RatPoly α → RatPoly α → RatPoly α
  | neg : RatPoly α → RatPoly α

namespace RatPoly

variable {α : Type u} {K : Type u}

def eval [Field K] [Algebra ℚ K] (x : α → K) : RatPoly α → K
  | const c => algebraMap ℚ K c
  | var a => x a
  | add p q => eval x p + eval x q
  | mul p q => eval x p * eval x q
  | neg p => - eval x p

/-- Every rational polynomial expression can be multiplied by a positive common
denominator to become an integer polynomial expression. -/
theorem clear_denominators [Field K] [Algebra ℚ K] (r : RatPoly α) :
    ∃ (D : ℕ) (p : IntPoly α), 0 < D ∧
      ∀ x : α → K, (D : K) * r.eval x = p.eval x := by
  induction r with
  | const c =>
      obtain ⟨a, D, hD, hc⟩ := rat_clear_denominator c
      refine ⟨D, IntPoly.const a, hD, ?_⟩
      intro x
      have hmap : algebraMap ℚ K ((D : ℚ) * c) = algebraMap ℚ K (a : ℚ) := by
        rw [hc]
      simpa [RatPoly.eval, IntPoly.eval, map_mul] using hmap
  | var a =>
      refine ⟨1, IntPoly.var a, by norm_num, ?_⟩
      intro x
      simp [RatPoly.eval, IntPoly.eval]
  | add r₁ r₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨D₁, p₁, hD₁, h₁⟩
      rcases ih₂ with ⟨D₂, p₂, hD₂, h₂⟩
      refine ⟨D₁ * D₂,
        IntPoly.add
          (IntPoly.mul (IntPoly.const (D₂ : ℤ)) p₁)
          (IntPoly.mul (IntPoly.const (D₁ : ℤ)) p₂),
        Nat.mul_pos hD₁ hD₂, ?_⟩
      intro x
      have h1 := h₁ x
      have h2 := h₂ x
      calc
        ((D₁ * D₂ : ℕ) : K) * (r₁.eval x + r₂.eval x)
            = ((D₂ : K) * ((D₁ : K) * r₁.eval x)) +
              ((D₁ : K) * ((D₂ : K) * r₂.eval x)) := by
              rw [Nat.cast_mul]
              ring
        _ = (D₂ : K) * p₁.eval x + (D₁ : K) * p₂.eval x := by
              rw [h1, h2]
        _ = IntPoly.eval x
              (IntPoly.add
                (IntPoly.mul (IntPoly.const (D₂ : ℤ)) p₁)
                (IntPoly.mul (IntPoly.const (D₁ : ℤ)) p₂)) := by
              simp [IntPoly.eval]
  | mul r₁ r₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨D₁, p₁, hD₁, h₁⟩
      rcases ih₂ with ⟨D₂, p₂, hD₂, h₂⟩
      refine ⟨D₁ * D₂, IntPoly.mul p₁ p₂, Nat.mul_pos hD₁ hD₂, ?_⟩
      intro x
      have h1 := h₁ x
      have h2 := h₂ x
      calc
        ((D₁ * D₂ : ℕ) : K) * (r₁.eval x * r₂.eval x)
            = ((D₁ : K) * r₁.eval x) * ((D₂ : K) * r₂.eval x) := by
              rw [Nat.cast_mul]
              ring
        _ = p₁.eval x * p₂.eval x := by rw [h1, h2]
        _ = IntPoly.eval x (IntPoly.mul p₁ p₂) := by simp [IntPoly.eval]
  | neg r ih =>
      rcases ih with ⟨D, p, hD, h⟩
      refine ⟨D, IntPoly.neg p, hD, ?_⟩
      intro x
      calc
        (D : K) * (- r.eval x) = - ((D : K) * r.eval x) := by ring
        _ = - p.eval x := by rw [h x]
        _ = IntPoly.eval x (IntPoly.neg p) := by simp [IntPoly.eval]

end RatPoly

/-! ## Single-equation Diophantine presentations -/

/-- An assignment with a distinguished `none` variable for the displayed point
and the remaining variables supplied by `y`. -/
def stdAssign {K : Type u} {α : Type u} (x : K) (y : α → K) : Option α → K
  | none => x
  | some a => y a

@[simp] theorem stdAssign_none {K : Type u} {α : Type u} (x : K) (y : α → K) :
    stdAssign x y none = x := rfl

@[simp] theorem stdAssign_some {K : Type u} {α : Type u} (x : K) (y : α → K)
    (a : α) : stdAssign x y (some a) = y a := rfl

/-- A single integer-polynomial equation with an arbitrary finite number of
existential variables. -/
def IsSingleEquation {K : Type u} [Field K] (P : K → Prop) : Prop :=
  ∃ (α : Type u) (p : IntPoly (Option α)),
    ∀ x : K, P x ↔ ∃ y : α → K, p.eval (stdAssign x y) = 0

/-- The binary-relation version needed for projection. -/
def IsSingleEquationRel {K : Type u} [Field K] (R : K → K → Prop) : Prop :=
  ∃ (α : Type u) (p : IntPoly (Option (Option α))),
    ∀ x₁ x₂ : K, R x₁ x₂ ↔
      ∃ y : α → K, p.eval (stdAssign x₁ (stdAssign x₂ y)) = 0

def sumAssign {K : Type u} {α β : Type u} (y : α → K) (z : β → K) :
    α ⊕ β → K
  | Sum.inl a => y a
  | Sum.inr b => z b

def sumLeft {K : Type u} {α β : Type u} (z : α ⊕ β → K) : α → K :=
  fun a => z (Sum.inl a)

def sumRight {K : Type u} {α β : Type u} (z : α ⊕ β → K) : β → K :=
  fun b => z (Sum.inr b)

theorem stdAssign_map_inl {K : Type u} {α β : Type u}
    (x : K) (z : α ⊕ β → K) :
    (fun o : Option α => stdAssign x z (Option.map Sum.inl o)) =
      stdAssign x (sumLeft z) := by
  funext o
  cases o with
  | none => rfl
  | some a => rfl

theorem stdAssign_map_inr {K : Type u} {α β : Type u}
    (x : K) (z : α ⊕ β → K) :
    (fun o : Option β => stdAssign x z (Option.map Sum.inr o)) =
      stdAssign x (sumRight z) := by
  funext o
  cases o with
  | none => rfl
  | some b => rfl

theorem stdAssign_sumAssign_map_inl {K : Type u} {α β : Type u}
    (x : K) (y : α → K) (z : β → K) :
    (fun o : Option α => stdAssign x (sumAssign y z) (Option.map Sum.inl o)) =
      stdAssign x y := by
  funext o
  cases o with
  | none => rfl
  | some a => rfl

theorem stdAssign_sumAssign_map_inr {K : Type u} {α β : Type u}
    (x : K) (y : α → K) (z : β → K) :
    (fun o : Option β => stdAssign x (sumAssign y z) (Option.map Sum.inr o)) =
      stdAssign x z := by
  funext o
  cases o with
  | none => rfl
  | some b => rfl

theorem isSingleEquation_and {K : Type u} [LinearOrderedField K]
    {P Q : K → Prop}
    (hP : IsSingleEquation.{u} (K := K) P)
    (hQ : IsSingleEquation.{u} (K := K) Q) :
    IsSingleEquation.{u} (K := K) (fun x => P x ∧ Q x) := by
  rcases hP with ⟨α, p, hp⟩
  rcases hQ with ⟨β, q, hq⟩
  let embP : Option α → Option (α ⊕ β) := Option.map Sum.inl
  let embQ : Option β → Option (α ⊕ β) := Option.map Sum.inr
  refine ⟨α ⊕ β,
    IntPoly.sumSquares [p.mapVars embP, q.mapVars embQ], ?_⟩
  intro x
  dsimp only
  rw [hp x, hq x]
  constructor
  · rintro ⟨⟨yP, hP0⟩, ⟨yQ, hQ0⟩⟩
    let z : α ⊕ β → K := sumAssign yP yQ
    refine ⟨z, ?_⟩
    have hP' : (p.mapVars embP).eval (stdAssign x z) = 0 := by
      rw [IntPoly.eval_mapVars]
      have hassignP :
          (fun a : Option α => stdAssign x z (embP a)) = stdAssign x yP := by
        simpa [embP, z] using (stdAssign_sumAssign_map_inl x yP yQ)
      rw [hassignP]
      exact hP0
    have hQ' : (q.mapVars embQ).eval (stdAssign x z) = 0 := by
      rw [IntPoly.eval_mapVars]
      have hassignQ :
          (fun b : Option β => stdAssign x z (embQ b)) = stdAssign x yQ := by
        simpa [embQ, z] using (stdAssign_sumAssign_map_inr x yP yQ)
      rw [hassignQ]
      exact hQ0
    apply (IntPoly.eval_sumSquares_eq_zero_iff (stdAssign x z)
      [p.mapVars embP, q.mapVars embQ]).mpr
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hP'
    · exact hQ'
  · rintro ⟨z, hz⟩
    have hboth := (IntPoly.eval_sumSquares_eq_zero_iff (stdAssign x z)
      [p.mapVars embP, q.mapVars embQ]).mp hz
    have hP' : (p.mapVars embP).eval (stdAssign x z) = 0 :=
      hboth (p.mapVars embP) (by simp)
    have hQ' : (q.mapVars embQ).eval (stdAssign x z) = 0 :=
      hboth (q.mapVars embQ) (by simp)
    constructor
    · refine ⟨sumLeft z, ?_⟩
      have hassignP :
          (fun a : Option α => stdAssign x z (embP a)) =
            stdAssign x (sumLeft z) := by
        simpa [embP] using (stdAssign_map_inl x z)
      calc
        p.eval (stdAssign x (sumLeft z))
            = p.eval (fun a : Option α => stdAssign x z (embP a)) := by
                rw [hassignP]
        _ = (p.mapVars embP).eval (stdAssign x z) :=
              (IntPoly.eval_mapVars embP p (stdAssign x z)).symm
        _ = 0 := hP'
    · refine ⟨sumRight z, ?_⟩
      have hassignQ :
          (fun b : Option β => stdAssign x z (embQ b)) =
            stdAssign x (sumRight z) := by
        simpa [embQ] using (stdAssign_map_inr x z)
      calc
        q.eval (stdAssign x (sumRight z))
            = q.eval (fun b : Option β => stdAssign x z (embQ b)) := by
                rw [hassignQ]
        _ = (q.mapVars embQ).eval (stdAssign x z) :=
              (IntPoly.eval_mapVars embQ q (stdAssign x z)).symm
        _ = 0 := hQ'

theorem isSingleEquation_or {K : Type u} [Field K]
    {P Q : K → Prop}
    (hP : IsSingleEquation.{u} (K := K) P)
    (hQ : IsSingleEquation.{u} (K := K) Q) :
    IsSingleEquation.{u} (K := K) (fun x => P x ∨ Q x) := by
  rcases hP with ⟨α, p, hp⟩
  rcases hQ with ⟨β, q, hq⟩
  let embP : Option α → Option (α ⊕ β) := Option.map Sum.inl
  let embQ : Option β → Option (α ⊕ β) := Option.map Sum.inr
  refine ⟨α ⊕ β,
    IntPoly.mul (p.mapVars embP) (q.mapVars embQ), ?_⟩
  intro x
  dsimp only
  rw [hp x, hq x]
  constructor
  · rintro (⟨yP, hP0⟩ | ⟨yQ, hQ0⟩)
    · let z : α ⊕ β → K := sumAssign yP (fun _ : β => 0)
      refine ⟨z, ?_⟩
      have hP' : (p.mapVars embP).eval (stdAssign x z) = 0 := by
        rw [IntPoly.eval_mapVars]
        have hassignP :
            (fun a : Option α => stdAssign x z (embP a)) = stdAssign x yP := by
          simpa [embP, z] using
            (stdAssign_sumAssign_map_inl x yP (fun _ : β => 0))
        rw [hassignP]
        exact hP0
      calc
        (IntPoly.mul (p.mapVars embP) (q.mapVars embQ)).eval (stdAssign x z)
            = (p.mapVars embP).eval (stdAssign x z) *
                (q.mapVars embQ).eval (stdAssign x z) := rfl
        _ = 0 := by rw [hP']; simp
    · let z : α ⊕ β → K := sumAssign (fun _ : α => 0) yQ
      refine ⟨z, ?_⟩
      have hQ' : (q.mapVars embQ).eval (stdAssign x z) = 0 := by
        rw [IntPoly.eval_mapVars]
        have hassignQ :
            (fun b : Option β => stdAssign x z (embQ b)) = stdAssign x yQ := by
          simpa [embQ, z] using
            (stdAssign_sumAssign_map_inr x (fun _ : α => 0) yQ)
        rw [hassignQ]
        exact hQ0
      calc
        (IntPoly.mul (p.mapVars embP) (q.mapVars embQ)).eval (stdAssign x z)
            = (p.mapVars embP).eval (stdAssign x z) *
                (q.mapVars embQ).eval (stdAssign x z) := rfl
        _ = 0 := by rw [hQ']; simp
  · rintro ⟨z, hz⟩
    have hz' : (p.mapVars embP).eval (stdAssign x z) *
        (q.mapVars embQ).eval (stdAssign x z) = 0 := by
      simpa [IntPoly.eval] using hz
    rcases mul_eq_zero.mp hz' with hP' | hQ'
    · left
      refine ⟨sumLeft z, ?_⟩
      have hassignP :
          (fun a : Option α => stdAssign x z (embP a)) =
            stdAssign x (sumLeft z) := by
        simpa [embP] using (stdAssign_map_inl x z)
      calc
        p.eval (stdAssign x (sumLeft z))
            = p.eval (fun a : Option α => stdAssign x z (embP a)) := by
                rw [hassignP]
        _ = (p.mapVars embP).eval (stdAssign x z) :=
              (IntPoly.eval_mapVars embP p (stdAssign x z)).symm
        _ = 0 := hP'
    · right
      refine ⟨sumRight z, ?_⟩
      have hassignQ :
          (fun b : Option β => stdAssign x z (embQ b)) =
            stdAssign x (sumRight z) := by
        simpa [embQ] using (stdAssign_map_inr x z)
      calc
        q.eval (stdAssign x (sumRight z))
            = q.eval (fun b : Option β => stdAssign x z (embQ b)) := by
                rw [hassignQ]
        _ = (q.mapVars embQ).eval (stdAssign x z) :=
              (IntPoly.eval_mapVars embQ q (stdAssign x z)).symm
        _ = 0 := hQ'

/-- Existential projection of the second variable of a binary single-equation
relation is again a single-equation relation. -/
theorem isSingleEquation_of_exists_right {K : Type u} [Field K]
    {R : K → K → Prop}
    (hR : IsSingleEquationRel.{u} (K := K) R) :
    IsSingleEquation.{u} (K := K) (fun x₁ => ∃ x₂, R x₁ x₂) := by
  rcases hR with ⟨α, p, hR⟩
  refine ⟨Option α, p, ?_⟩
  intro x₁
  constructor
  · rintro ⟨x₂, h⟩
    rcases (hR x₁ x₂).mp h with ⟨y, hy⟩
    exact ⟨stdAssign x₂ y, hy⟩
  · rintro ⟨z, hz⟩
    refine ⟨z none, ?_⟩
    apply (hR x₁ (z none)).mpr
    refine ⟨fun a => z (some a), ?_⟩
    have hz' : stdAssign (z none) (fun a => z (some a)) = z := by
      funext o
      cases o with
      | none => simp [stdAssign]
      | some a => simp [stdAssign]
    simpa [hz'] using hz

/-! ## Primitive-element parameter elimination -/

def binaryEval {K : Type u} [Field K] {α : Type u}
    (p : IntPoly (Option (Option α))) (x θ : K) (y : α → K) : K :=
  p.eval (stdAssign x (stdAssign θ y))

def PolyRelation {K : Type u} [Field K] {α : Type u}
    (p : IntPoly (Option (Option α))) (x θ : K) : Prop :=
  ∃ y : α → K, binaryEval p x θ y = 0

theorem binaryEval_aut {K : Type u} [Field K] {α : Type u}
    (σ : K ≃+* K) (p : IntPoly (Option (Option α)))
    (x θ : K) (y : α → K) :
    binaryEval p (σ x) (σ θ) (fun a => σ (y a)) =
      σ (binaryEval p x θ y) := by
  unfold binaryEval
  have hassign :
      stdAssign (σ x) (stdAssign (σ θ) (fun a => σ (y a))) =
        (fun o : Option (Option α) =>
          σ (stdAssign x (stdAssign θ y) o)) := by
    funext o
    cases o with
    | none => simp [stdAssign]
    | some o' =>
        cases o' with
        | none => simp [stdAssign]
        | some a => simp [stdAssign]
  rw [hassign]
  exact IntPoly.eval_comp_ringEquiv σ p (stdAssign x (stdAssign θ y))

theorem polyRelation_aut {K : Type u} [Field K] {α : Type u}
    (σ : K ≃+* K) (p : IntPoly (Option (Option α)))
    (x θ : K) :
    PolyRelation p x θ ↔ PolyRelation p (σ x) (σ θ) := by
  unfold PolyRelation
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun a => σ (y a), ?_⟩
    have h := binaryEval_aut σ p x θ y
    rw [h]
    simp [hy]
  · rintro ⟨y, hy⟩
    let y' : α → K := fun a => σ.symm (y a)
    refine ⟨y', ?_⟩
    have h := binaryEval_aut σ p x θ y'
    have hleft : (fun a => σ (y' a)) = y := by
      funext a
      simp [y']
    rw [hleft] at h
    have hzero : σ (binaryEval p x θ y') = 0 := by
      simpa [h] using hy
    simpa using congrArg σ.symm hzero

def PolyPred {K : Type u} [Field K] {α : Type u}
    (p : IntPoly (Option α)) (x : K) : Prop :=
  ∃ y : α → K, p.eval (stdAssign x y) = 0

theorem polyPred_aut {K : Type u} [Field K] {α : Type u}
    (σ : K ≃+* K) (p : IntPoly (Option α)) (x : K) :
    PolyPred p x ↔ PolyPred p (σ x) := by
  unfold PolyPred
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun a => σ (y a), ?_⟩
    have hassign :
        stdAssign (σ x) (fun a => σ (y a)) =
          (fun o : Option α => σ (stdAssign x y o)) := by
      funext o
      cases o with
      | none => simp [stdAssign]
      | some a => simp [stdAssign]
    rw [hassign]
    rw [IntPoly.eval_comp_ringEquiv]
    simp [hy]
  · rintro ⟨y, hy⟩
    let y' : α → K := fun a => σ.symm (y a)
    refine ⟨y', ?_⟩
    have hassign :
        stdAssign (σ x) (fun a => σ (y' a)) =
          (fun o : Option α => σ (stdAssign x y' o)) := by
      funext o
      cases o with
      | none => simp [stdAssign]
      | some a => simp [stdAssign]
    have h := IntPoly.eval_comp_ringEquiv σ p (stdAssign x y')
    rw [← hassign] at h
    have hleft : (fun a => σ (y' a)) = y := by
      funext a
      simp [y']
    rw [hleft] at h
    have hzero : σ (p.eval (stdAssign x y')) = 0 := by
      simpa [h] using hy
    simpa using congrArg σ.symm hzero

/-- If a parameterized predicate is invariant under conjugation, then the
existential parameter can be eliminated. -/
theorem parameter_elimination {K : Type u} [Field K]
    (M : K → Prop) (R : K → K → Prop)
    (hM : ∀ (σ : K ≃+* K) (θ : K), M θ ↔ M (σ θ))
    (hR : ∀ (σ : K ≃+* K) (x θ : K), R x θ ↔ R (σ x) (σ θ))
    (σ : K ≃+* K) (x : K) :
    (∃ θ : K, M θ ∧ R x θ) ↔ (∃ θ : K, M θ ∧ R (σ x) θ) := by
  constructor
  · rintro ⟨θ, hMθ, hRθ⟩
    exact ⟨σ θ, (hM σ θ).mp hMθ, (hR σ x θ).mp hRθ⟩
  · rintro ⟨θ, hMθ, hRθ⟩
    refine ⟨σ.symm θ, (hM σ.symm θ).mp hMθ, ?_⟩
    exact (hR σ x (σ.symm θ)).mpr (by simpa using hRθ)

/-- Integer points of a field. -/
def IsInteger {K : Type u} [Field K] (x : K) : Prop :=
  ∃ n : ℤ, x = algebraMap ℤ K n

/-- Primitive-element recognition data: a distinguished root `θ₀` of the minimal
polynomial, a formula at that root defining the integers, conjugation invariance
of the parameterized formula, and conjugacy of all roots. -/
structure PrimitiveElementParameterData (K : TotallyRealField) where
  natK : K.carrier → K.carrier → Prop
  root : K.carrier → Prop
  theta0 : K.carrier
  theta0_root : root theta0
  natK_at_theta0 :
    ∀ x : K.carrier, natK x theta0 ↔ IsInteger (K := K.carrier) x
  natK_conj_invariant :
    ∀ (σ : K.carrier ≃+* K.carrier) (x θ : K.carrier),
      natK x θ ↔ natK (σ x) (σ θ)
  roots_conjugate :
    ∀ θ : K.carrier, root θ →
      ∃ σ : K.carrier ≃+* K.carrier, θ = σ theta0

/-- The primitive-element parameter is irrelevant: the absolute formula
`∃ θ, root θ ∧ Nat_K(x, θ)` is equivalent to `x ∈ ℤ`. -/
theorem natAbs_iff_isInteger_of_conjugate_root {K : Type u} [Field K]
    (NatK : K → K → Prop) (M : K → Prop) (θ₀ : K)
    (hθ₀ : M θ₀)
    (hNat₀ : ∀ x : K, NatK x θ₀ ↔ IsInteger (K := K) x)
    (hInv : ∀ (σ : K ≃+* K) (x θ : K), NatK x θ ↔ NatK (σ x) (σ θ))
    (hConj : ∀ θ : K, M θ → ∃ σ : K ≃+* K, θ = σ θ₀) :
    ∀ x : K, (∃ θ : K, M θ ∧ NatK x θ) ↔ IsInteger (K := K) x := by
  intro x
  constructor
  · rintro ⟨θ, hMθ, hxθ⟩
    obtain ⟨σ, rfl⟩ := hConj θ hMθ
    have hNatSymm : NatK (σ.symm x) θ₀ :=
      (hInv σ (σ.symm x) θ₀).mpr (by simpa using hxθ)
    have hInt : IsInteger (K := K) (σ.symm x) :=
      (hNat₀ (σ.symm x)).mp hNatSymm
    rcases hInt with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    calc
      x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
      _ = σ (algebraMap ℤ K n) := by rw [hn]
      _ = algebraMap ℤ K n := by
            show σ ((n : K)) = (n : K)
            exact map_intCast (σ : K →+* K) n
  · intro hx
    exact ⟨θ₀, hθ₀, (hNat₀ x).mpr hx⟩

/-- Parameter elimination in the precise form used in §7 of the paper. -/
theorem primitive_element_elimination (K : TotallyRealField)
    (D : PrimitiveElementParameterData K) :
    ∀ x : K.carrier,
      (∃ θ : K.carrier, D.root θ ∧ D.natK x θ) ↔
        IsInteger (K := K.carrier) x :=
  natAbs_iff_isInteger_of_conjugate_root
    D.natK D.root D.theta0 D.theta0_root D.natK_at_theta0
    D.natK_conj_invariant D.roots_conjugate

/-! ## Conversion of finite systems to a single equation `D_K = 0` -/

/-- A finite conjunction of polynomial equations is equivalent to one equation
`D_K = 0` obtained by a sum of squares. -/
theorem finite_conjunction_single_equation {K : Type u}
    [LinearOrderedField K] {α : Type u}
    (ps : List (IntPoly (Option α))) (x : K) :
    (∃ y : α → K, ∀ p ∈ ps, p.eval (stdAssign x y) = 0) ↔
      ∃ y : α → K,
        (IntPoly.sumSquares ps).eval (stdAssign x y) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (IntPoly.eval_sumSquares_eq_zero_iff (stdAssign x y) ps).mpr hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (IntPoly.eval_sumSquares_eq_zero_iff (stdAssign x y) ps).mp hy⟩

/-- A finite disjunction of polynomial equations is equivalent to one product
equation. -/
theorem finite_disjunction_single_equation {K : Type u} [Field K]
    {α : Type u} (ps : List (IntPoly (Option α))) (x : K) :
    (∃ y : α → K,
        (IntPoly.productList ps).eval (stdAssign x y) = 0) ↔
      ∃ p ∈ ps, ∃ y : α → K, p.eval (stdAssign x y) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases (IntPoly.eval_productList_eq_zero_iff (stdAssign x y) ps).mp hy with
      ⟨p, hp, hp0⟩
    exact ⟨p, hp, y, hp0⟩
  · rintro ⟨p, hp, y, hy⟩
    exact ⟨y, (IntPoly.eval_productList_eq_zero_iff (stdAssign x y) ps).mpr
      ⟨p, hp, hy⟩⟩

/-! ## Main undecidability assembly -/

/-- Once §7 supplies a genuine Diophantine definition of `ℤ` inside `K`, the
external DPRM theorem gives undecidability of Hilbert's tenth problem over `K`.
This is the final logical assembly of Theorem `thm:main`. -/
theorem main_undecidability_assembly (K : TotallyRealField)
    (hGen : GenuineTotallyReal K)
    (hZ : IsDiophantine (fun x : K.carrier =>
      ∃ n : ℤ, x = algebraMap ℤ K.carrier n)) :
    ¬ ComputablePred (HasFieldSolution K) :=
  dprm_undecidability K hGen hZ

end Stone1.Sec7_ParamElimination
