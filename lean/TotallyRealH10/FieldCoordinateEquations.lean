import TotallyRealH10.ExternalInputs
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Polynomial equations in finite field coordinates

Finite systems can use separate free-variable, witness, and equation indices.
Restriction of scalars turns equations over a finite field extension into
equations over the base field by taking every basis coordinate.
-/

namespace TotallyRealH10.FieldCoordinateEquations

open MvPolynomial

section Diophantine

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Diophantine definability on a tuple with coordinates indexed by `σ`.
The bound variables and equations are finite. -/
def IsDiophantineOn (P : (σ → K) → Prop) : Prop :=
  ∃ (m k : ℕ) (sys : Fin k → MvPolynomial (σ ⊕ Fin m) K),
    ∀ x, P x ↔ ∃ y : Fin m → K, ∀ j, eval (Sum.elim x y) (sys j) = 0

namespace IsDiophantineOn

/-- A presentation may use any finite types for its witness and equation indices. -/
theorem of_system {P : (σ → K) → Prop} {ι κ : Type*} [Finite ι] [Finite κ]
    (sys : κ → MvPolynomial (σ ⊕ ι) K)
    (h : ∀ x, P x ↔ ∃ y : ι → K, ∀ j, eval (Sum.elim x y) (sys j) = 0) :
    IsDiophantineOn P := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  refine ⟨_, _, fun j => rename (Sum.map id e) (sys (f.symm j)), fun x => (h x).trans ?_⟩
  have hcomp (y : Fin (Fintype.card ι) → K) :
      Sum.elim x y ∘ Sum.map id e = Sum.elim x (y ∘ e) := by
    funext j
    cases j <;> rfl
  simp only [eval_rename, hcomp]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ e.symm, fun j => ?_⟩
    simpa [Function.comp_def] using hy (f.symm j)
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ e, fun j => by simpa using hy (f j)⟩

theorem congr {P Q : (σ → K) → Prop} (h : IsDiophantineOn P) (e : ∀ x, P x ↔ Q x) :
    IsDiophantineOn Q := by
  obtain ⟨m, k, sys, hs⟩ := h
  exact ⟨m, k, sys, fun x => (e x).symm.trans (hs x)⟩

private theorem eval_bind (x : τ → K) (v : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    eval x (bind₁ v p) = eval (fun i => eval x (v i)) p :=
  eval₂Hom_bind₁ _ _ _ _

/-- Coordinatewise polynomial substitution preserves Diophantine definability. -/
theorem pullback {P : (σ → K) → Prop} (h : IsDiophantineOn P)
    (v : σ → MvPolynomial τ K) :
    IsDiophantineOn (fun x => P (fun i => eval x (v i))) := by
  obtain ⟨m, k, sys, hs⟩ := h
  let sub : σ ⊕ Fin m → MvPolynomial (τ ⊕ Fin m) K :=
    Sum.elim (fun i => rename Sum.inl (v i)) (fun j => X (Sum.inr j))
  refine ⟨m, k, fun j => bind₁ sub (sys j), fun x => (hs _).trans ?_⟩
  have hsub (y : Fin m → K) :
      (fun i => eval (Sum.elim x y) (sub i)) = Sum.elim (fun i => eval x (v i)) y := by
    funext i
    cases i <;> simp [sub, eval_rename, Function.comp_def]
  simp only [eval_bind, hsub]

/-- Reindexing or repeating free coordinates preserves Diophantine definability. -/
theorem reindex {P : (σ → K) → Prop} (h : IsDiophantineOn P) (f : σ → τ) :
    IsDiophantineOn (fun x => P (x ∘ f)) := by
  simpa [Function.comp_def] using h.pullback (fun i => X (f i) : σ → MvPolynomial τ K)

theorem equation (p : MvPolynomial σ K) :
    IsDiophantineOn (fun x => eval x p = 0) := by
  refine of_system (ι := Fin 0) (fun _ : Unit => rename Sum.inl p) (fun x => ?_)
  simp [eval_rename, Function.comp_def]

theorem inequation (p : MvPolynomial σ K) :
    IsDiophantineOn (fun x => eval x p ≠ 0) := by
  refine of_system (fun _ : Unit => rename Sum.inl p * X (Sum.inr ()) - 1) (fun x => ?_)
  simp only [map_sub, map_mul, map_one, eval_rename, Sum.elim_comp_inl, eval_X, Sum.elim_inr,
    sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun _ => (eval x p)⁻¹, fun _ => mul_inv_cancel₀ h⟩
  · rintro ⟨y, hy⟩ h
    simpa [h] using hy ()

theorem and {P Q : (σ → K) → Prop} (hP : IsDiophantineOn P) (hQ : IsDiophantineOn Q) :
    IsDiophantineOn (fun x => P x ∧ Q x) := by
  obtain ⟨m, k, p, hp⟩ := hP
  obtain ⟨n, l, q, hq⟩ := hQ
  let left : σ ⊕ Fin m → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inl
  let right : σ ⊕ Fin n → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inr
  refine of_system (Sum.elim (fun j => rename left (p j)) (fun j => rename right (q j))) ?_
  intro x
  have heval (y : Fin m ⊕ Fin n → K) :
      Sum.elim x y ∘ left = Sum.elim x (y ∘ Sum.inl) ∧
      Sum.elim x y ∘ right = Sum.elim x (y ∘ Sum.inr) := by
    constructor <;> funext i <;> cases i <;> rfl
  rw [hp, hq]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    refine ⟨Sum.elim y z, fun j => ?_⟩
    cases j with
    | inl j => simpa [eval_rename, (heval _).1] using hy j
    | inr j => simpa [eval_rename, (heval _).2] using hz j
  · rintro ⟨y, hy⟩
    exact ⟨⟨y ∘ Sum.inl, fun j => by simpa [eval_rename, (heval _).1] using hy (.inl j)⟩,
      ⟨y ∘ Sum.inr, fun j => by simpa [eval_rename, (heval _).2] using hy (.inr j)⟩⟩

/-- All pairs of equations, one from each branch, are multiplied.
A solution must satisfy at least one entire branch. -/
theorem or {P Q : (σ → K) → Prop} (hP : IsDiophantineOn P) (hQ : IsDiophantineOn Q) :
    IsDiophantineOn (fun x => P x ∨ Q x) := by
  obtain ⟨m, k, p, hp⟩ := hP
  obtain ⟨n, l, q, hq⟩ := hQ
  let left : σ ⊕ Fin m → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inl
  let right : σ ⊕ Fin n → σ ⊕ (Fin m ⊕ Fin n) := Sum.map id Sum.inr
  refine of_system (fun j : Fin k × Fin l => rename left (p j.1) * rename right (q j.2)) ?_
  intro x
  have heval (y : Fin m ⊕ Fin n → K) :
      Sum.elim x y ∘ left = Sum.elim x (y ∘ Sum.inl) ∧
      Sum.elim x y ∘ right = Sum.elim x (y ∘ Sum.inr) := by
    constructor <;> funext i <;> cases i <;> rfl
  rw [hp, hq]
  have hsys (y : Fin m ⊕ Fin n → K) (j : Fin k × Fin l) :
      eval (Sum.elim x y) (rename left (p j.1) * rename right (q j.2)) =
        eval (Sum.elim x (y ∘ Sum.inl)) (p j.1) *
          eval (Sum.elim x (y ∘ Sum.inr)) (q j.2) := by
    rw [map_mul, eval_rename, eval_rename, (heval y).1, (heval y).2]
  constructor
  · rintro (⟨y, hy⟩ | ⟨z, hz⟩)
    · refine ⟨Sum.elim y (fun _ => 0), fun j => ?_⟩
      rw [hsys]
      simpa using Or.inl (hy j.1)
    · refine ⟨Sum.elim (fun _ => 0) z, fun j => ?_⟩
      rw [hsys]
      simpa using Or.inr (hz j.2)
  · rintro ⟨y, hy⟩
    by_cases h : ∀ j, eval (Sum.elim x (y ∘ Sum.inl)) (p j) = 0
    · exact Or.inl ⟨_, h⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine Or.inr ⟨y ∘ Sum.inr, fun j => ?_⟩
      have hij := hy (i, j)
      rw [hsys] at hij
      exact (mul_eq_zero.mp hij).resolve_left hi

/-- Move a finite block of free coordinates into the existential witnesses. -/
theorem exists_tuple [Finite τ] {P : ((σ ⊕ τ) → K) → Prop} (h : IsDiophantineOn P) :
    IsDiophantineOn (fun x => ∃ y : τ → K, P (Sum.elim x y)) := by
  obtain ⟨m, k, sys, hs⟩ := h
  let e := Equiv.sumAssoc σ τ (Fin m)
  refine of_system (fun j => rename e (sys j)) (fun x => ?_)
  have heval (y : τ ⊕ Fin m → K) :
      Sum.elim x y ∘ e = Sum.elim (Sum.elim x (y ∘ Sum.inl)) (y ∘ Sum.inr) := by
    funext i
    rcases i with (a | b) | c <;> rfl
  simp only [hs, eval_rename, heval]
  constructor
  · rintro ⟨y, z, hyz⟩
    exact ⟨Sum.elim y z, hyz⟩
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ Sum.inl, y ∘ Sum.inr, hy⟩

end IsDiophantineOn
end Diophantine

end TotallyRealH10.FieldCoordinateEquations
