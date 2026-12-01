import TotallyRealH10.ExternalInputs
import Mathlib

set_option autoImplicit false

/-!
# Integer polynomial translation

The compiler below replaces integer variables with field variables, appends one
copy of a fixed polynomial defining the integers for each input variable, and
combines all equations by sums of squares. Fresh variables are allocated using
`Nat.pair`. The correctness theorem concerns actual integer polynomial equations.
-/

namespace TotallyRealH10.Sec7_IntegerReduction

abbrev Poly := List (ℤ × List ℕ)

def evalExp {A : Type*} [CommRing A] : List ℕ → (ℕ → A) → A
  | [], _ => 1
  | e :: es, x => x 0 ^ e * evalExp es (fun i => x (i + 1))

def eval {A : Type*} [CommRing A] (p : Poly) (x : ℕ → A) : A :=
  (p.map fun t => (t.1 : A) * evalExp t.2 x).sum

def arity (p : Poly) : ℕ := (p.map fun t => t.2.length).foldr max 0

def mulExp : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: mulExp as bs

def mul (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b => (a.1 * b.1, mulExp a.2 b.2)

def power (p : Poly) : ℕ → Poly
  | 0 => [(1, [])]
  | n + 1 => mul (power p n) p

def polyVar (i : ℕ) : Poly := [(1, List.replicate i 0 ++ [1])]

def substituteExp : List ℕ → (ℕ → Poly) → Poly
  | [], _ => [(1, [])]
  | e :: es, f => mul (power (f 0) e) (substituteExp es (fun i => f (i + 1)))

def substitute (p : Poly) (f : ℕ → Poly) : Poly :=
  p.flatMap fun a => mul [(a.1, [])] (substituteExp a.2 f)

def variableIndex (n i j : ℕ) : ℕ :=
  if j = 0 then i else n + Nat.pair i (j - 1)

def integerConstraint (d : Poly) (n i : ℕ) : Poly :=
  substitute d (fun j => polyVar (variableIndex n i j))

def compile (d p : Poly) : Poly :=
  mul p p ++ (List.range (arity p)).flatMap fun i =>
    mul (integerConstraint d (arity p) i) (integerConstraint d (arity p) i)

@[simp] theorem evalExp_nil {A : Type*} [CommRing A] (x : ℕ → A) :
    evalExp [] x = 1 := rfl

@[simp] theorem eval_nil {A : Type*} [CommRing A] (x : ℕ → A) :
    eval [] x = 0 := rfl

@[simp] theorem eval_append {A : Type*} [CommRing A] (p q : Poly) (x : ℕ → A) :
    eval (p ++ q) x = eval p x + eval q x := by
  simp [eval, List.map_append, List.sum_append]

@[simp] theorem eval_single {A : Type*} [CommRing A] (c : ℤ) (es : List ℕ)
    (x : ℕ → A) : eval [(c, es)] x = (c : A) * evalExp es x := by
  simp [eval]

theorem evalExp_mulExp {A : Type*} [CommRing A] (es fs : List ℕ) (x : ℕ → A) :
    evalExp (mulExp es fs) x = evalExp es x * evalExp fs x := by
  induction es generalizing fs x with
  | nil => simp [mulExp, evalExp]
  | cons e es ih =>
    cases fs with
    | nil => simp [mulExp, evalExp]
    | cons f fs => simp only [mulExp, evalExp, pow_add, ih]; ring

@[simp] theorem eval_flatMap {A : Type*} [CommRing A] {T : Type*}
    (xs : List T) (f : T → Poly) (x : ℕ → A) :
    eval (xs.flatMap f) x = (xs.map fun a => eval (f a) x).sum := by
  induction xs with
  | nil => simp [eval]
  | cons a xs ih => simp [List.flatMap_cons, ih]

@[simp] theorem eval_mul {A : Type*} [CommRing A] (p q : Poly) (x : ℕ → A) :
    eval (mul p q) x = eval p x * eval q x := by
  have hm (a : ℤ × List ℕ) (q : Poly) :
      eval (q.map fun b => (a.1 * b.1, mulExp a.2 b.2)) x =
        (a.1 : A) * evalExp a.2 x * eval q x := by
    induction q with
    | nil => simp [eval]
    | cons b q iq =>
        simp only [List.map_cons, eval, List.sum_cons, Int.cast_mul,
          evalExp_mulExp] at *
        rw [iq]
        ring
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih =>
      simp only [mul, List.flatMap_cons, eval_append] at *
      rw [ih, hm]
      simp only [eval, List.map_cons, List.sum_cons]
      ring

@[simp] theorem eval_power {A : Type*} [CommRing A] (p : Poly) (n : ℕ)
    (x : ℕ → A) : eval (power p n) x = eval p x ^ n := by
  induction n with
  | zero => simp [power, evalExp]
  | succ n ih => simp [power, ih, pow_succ]

@[simp] theorem eval_variable {A : Type*} [CommRing A] (i : ℕ) (x : ℕ → A) :
    eval (polyVar i) x = x i := by
  simp only [polyVar, eval_single, Int.cast_one, one_mul]
  induction i generalizing x with
  | zero => simp [evalExp]
  | succ i ih => simpa [List.replicate_succ, evalExp] using ih (fun j => x (j + 1))

@[simp] theorem eval_substituteExp {A : Type*} [CommRing A] (es : List ℕ)
    (f : ℕ → Poly) (x : ℕ → A) :
    eval (substituteExp es f) x = evalExp es (fun i => eval (f i) x) := by
  induction es generalizing f with
  | nil => simp [substituteExp, evalExp]
  | cons e es ih => simp [substituteExp, evalExp, ih]

@[simp] theorem eval_substitute {A : Type*} [CommRing A] (p : Poly)
    (f : ℕ → Poly) (x : ℕ → A) :
    eval (substitute p f) x = eval p (fun i => eval (f i) x) := by
  rw [substitute, eval_flatMap]
  simp only [eval_mul, eval_single, eval_substituteExp, evalExp_nil, mul_one]
  rfl

@[simp] theorem eval_integerConstraint {A : Type*} [CommRing A] (d : Poly)
    (n i : ℕ) (x : ℕ → A) :
    eval (integerConstraint d n i) x = eval d (fun j => x (variableIndex n i j)) := by
  simp [integerConstraint]


/-- Only the first `arity p` variables affect a polynomial. -/
theorem length_le_arity {p : Poly} {t : ℤ × List ℕ} (ht : t ∈ p) :
    t.2.length ≤ arity p := by
  induction p with
  | nil => simp at ht
  | cons a p ih =>
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih ht) (le_max_right _ _)

theorem evalExp_congr {A : Type*} [CommRing A] (es : List ℕ)
    {x y : ℕ → A} (h : ∀ i < es.length, x i = y i) :
    evalExp es x = evalExp es y := by
  induction es generalizing x y with
  | nil => rfl
  | cons e es ih =>
      simp only [evalExp]
      rw [h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi))]

theorem eval_congr {A : Type*} [CommRing A] (p : Poly)
    {x y : ℕ → A} (h : ∀ i < arity p, x i = y i) : eval p x = eval p y := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [evalExp_congr t.2 (fun i hi => h i (lt_of_lt_of_le hi (length_le_arity ht)))]

theorem evalExp_cast {K : Type*} [CommRing K] (es : List ℕ) (x : ℕ → ℤ) :
    evalExp es (fun i => (x i : K)) = (evalExp es x : ℤ) := by
  induction es generalizing x with
  | nil => simp [evalExp]
  | cons e es ih => simp [evalExp, ih]

theorem eval_cast {K : Type*} [CommRing K] (p : Poly) (x : ℕ → ℤ) :
    eval p (fun i => (x i : K)) = (eval p x : ℤ) := by
  induction p with
  | nil => simp [eval]
  | cons t p ih => simpa [eval, evalExp_cast] using congrArg (fun z : K =>
        (t.1 : K) * (evalExp t.2 x : ℤ) + z) ih

theorem evalExp_zipIdx {K : Type*} [CommRing K] (es : List ℕ)
    (x : ℕ → K) (k : ℕ) :
    evalExp es (fun i => x (i + k)) =
      ((es.zipIdx k).map fun t => x t.2 ^ t.1).prod := by
  induction es generalizing x k with
  | nil => simp [evalExp]
  | cons e es ih =>
      simp only [evalExp, List.zipIdx_cons, List.map_cons, List.prod_cons, zero_add]
      congr 1
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih x (k + 1)

theorem eval_eq_EvalIntPoly {K : Type} [Field K] (p : Poly) (x : ℕ → K) :
    eval p x = TotallyRealH10.EvalIntPoly p x := by
  unfold eval TotallyRealH10.EvalIntPoly
  congr 2
  funext t
  have h := evalExp_zipIdx t.2 x 0
  simpa using congrArg (fun z => (t.1 : K) * z) h

/-- Solvability of a polynomial equation with every unknown in the integers. -/
def HasIntegerSolution (p : Poly) : Prop := ∃ x : ℕ → ℤ, eval p x = 0

/-- A fixed integer-coefficient equation defining the integers in a field. -/
def DefinesIntegers (K : Type*) [Field K] (d : Poly) : Prop :=
  ∀ x : K, (∃ n : ℤ, x = (n : K)) ↔
    ∃ w : ℕ → K, eval d (fun j => if j = 0 then x else w (j - 1)) = 0

@[simp] theorem eval_compile {K : Type*} [CommRing K]
    (d p : Poly) (x : ℕ → K) :
    eval (compile d p) x = eval p x ^ 2 +
      ((List.range (arity p)).map fun i => eval (integerConstraint d (arity p) i) x ^ 2).sum := by
  simp only [compile, eval_append, eval_mul, eval_flatMap, pow_two]

/-- A sum of squares over an ordered field vanishes exactly when each equation does. -/
theorem eval_compile_zero_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (d p : Poly) (x : ℕ → K) :
    eval (compile d p) x = 0 ↔ eval p x = 0 ∧
      ∀ i < arity p, eval (integerConstraint d (arity p) i) x = 0 := by
  rw [eval_compile]
  have hs : ∀ (xs : List K), (xs.map fun a => a ^ 2).sum = 0 ↔ ∀ a ∈ xs, a = 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hn : 0 ≤ (xs.map fun a => a ^ 2).sum :=
          List.sum_nonneg (by intro z hz; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; positivity)
        rw [add_eq_zero_iff_of_nonneg (sq_nonneg a) hn, sq_eq_zero_iff, ih]
        simp
  have he : eval p x ^ 2 +
      ((List.range (arity p)).map fun i => eval (integerConstraint d (arity p) i) x ^ 2).sum =
      ((eval p x :: (List.range (arity p)).map fun i =>
        eval (integerConstraint d (arity p) i) x).map fun a => a ^ 2).sum := by simp [Function.comp_def]
  rw [he, hs]
  simp

/-- The concrete compiler preserves solvability, with integer witnesses on the left
and field witnesses on the right. -/
theorem compile_correct {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (d : Poly) (hd : DefinesIntegers K d) (p : Poly) :
    HasIntegerSolution p ↔ ∃ x : ℕ → K, eval (compile d p) x = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have hw : ∀ i : ℕ, ∃ w : ℕ → K,
        eval d (fun j => if j = 0 then (z i : K) else w (j - 1)) = 0 :=
      fun i => (hd (z i)).mp ⟨z i, rfl⟩
    choose w hw using hw
    let x : ℕ → K := fun k =>
      if k < arity p then (z k : K)
      else w (Nat.unpair (k - arity p)).1 (Nat.unpair (k - arity p)).2
    refine ⟨x, (eval_compile_zero_iff d p x).mpr ⟨?_, ?_⟩⟩
    · rw [eval_congr p (y := fun i => (z i : K)) (by intro i hi; simp [x, hi]), eval_cast, hz]
      simp
    · intro i hi
      rw [eval_integerConstraint]
      convert hw i using 1
      congr 1
      funext j
      by_cases hj : j = 0
      · simp [variableIndex, hj, x, hi]
      · have hpair : ¬ arity p + Nat.pair i (j - 1) < arity p := by omega
        simp [variableIndex, hj, x, hpair, Nat.unpair_pair]
  · rintro ⟨x, hx⟩
    obtain ⟨hp, hi⟩ := (eval_compile_zero_iff d p x).mp hx
    have hzi : ∀ i < arity p, ∃ n : ℤ, x i = (n : K) := by
      intro i hlt
      apply (hd (x i)).mpr
      refine ⟨fun j => x (arity p + Nat.pair i j), ?_⟩
      convert hi i hlt using 1
      rw [eval_integerConstraint]
      congr 1
      funext j
      unfold variableIndex
      split_ifs <;> rfl
    classical
    let z : ℕ → ℤ := fun i => if h : i < arity p then (hzi i h).choose else 0
    have hcast : eval p (fun i => (z i : K)) = 0 := by
      rw [eval_congr p (y := x) (by
        intro i hlt
        simp only [z, dite_eq_left hlt]
        exact (hzi i hlt).choose_spec.symm), hp]
    refine ⟨z, ?_⟩
    rw [eval_cast] at hcast
    exact_mod_cast hcast

end TotallyRealH10.Sec7_IntegerReduction
