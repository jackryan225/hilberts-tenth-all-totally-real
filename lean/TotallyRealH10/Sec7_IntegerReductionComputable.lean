import TotallyRealH10.Sec7_IntegerReduction
import Mathlib.Computability.Reduce

set_option autoImplicit false

/-!
# Computability of the integer polynomial reduction

The compiler in `Sec7_IntegerReduction` acts on the same coefficient/exponent
list encoding as `HasFieldSolution`. We prove it primitive recursive using
integer sign cases and structural list operations, then combine that fact with
its semantic correctness to obtain an actual computable many-one reduction.

The defining polynomial and its correctness are explicit premises. The final
corollary also takes undecidability over the integers as an explicit premise.
-/

namespace TotallyRealH10.Sec7_IntegerReductionComputable

open TotallyRealH10.Sec7_IntegerReduction


private theorem int_ofNat_primrec : Primrec (Int.ofNat : ℕ → ℤ) := by
  apply Primrec.encode_iff.mp
  change Primrec fun n => 2 * n
  exact Primrec.nat_double

private theorem int_negSucc_primrec : Primrec (Int.negSucc : ℕ → ℤ) := by
  apply Primrec.encode_iff.mp
  change Primrec fun n => 2 * n + 1
  exact Primrec.nat_double_succ

private theorem int_cases_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    (f : α → ℤ) (g h : α → ℕ → β) (hf : Primrec f)
    (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => Int.casesOn (motive := fun _ => β) (f a) (g a) (h a) := by
  have hc := Primrec.cond
    (Primrec.nat_bodd.comp (Primrec.encode.comp hf))
    (hh.comp Primrec.id (Primrec.nat_div2.comp (Primrec.encode.comp hf)))
    (hg.comp Primrec.id (Primrec.nat_div2.comp (Primrec.encode.comp hf)))
  apply hc.of_eq
  intro a
  cases hfz : f a with
  | ofNat n =>
    change (bif (Nat.bit false n).bodd then h a (Nat.bit false n).div2
      else g a (Nat.bit false n).div2) = g a n
    simp
  | negSucc n =>
    change (bif (Nat.bit true n).bodd then h a (Nat.bit true n).div2
      else g a (Nat.bit true n).div2) = h a n
    simp

private theorem int_negNat_primrec : Primrec fun n : ℕ => -(n : ℤ) := by
  have hc := Primrec.nat_casesOn Primrec.id (Primrec.const (0 : ℤ))
    (int_negSucc_primrec.comp Primrec.snd).to₂
  apply hc.of_eq
  intro n
  cases n <;> rfl

private theorem int_mul_primrec : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hg : Primrec₂ fun z : ℤ × ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z.2
        (fun m => (n * m : ℕ)) (fun m => -(n * (m + 1) : ℕ)) := by
    apply int_cases_primrec (fun a : (ℤ × ℤ) × ℕ => a.1.2)
      (fun a m => ((a.2 * m : ℕ) : ℤ))
      (fun a m => -((a.2 * (m + 1) : ℕ) : ℤ))
    · exact Primrec.snd.comp Primrec.fst
    · exact (int_ofNat_primrec.comp (Primrec.nat_mul.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
    · exact (int_negNat_primrec.comp (Primrec.nat_mul.comp
        (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to₂
  have hh : Primrec₂ fun z : ℤ × ℤ => fun n : ℕ =>
      Int.casesOn (motive := fun _ => ℤ) z.2
        (fun m => -(((n + 1) * m : ℕ) : ℤ))
        (fun m => (((n + 1) * (m + 1) : ℕ) : ℤ)) := by
    apply int_cases_primrec (fun a : (ℤ × ℤ) × ℕ => a.1.2)
      (fun a m => -(((a.2 + 1) * m : ℕ) : ℤ))
      (fun a m => (((a.2 + 1) * (m + 1) : ℕ) : ℤ))
    · exact Primrec.snd.comp Primrec.fst
    · exact (int_negNat_primrec.comp (Primrec.nat_mul.comp
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
    · exact (int_ofNat_primrec.comp (Primrec.nat_mul.comp
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.succ.comp Primrec.snd))).to₂
  have hc := int_cases_primrec (fun z : ℤ × ℤ => z.1) _ _ Primrec.fst hg hh
  apply hc.to₂.of_eq
  intro a b
  cases a <;> cases b <;> simp [Int.negSucc_eq] <;> ring


private theorem mulExp_length (es fs : List ℕ) :
    (mulExp es fs).length = max es.length fs.length := by
  induction es generalizing fs with
  | nil => simp [mulExp]
  | cons a es ih =>
    cases fs with
    | nil => simp [mulExp]
    | cons b fs => simp [mulExp, ih, Nat.succ_max_succ]

private theorem mulExp_getD (es fs : List ℕ) (i : ℕ) :
    (mulExp es fs).getD i 0 = es.getD i 0 + fs.getD i 0 := by
  induction es generalizing fs i with
  | nil => simp [mulExp]
  | cons a es ih =>
    cases fs with
    | nil => simp [mulExp]
    | cons b fs => cases i with
      | zero => simp [mulExp]
      | succ i => simpa [mulExp] using ih fs i

private theorem mulExp_as_map (es fs : List ℕ) :
    mulExp es fs = (List.range (max es.length fs.length)).map
      (fun i => es.getD i 0 + fs.getD i 0) := by
  apply List.ext_getElem
  · simp [mulExp_length]
  · intro i hi hi'
    rw [← List.getD_eq_getElem _ 0 hi, mulExp_getD]
    simp

private theorem mulExp_primrec : Primrec₂ mulExp := by
  have hc := Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_max.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    (Primrec.nat_add.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  exact hc.to₂.of_eq fun es fs => (mulExp_as_map es fs).symm

private theorem mul_primrec : Primrec₂ mul := by
  unfold mul
  apply Primrec.list_flatMap Primrec.fst
  apply Primrec.list_map (Primrec.snd.comp Primrec.fst)
  exact (Primrec.pair
    (int_mul_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (mulExp_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))).to₂


private theorem power_primrec : Primrec₂ power := by
  have hc := Primrec.nat_rec (Primrec.const ([(1, [])] : Poly))
    (mul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact hc.of_eq fun p n => by induction n <;> simp [power, *]

private theorem polyVar_primrec : Primrec polyVar := by
  have hr : Primrec fun n : ℕ => List.replicate n (0 : ℕ) := by
    have hc := Primrec.list_map Primrec.list_range (Primrec.const (0 : ℕ)).to₂
    exact hc.of_eq fun n => by simp
  unfold polyVar
  exact Primrec.list_cons.comp
    (Primrec.pair (Primrec.const (1 : ℤ))
      (Primrec.list_append.comp hr (Primrec.const [1]))) (Primrec.const [])

private theorem variableIndex_primrec (j : ℕ) :
    Primrec₂ fun n i => variableIndex n i j := by
  change Primrec fun ni : ℕ × ℕ => variableIndex ni.1 ni.2 j
  cases j with
  | zero => simpa [variableIndex] using (Primrec.snd : Primrec fun ni : ℕ × ℕ => ni.2)
  | succ j =>
    simpa [variableIndex] using
      (Primrec.nat_add.comp Primrec.fst
        (Primrec₂.natPair.comp Primrec.snd (Primrec.const j)))

private theorem substituteExp_primrec (es : List ℕ) (k : ℕ) :
    Primrec₂ fun n i => substituteExp es
      (fun j => polyVar (variableIndex n i (j + k))) := by
  change Primrec fun ni : ℕ × ℕ => substituteExp es
    (fun j => polyVar (variableIndex ni.1 ni.2 (j + k)))
  induction es generalizing k with
  | nil => simpa [substituteExp] using (Primrec.const ([(1, [])] : Poly))
  | cons e es ih =>
    have hc := mul_primrec.comp
      (power_primrec.comp (polyVar_primrec.comp (variableIndex_primrec k))
        (Primrec.const e)) (ih (k + 1))
    exact hc.of_eq fun ni => by
      simp only [substituteExp, Nat.zero_add]
      congr 2
      funext j
      congr 2
      omega

private theorem substitute_primrec (d : Poly) (k : ℕ) :
    Primrec₂ fun n i => substitute d
      (fun j => polyVar (variableIndex n i (j + k))) := by
  change Primrec fun ni : ℕ × ℕ => substitute d
    (fun j => polyVar (variableIndex ni.1 ni.2 (j + k)))
  induction d with
  | nil => simpa [substitute] using (Primrec.const ([] : Poly))
  | cons a d ih =>
    have hc := Primrec.list_append.comp
      (mul_primrec.comp (Primrec.const ([(a.1, [])] : Poly))
        (substituteExp_primrec a.2 k)) ih
    exact hc.of_eq fun ni => by simp [substitute]

private theorem integerConstraint_primrec (d : Poly) : Primrec₂ (integerConstraint d) := by
  change Primrec fun ni : ℕ × ℕ => substitute d
    (fun j => polyVar (variableIndex ni.1 ni.2 j))
  have hc := substitute_primrec d 0
  unfold Primrec₂ at hc
  exact hc.of_eq fun ni => by simp only [Nat.add_zero]

private theorem arity_primrec : Primrec arity := by
  unfold arity
  have ht : Primrec₂ fun _p : Poly => fun t : ℤ × List ℕ => t.2.length :=
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr (Primrec.list_map Primrec.id ht) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

/-- The raw integer polynomial compiler is primitive recursive for every fixed
polynomial used to define the integers. -/
theorem compile_primrec (d : Poly) : Primrec (compile d) := by
  unfold compile
  apply Primrec.list_append.comp (mul_primrec.comp Primrec.id Primrec.id)
  apply Primrec.list_flatMap (Primrec.list_range.comp arity_primrec)
  have hi := (integerConstraint_primrec d).comp (arity_primrec.comp Primrec.fst) Primrec.snd
  exact (mul_primrec.comp hi hi).to₂

/-- The compiler acts computably on the standard encodings of integer
coefficient lists and exponent lists. -/
theorem compile_computable (d : Poly) : Computable (compile d) :=
  (compile_primrec d).to_comp

/-- A defining polynomial yields a computable many-one reduction of integer
polynomial solvability to field polynomial solvability. -/
theorem integer_solvability_manyOne {K : TotallyRealField}
    [LinearOrder K.carrier] [IsStrictOrderedRing K.carrier]
    (d : Poly) (hd : DefinesIntegers K.carrier d) :
    HasIntegerSolution ≤₀ HasFieldSolution K := by
  refine ⟨compile d, compile_computable d, ?_⟩
  intro p
  simpa only [HasFieldSolution, ← eval_eq_EvalIntPoly] using compile_correct d hd p

/-- Undecidability transfers from the integer problem through the compiler.
The undecidability of integer polynomial solvability is an explicit premise. -/
theorem field_solvability_undecidable {K : TotallyRealField}
    [LinearOrder K.carrier] [IsStrictOrderedRing K.carrier]
    (d : Poly) (hd : DefinesIntegers K.carrier d)
    (hInteger : ¬ ComputablePred HasIntegerSolution) :
    ¬ ComputablePred (HasFieldSolution K) := by
  intro hField
  exact hInteger (ComputablePred.computable_of_manyOneReducible
    (integer_solvability_manyOne d hd) hField)

end TotallyRealH10.Sec7_IntegerReductionComputable
