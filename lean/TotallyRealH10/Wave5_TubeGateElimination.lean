import TotallyRealH10.External
import TotallyRealH10.Sec6_EllipticDiophantine
import TotallyRealH10.Sec6_MarkedSquaring
import TotallyRealH10.Wave3_TubeAndGate
import TotallyRealH10.Wave3_SquaringAndRecognition

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace TotallyRealH10.Wave5_TubeGateElimination

open MvPolynomial
open scoped TensorProduct
open TotallyRealH10.FieldCoordinateEquations
open TotallyRealH10.Sec6_EllipticDiophantine
open TotallyRealH10.Wave3_TubeAndGate (IsPolyA)

/-! ## 1. Raw toolkit: polynomial and Diophantine-graph functions in basis coordinates -/

section Raw

variable {K : Type*} [Field K] {σ : Type*}

theorem polyFn_congr {f g : (σ → K) → K} (hf : IsPolyFn f) (h : ∀ x, f x = g x) :
    IsPolyFn g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun x => (hp x).trans (h x)⟩

/-- Evaluation of a fixed rational polynomial at a polynomial function. -/
theorem polyFn_aeval [Algebra ℚ K] (p : Polynomial ℚ) {f : (σ → K) → K} (hf : IsPolyFn f) :
    IsPolyFn (fun x => Polynomial.aeval (f x) p) := by
  simp only [Polynomial.aeval_eq_sum_range, Algebra.smul_def]
  exact Wave3_TubeAndGate.IsPolyFn.sum _ fun i _ => (IsPolyFn.const _).mul (hf.pow i)

variable {A : Type*} [CommRing A] [Algebra K A] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι K A)

theorem dec_repr (v : A) : b.equivFun.symm (fun k => b.repr v k) = v :=
  b.equivFun.symm_apply_apply v

theorem repr_dec (c : ι → K) (k : ι) : b.repr (b.equivFun.symm c) k = c k :=
  congrFun (b.equivFun.apply_symm_apply c) k

theorem eq_dec_iff (v : A) (c : ι → K) : (∀ k, b.repr v k = c k) ↔ v = b.equivFun.symm c := by
  constructor
  · intro h
    rw [← dec_repr b v]
    congr 1
    funext k
    exact h k
  · rintro rfl k
    exact repr_dec b c k

variable {b}

theorem isPolyA_congr {f g : (σ → K) → A} (hf : IsPolyA b f) (h : ∀ x, f x = g x) :
    IsPolyA b g := by
  have : f = g := funext h
  rwa [this] at hf

theorem isPolyA_sum {J : Type*} (s : Finset J) {f : J → (σ → K) → A}
    (hf : ∀ j ∈ s, IsPolyA b (f j)) : IsPolyA b (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyA.const (σ := σ) (b := b) (0 : A)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `K`-linear maps between finite `K`-algebras preserve coordinatewise polynomiality. -/
theorem isPolyA_linear {A₂ : Type*} [CommRing A₂] [Algebra K A₂] {ι₂ : Type*} [Fintype ι₂]
    (b₂ : Module.Basis ι₂ K A₂) (L : A →ₗ[K] A₂) {f : (σ → K) → A} (hf : IsPolyA b f) :
    IsPolyA b₂ (fun x => L (f x)) := by
  intro k
  have e : (fun x => b₂.repr (L (f x)) k) =
      fun x => ∑ i, b.repr (f x) i * b₂.repr (L (b i)) k := by
    funext x
    conv_lhs => rw [← b.sum_repr (f x)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  rw [e]
  exact Wave3_TubeAndGate.IsPolyFn.sum _ fun i _ => IsPolyFn.mul (hf i) (IsPolyFn.const _)

/-- Equality of two coordinatewise polynomial `A`-valued functions is Diophantine. -/
theorem dio_eqA {f g : (σ → K) → A} (hf : IsPolyA b f) (hg : IsPolyA b g) :
    IsDiophantineOn (fun x => f x = g x) := by
  refine (dio_forall fun k => dio_eq (hf k) (hg k)).congr fun x => ?_
  exact ⟨fun h => b.repr.injective (Finsupp.ext h), fun h k => by rw [h]⟩

variable (b)

/-- The graph of `f`, read in `b`-coordinates of its value, is Diophantine. -/
def DG (f : (σ → K) → A) : Prop :=
  IsDiophantineOn (fun z : σ ⊕ ι → K =>
    ∀ k, b.repr (f (fun s => z (Sum.inl s))) k = z (Sum.inr k))

variable {b}

theorem DG.of_poly {f : (σ → K) → A} (hf : IsPolyA b f) : DG b f :=
  dio_forall fun k => dio_eq (Wave3_TubeAndGate.IsPolyFn.precomp (hf k) Sum.inl) (IsPolyFn.var _)

theorem DG.congr {f g : (σ → K) → A} (hf : DG b f) (h : ∀ x, f x = g x) : DG b g := by
  have : f = g := funext h
  rwa [this] at hf

/-- Composition of a coordinatewise polynomial map with Diophantine-graph functions. -/
theorem DG.comp {J : Type*} [Finite J] {h : J → (σ → K) → A} (hh : ∀ j, DG b (h j))
    {g : (J × ι → K) → A} (hg : IsPolyA b g) :
    DG b (fun x => g (fun p => b.repr (h p.1 x) p.2)) := by
  have h1 : IsDiophantineOn (fun w : (σ ⊕ ι) ⊕ (J × ι) → K =>
      (∀ j, ∀ k, b.repr (h j (fun s => w (Sum.inl (Sum.inl s)))) k = w (Sum.inr (j, k))) ∧
      ∀ k, b.repr (g (fun p => w (Sum.inr p))) k = w (Sum.inl (Sum.inr k))) := by
    refine IsDiophantineOn.and (dio_forall fun j => ?_)
      (dio_forall fun k => dio_eq ?_ (IsPolyFn.var _))
    · exact (hh j).reindex (Sum.elim (fun s => Sum.inl (Sum.inl s)) (fun k => Sum.inr (j, k)))
    · exact Wave3_TubeAndGate.IsPolyFn.precomp (hg k) Sum.inr
  refine (IsDiophantineOn.exists_tuple h1).congr fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨y, hy, hgy⟩ k
    have hyy : (fun p : J × ι => b.repr (h p.1 fun s => z (Sum.inl s)) p.2) = y :=
      funext fun p => hy p.1 p.2
    rw [hyy]
    exact hgy k
  · intro hz
    exact ⟨fun p => b.repr (h p.1 fun s => z (Sum.inl s)) p.2, fun j k => rfl, hz⟩

theorem DG.map₁ {f : (σ → K) → A} (hf : DG b f) (op : A → A)
    (hop : IsPolyA b (fun c : ι → K => op (b.equivFun.symm c))) :
    DG b (fun x => op (f x)) := by
  have h := DG.comp (J := Unit) (h := fun _ => f) (fun _ => hf)
    (g := fun c : Unit × ι → K => op (b.equivFun.symm (fun k => c ((), k))))
    (IsPolyA.precomp hop (fun k => ((), k)))
  exact h.congr fun x => by simp only [dec_repr]

theorem DG.map₂ {f g : (σ → K) → A} (hf : DG b f) (hg : DG b g) (op : A → A → A)
    (hop : IsPolyA b (fun c : Bool × ι → K =>
      op (b.equivFun.symm (fun k => c (true, k))) (b.equivFun.symm (fun k => c (false, k))))) :
    DG b (fun x => op (f x) (g x)) := by
  have h := DG.comp (J := Bool) (h := fun j => cond j f g)
    (fun j => by cases j <;> assumption) hop
  exact h.congr fun x => by simp only [dec_repr, Bool.cond_true, Bool.cond_false]

theorem DG.add {f g : (σ → K) → A} (hf : DG b f) (hg : DG b g) : DG b (fun x => f x + g x) :=
  hf.map₂ hg (· + ·) ((IsPolyA.coords _).add (IsPolyA.coords _))

theorem DG.sub {f g : (σ → K) → A} (hf : DG b f) (hg : DG b g) : DG b (fun x => f x - g x) :=
  hf.map₂ hg (· - ·) ((IsPolyA.coords _).sub (IsPolyA.coords _))

theorem DG.mul {f g : (σ → K) → A} (hf : DG b f) (hg : DG b g) : DG b (fun x => f x * g x) :=
  hf.map₂ hg (· * ·) ((IsPolyA.coords _).mul (IsPolyA.coords _))

theorem DG.neg {f : (σ → K) → A} (hf : DG b f) : DG b (fun x => -f x) :=
  (hf.map₁ (fun a => 0 - a) ((IsPolyA.const 0).sub (IsPolyA.coords id))).congr fun x => by simp

theorem DG.pow {f : (σ → K) → A} (hf : DG b f) (n : ℕ) : DG b (fun x => f x ^ n) :=
  hf.map₁ (· ^ n) ((IsPolyA.coords id).pow n)

theorem DG.linear {f : (σ → K) → A} (hf : DG b f) (L : A →ₗ[K] A) : DG b (fun x => L (f x)) :=
  hf.map₁ L (isPolyA_linear b L (IsPolyA.coords id))

/-- A coordinatewise polynomial function equals a Diophantine-graph function: Diophantine. -/
theorem DG.dio_eq_poly {f p : (σ → K) → A} (hf : DG b f) (hp : IsPolyA b p) :
    IsDiophantineOn (fun x => p x = f x) := by
  choose q hq using hp
  have h := IsDiophantineOn.pullback hf (Sum.elim (fun s => X s) q)
  refine h.congr fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, eval_X, hq]
  exact ⟨fun h => (b.repr.injective (Finsupp.ext h)).symm, fun h k => by rw [h]⟩

/-! ### Coefficients of characteristic polynomials -/

/-- A `K[X]`-valued function all of whose coefficients are polynomial functions. -/
def IsPolyP (f : (σ → K) → Polynomial K) : Prop :=
  ∀ m, IsPolyFn (fun x => (f x).coeff m)

omit [Fintype ι] in
theorem IsPolyP.const (p : Polynomial K) : IsPolyP (σ := σ) (fun _ => p) :=
  fun _ => IsPolyFn.const _

omit [Fintype ι] in
theorem IsPolyP.C_of {g : (σ → K) → K} (hg : IsPolyFn g) :
    IsPolyP (fun x => Polynomial.C (g x)) := fun m => by
  by_cases hm : m = 0
  · subst hm
    simpa using hg
  · simpa [Polynomial.coeff_C, hm] using IsPolyFn.const (σ := σ) (0 : K)

omit [Fintype ι] in
theorem IsPolyP.sub {f g : (σ → K) → Polynomial K} (hf : IsPolyP f) (hg : IsPolyP g) :
    IsPolyP (fun x => f x - g x) := fun m => by
  simpa using (hf m).sub (hg m)

omit [Fintype ι] in
theorem IsPolyP.mul {f g : (σ → K) → Polynomial K} (hf : IsPolyP f) (hg : IsPolyP g) :
    IsPolyP (fun x => f x * g x) := fun m => by
  simp only [Polynomial.coeff_mul]
  exact Wave3_TubeAndGate.IsPolyFn.sum _ fun p _ => (hf p.1).mul (hg p.2)

omit [Fintype ι] in
theorem IsPolyP.prod {J : Type*} (s : Finset J) {f : J → (σ → K) → Polynomial K}
    (hf : ∀ j ∈ s, IsPolyP (f j)) : IsPolyP (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyP.const (σ := σ) (1 : Polynomial K)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype ι] in
theorem IsPolyP.sum {J : Type*} (s : Finset J) {f : J → (σ → K) → Polynomial K}
    (hf : ∀ j ∈ s, IsPolyP (f j)) : IsPolyP (fun x => ∑ j ∈ s, f j x) := fun m => by
  simp only [Polynomial.finsetSum_coeff]
  exact Wave3_TubeAndGate.IsPolyFn.sum _ fun j hj => hf j hj m

/-- Every coefficient of the characteristic polynomial of multiplication by a coordinatewise
polynomial element is a polynomial function. -/
theorem charpoly_coeff_polyFn [DecidableEq ι] [Module.Free K A] [Module.Finite K A]
    {f : (σ → K) → A} (hf : IsPolyA b f) (m : ℕ) :
    IsPolyFn (fun x => ((Algebra.lmul K A (f x)).charpoly).coeff m) := by
  have h : ∀ x, (Algebra.lmul K A (f x)).charpoly = (Algebra.leftMulMatrix b (f x)).charpoly :=
    fun x => (LinearMap.charpoly_toMatrix _ b).symm
  have hM : ∀ i j, IsPolyFn (fun x => Algebra.leftMulMatrix b (f x) i j) := fun i j => by
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact (hf.mul (IsPolyA.const (b j))) i
  have hP : IsPolyP (fun x => (Algebra.leftMulMatrix b (f x)).charpoly) := by
    simp only [Matrix.charpoly, Matrix.det_apply', Matrix.charmatrix_apply]
    exact IsPolyP.sum _ fun τ _ => (IsPolyP.const _).mul
      (IsPolyP.prod _ fun i _ => (IsPolyP.const _).sub (IsPolyP.C_of (hM _ _)))
  exact polyFn_congr (hP m) fun x => by rw [h]

end Raw

section RawField

variable {K : Type*} [Field K] {σ : Type*} {F : Type*} [Field F] [Algebra K F] {ι : Type*}
  [Fintype ι] {b : Module.Basis ι K F}

/-- Inversion (with `0⁻¹ = 0`) preserves Diophantine graphs. -/
theorem DG.inv {f : (σ → K) → F} (hf : DG b f) : DG b (fun x => (f x)⁻¹) := by
  have h1 : IsDiophantineOn (fun u : (σ ⊕ ι) ⊕ ι → K =>
      (∀ k, b.repr (f (fun s => u (Sum.inl (Sum.inl s)))) k = u (Sum.inr k)) ∧
      (((∀ k, u (Sum.inr k) = 0) ∧ ∀ k, u (Sum.inl (Sum.inr k)) = 0) ∨
        b.equivFun.symm (fun k => u (Sum.inr k)) *
          b.equivFun.symm (fun k => u (Sum.inl (Sum.inr k))) = 1)) := by
    refine IsDiophantineOn.and ?_ (IsDiophantineOn.or (IsDiophantineOn.and
      (dio_forall fun k => dio_eq (IsPolyFn.var _) (IsPolyFn.const _))
      (dio_forall fun k => dio_eq (IsPolyFn.var _) (IsPolyFn.const _))) ?_)
    · exact hf.reindex (Sum.elim (fun s => Sum.inl (Sum.inl s)) (fun k => Sum.inr k))
    · exact dio_eqA (b := b) ((IsPolyA.coords _).mul (IsPolyA.coords _)) (IsPolyA.const 1)
  refine (IsDiophantineOn.exists_tuple h1).congr fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨y, hy, hcase⟩ k
    have hfy : f (fun s => z (Sum.inl s)) = b.equivFun.symm y := (eq_dec_iff b _ _).mp hy
    rcases hcase with ⟨hy0, hw0⟩ | hmul
    · have hy' : y = 0 := funext hy0
      rw [hfy, hy', map_zero, inv_zero, map_zero, hw0 k]
      rfl
    · rw [← hfy] at hmul
      have : (f fun s => z (Sum.inl s))⁻¹ = b.equivFun.symm (fun k => z (Sum.inr k)) :=
        (eq_inv_of_mul_eq_one_right hmul).symm
      rw [this, repr_dec]
  · intro hz
    refine ⟨fun k => b.repr (f fun s => z (Sum.inl s)) k, fun k => rfl, ?_⟩
    have hw : (f fun s => z (Sum.inl s))⁻¹ = b.equivFun.symm (fun k => z (Sum.inr k)) :=
      (eq_dec_iff b _ _).mp hz
    by_cases h0 : f (fun s => z (Sum.inl s)) = 0
    · left
      refine ⟨fun k => by rw [h0, map_zero]; rfl, fun k => ?_⟩
      rw [← hz k, h0, inv_zero, map_zero]
      rfl
    · right
      rw [dec_repr, ← hw]
      exact mul_inv_cancel₀ h0

theorem DG.div {f g : (σ → K) → F} (hf : DG b f) (hg : DG b g) : DG b (fun x => f x / g x) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

/-- Non-vanishing of a Diophantine-graph function is Diophantine. -/
theorem DG.dio_ne_zero {f : (σ → K) → F} (hf : DG b f) : IsDiophantineOn (fun x => f x ≠ 0) := by
  refine ((hf.mul hf.inv).dio_eq_poly (IsPolyA.const (1 : F))).congr fun x => ?_
  constructor
  · intro h h0
    rw [h0, zero_mul] at h
    exact one_ne_zero h
  · intro h
    exact (mul_inv_cancel₀ h).symm

end RawField

/-! ## 2. A coding of mixed objects: points, `F`, `K ⊗_ℚ F` and `K` -/

section Objects

open Sec6_MarkedSquaring

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F] [Module.Finite ℚ E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- The `K`-basis of `𝒜 = K ⊗_ℚ F` induced by a `ℚ`-basis of `F`. -/
noncomputable abbrev tb : Module.Basis (Fin (Module.finrank ℚ E.F)) K.carrier (EtaleTensor K E) :=
  Algebra.TensorProduct.basis K.carrier (Module.finBasis ℚ E.F)

/-- A mixed object: a curve point, an element of `F`, an element of `𝒜` and a scalar of `K`. -/
abbrev Obj : Type := E.points × E.F × EtaleTensor K E × K.carrier

/-- Coordinates of a mixed object. -/
abbrev OIdx (ιb : Type*) : Type _ :=
  (Fin 3 × ιb) ⊕ (ιb ⊕ (Fin (Module.finrank ℚ E.F) ⊕ Unit))

theorem enc_x (p : E.points) : enc E.B p 1 = xCoord p := by
  rcases p with _ | ⟨x, y, h⟩ <;> rfl

theorem enc_y (p : E.points) : enc E.B p 2 = yCoord p := by
  rcases p with _ | ⟨x, y, h⟩ <;> rfl

/-- The coding of mixed objects by `K`-tuples. -/
noncomputable def objCoding : Coding K.carrier (Obj E) (OIdx E ιb) where
  e o := Sum.elim ((pointCodingK E b).e o.1)
    (Sum.elim (fun k => b.repr o.2.1 k)
      (Sum.elim (fun k => (tb E).repr o.2.2.1 k) (fun _ => o.2.2.2)))
  inj := by
    rintro ⟨p, f, a, c⟩ ⟨p', f', a', c'⟩ h
    have h1 : p = p' := (pointCodingK E b).inj (funext fun r => congrFun h (Sum.inl r))
    have h2 : f = f' := b.repr.injective (Finsupp.ext fun k => congrFun h (Sum.inr (Sum.inl k)))
    have h3 : a = a' := (tb E).repr.injective
      (Finsupp.ext fun k => congrFun h (Sum.inr (Sum.inr (Sum.inl k))))
    have h4 : c = c' := congrFun h (Sum.inr (Sum.inr (Sum.inr ())))
    rw [h1, h2, h3, h4]
  im := by
    refine ((pointCodingK E b).im.reindex Sum.inl).congr fun v => ?_
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨(p, b.equivFun.symm (fun k => v (Sum.inr (Sum.inl k))),
        (tb E).equivFun.symm (fun k => v (Sum.inr (Sum.inr (Sum.inl k)))),
        v (Sum.inr (Sum.inr (Sum.inr ())))), ?_⟩
      funext r
      rcases r with r | k | k | u
      · exact congrFun hp r
      · exact repr_dec b _ k
      · exact repr_dec (tb E) _ k
      · rfl
    · rintro ⟨o, rfl⟩
      exact ⟨o.1, rfl⟩

variable {E b}

/-- A relation between points, Diophantine over `K`, lifts to mixed objects. -/
theorem lift {ι : Type*} [Finite ι] {R : (ι → E.points) → Prop}
    (h : (pointCodingK E b).Dioph R) :
    (objCoding E b).Dioph (fun a : ι → Obj E => R (fun i => (a i).1)) := by
  refine (IsDiophantineOn.and (Coding.Dioph.univ (C := objCoding E b) ι)
    (h.reindex (fun p : ι × (Fin 3 × ιb) => (p.1, (Sum.inl p.2 : OIdx E ιb))))).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, ⟨a₀, ha₀, hR⟩⟩
    have : a₀ = fun i => (a i).1 := funext fun i => (pointCodingK E b).inj
      (funext fun r => (ha₀ i r).trans (ha i (Sum.inl r)).symm)
    subst this
    exact ⟨a, ha, hR⟩
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, ⟨fun i => (a i).1, fun i r => ha i (Sum.inl r), hR⟩⟩

/-- A relation that only involves the point components descends to the point coding. -/
theorem lower {ι : Type*} [Finite ι] {R : (ι → E.points) → Prop}
    (h : (objCoding E b).Dioph (fun a : ι → Obj E => R (fun i => (a i).1))) :
    (pointCodingK E b).Dioph R := by
  have h' := IsDiophantineOn.pullback h
    (fun p : ι × OIdx E ιb => (Sum.elim (fun r => X (p.1, r)) (fun _ => 0) p.2 :
      MvPolynomial (ι × (Fin 3 × ιb)) K.carrier))
  refine h'.congr fun x => ?_
  constructor
  · rintro ⟨a, ha, hR⟩
    refine ⟨fun i => (a i).1, fun i r => ?_, hR⟩
    have h1 : (objCoding E b).e (a i) (Sum.inl r) = x (i, r) := by simpa using ha i (Sum.inl r)
    exact h1
  · rintro ⟨a₀, ha₀, hR⟩
    refine ⟨fun i => (a₀ i, 0, 0, 0), fun i r => ?_, hR⟩
    rcases r with r | k | k | u
    · have h1 : (pointCodingK E b).e (a₀ i) r = eval x (X (i, r)) := by simpa using ha₀ i r
      exact h1
    · simp [objCoding]
    · simp [objCoding]
    · simp [objCoding]

/-- Finite conjunctions of coded Diophantine relations. -/
theorem dforall {k : Type*} [Field k] {α ρ : Type*} {C : Coding k α ρ} {ι κ : Type*}
    [Finite ι] [Finite κ] {R : κ → (ι → α) → Prop} (h : ∀ j, C.Dioph (R j)) :
    C.Dioph (fun a => ∀ j, R j a) := by
  refine (IsDiophantineOn.and (Coding.Dioph.univ (C := C) ι) (dio_forall h)).congr fun x => ?_
  constructor
  · rintro ⟨⟨a, ha, -⟩, hall⟩
    refine ⟨a, ha, fun j => ?_⟩
    obtain ⟨c, hc, hR⟩ := hall j
    rwa [Coding.eq_of_codes hc ha] at hR
  · rintro ⟨a, ha, hR⟩
    exact ⟨⟨a, ha, trivial⟩, fun j => ⟨a, ha, hR j⟩⟩

variable (E b)

/-! ### Decoders -/

/-- The `x`-coordinate of the point component of the `i`-th object. -/
noncomputable def decX {ι : Type*} (x : ι × OIdx E ιb → K.carrier) (i : ι) : E.F :=
  b.equivFun.symm (fun k => x (i, Sum.inl (1, k)))

noncomputable def decY {ι : Type*} (x : ι × OIdx E ιb → K.carrier) (i : ι) : E.F :=
  b.equivFun.symm (fun k => x (i, Sum.inl (2, k)))

noncomputable def decF {ι : Type*} (x : ι × OIdx E ιb → K.carrier) (i : ι) : E.F :=
  b.equivFun.symm (fun k => x (i, Sum.inr (Sum.inl k)))

noncomputable def decA {ι : Type*} (x : ι × OIdx E ιb → K.carrier) (i : ι) : EtaleTensor K E :=
  (tb E).equivFun.symm (fun k => x (i, Sum.inr (Sum.inr (Sum.inl k))))

def decK {ι : Type*} (x : ι × OIdx E ιb → K.carrier) (i : ι) : K.carrier :=
  x (i, Sum.inr (Sum.inr (Sum.inr ())))

variable {ι : Type*}

omit [Module.Finite ℚ E.F] in
theorem pointCodingK_e (p : E.points) (r : Fin 3 × ιb) :
    (pointCodingK E b).e p r = b.repr (enc E.B p r.1) r.2 := rfl

theorem objCoding_inl (o : Obj E) (r : Fin 3 × ιb) :
    (objCoding E b).e o (Sum.inl r) = b.repr (enc E.B o.1 r.1) r.2 := rfl

theorem objCoding_F (o : Obj E) (k : ιb) :
    (objCoding E b).e o (Sum.inr (Sum.inl k)) = b.repr o.2.1 k := rfl

theorem objCoding_A (o : Obj E) (k : Fin (Module.finrank ℚ E.F)) :
    (objCoding E b).e o (Sum.inr (Sum.inr (Sum.inl k))) = (tb E).repr o.2.2.1 k := rfl

theorem objCoding_K (o : Obj E) :
    (objCoding E b).e o (Sum.inr (Sum.inr (Sum.inr ()))) = o.2.2.2 := rfl

theorem decX_codes (a : ι → Obj E) :
    decX E b (fun p : ι × OIdx E ιb => (objCoding E b).e (a p.1) p.2) =
      fun i => xCoord (a i).1 := by
  funext i
  simp only [decX, objCoding_inl, dec_repr, enc_x]

theorem decY_codes (a : ι → Obj E) :
    decY E b (fun p : ι × OIdx E ιb => (objCoding E b).e (a p.1) p.2) =
      fun i => yCoord (a i).1 := by
  funext i
  simp only [decY, objCoding_inl, dec_repr, enc_y]

theorem decF_codes (a : ι → Obj E) :
    decF E b (fun p : ι × OIdx E ιb => (objCoding E b).e (a p.1) p.2) = fun i => (a i).2.1 := by
  funext i
  simp only [decF, objCoding_F, dec_repr]

theorem decA_codes (a : ι → Obj E) :
    decA E (fun p : ι × OIdx E ιb => (objCoding E b).e (a p.1) p.2) = fun i => (a i).2.2.1 := by
  funext i
  simp only [decA, objCoding_A, dec_repr]

theorem decK_codes (a : ι → Obj E) :
    decK E (fun p : ι × OIdx E ιb => (objCoding E b).e (a p.1) p.2) =
      fun i => (a i).2.2.2 := by
  funext i
  simp only [decK, objCoding_K]

theorem polyX (i : ι) : IsPolyA b (fun x : ι × OIdx E ιb → K.carrier => decX E b x i) :=
  IsPolyA.coords _

theorem polyY (i : ι) : IsPolyA b (fun x : ι × OIdx E ιb → K.carrier => decY E b x i) :=
  IsPolyA.coords _

theorem polyF (i : ι) : IsPolyA b (fun x : ι × OIdx E ιb → K.carrier => decF E b x i) :=
  IsPolyA.coords _

theorem polyA (i : ι) :
    IsPolyA (tb E) (fun x : ι × OIdx E ιb → K.carrier => decA E x i) :=
  IsPolyA.coords _

theorem polyK (i : ι) : IsPolyFn (fun x : ι × OIdx E ιb → K.carrier => decK E x i) :=
  IsPolyFn.var _

variable {E b}

/-- A relation that is a Diophantine condition on the decoded coordinates. -/
theorem of_dec [Finite ι]
    (P : (ι → E.F) → (ι → E.F) → (ι → E.F) → (ι → EtaleTensor K E) → (ι → K.carrier) → Prop)
    (hP : IsDiophantineOn (fun x : ι × OIdx E ιb → K.carrier =>
      P (decX E b x) (decY E b x) (decF E b x) (decA E x) (decK E x))) :
    (objCoding E b).Dioph (fun a : ι → Obj E =>
      P (fun i => xCoord (a i).1) (fun i => yCoord (a i).1) (fun i => (a i).2.1)
        (fun i => (a i).2.2.1) (fun i => (a i).2.2.2)) :=
  Coding.Dioph.of_code hP fun a => by
    rw [decX_codes, decY_codes, decF_codes, decA_codes, decK_codes]

end Objects

/-! ## 3. The single-shift test `SqTest` is Diophantine -/

section Test

open Sec6_MarkedSquaring

variable {K : TotallyRealField} {E : MarkedCarrier K} [CharZero E.F] [Module.Finite ℚ E.F]
  {ιb : Type*} [Fintype ιb] {b : Module.Basis ιb K.carrier E.F}

/-- The local parameter `-x/y` as a function of the coordinates. -/
def prm (x y : E.F) : E.F := -x / y

/-- The ordinary truncated logarithm as a function of the coordinates. -/
def oTr (e : ℕ) (x y : E.F) : E.F := logarithmTruncation E.B e (prm x y)

/-- The conjugate truncated logarithm as a function of the coordinates. -/
def cTr (e : ℕ) (x y : E.F) : E.F :=
  logarithmTruncation (E.sigma E.B) e (E.sigma (prm x y))

/-- The nine inputs of a group as functions of the coordinates of `U` and `V`. -/
def inputsOf (e : ℕ) (D : E.F) (xU yU xV yV : Fin 3 → E.F) : Fin 9 → E.F :=
  ![(xU 0)⁻¹, (xU 1)⁻¹, (xU 2)⁻¹,
    E.sigma (xV 0)⁻¹, E.sigma (xV 1)⁻¹, E.sigma (xV 2)⁻¹,
    (oTr e (xU 1) (yU 1) / oTr e (xU 0) (yU 0) -
      cTr e (xV 1) (yV 1) / cTr e (xV 0) (yV 0)) / D ^ (e - 1),
    (oTr e (xU 2) (yU 2) / oTr e (xU 0) (yU 0) -
      cTr e (xV 2) (yV 2) / cTr e (xV 0) (yV 0)) / D ^ (e - 1),
    ((oTr e (xU 1) (yU 1) / oTr e (xU 0) (yU 0)) ^ 2 -
      oTr e (xU 2) (yU 2) / oTr e (xU 0) (yU 0)) / D ^ (e - 1)]

theorem groupInputs_eq (e : ℕ) (D : E.F) (U V : Fin 3 → E.points) :
    groupInputs e D U V = inputsOf e D (fun j => xCoord (U j)) (fun j => yCoord (U j))
      (fun j => xCoord (V j)) (fun j => yCoord (V j)) := rfl

section DGInputs

variable {σ : Type*}

theorem dg_logTr (B : E.F) (e : ℕ) {f : (σ → K.carrier) → E.F} (hf : DG b f) :
    DG b (fun x => logarithmTruncation B e (f x)) :=
  hf.map₁ (logarithmTruncation B e) (by
    unfold logarithmTruncation Sec6_TruncatedLog.truncLog
    exact (IsPolyA.coords id).add
      (isPolyA_sum _ fun j _ => (IsPolyA.const _).mul ((IsPolyA.coords id).pow j)))

theorem dg_prm {fx fy : (σ → K.carrier) → E.F} (hx : DG b fx) (hy : DG b fy) :
    DG b (fun x => prm (fx x) (fy x)) :=
  hx.neg.div hy

theorem dg_oTr (e : ℕ) {fx fy : (σ → K.carrier) → E.F} (hx : DG b fx) (hy : DG b fy) :
    DG b (fun x => oTr e (fx x) (fy x)) :=
  dg_logTr _ e (dg_prm hx hy)

theorem dg_cTr (e : ℕ) {fx fy : (σ → K.carrier) → E.F} (hx : DG b fx) (hy : DG b fy) :
    DG b (fun x => cTr e (fx x) (fy x)) :=
  dg_logTr _ e ((dg_prm hx hy).linear E.sigma.toLinearMap)

theorem dg_inputs (e : ℕ) {D : (σ → K.carrier) → E.F} (hD : DG b D)
    {xU yU xV yV : Fin 3 → (σ → K.carrier) → E.F}
    (hxU : ∀ l, DG b (xU l)) (hyU : ∀ l, DG b (yU l))
    (hxV : ∀ l, DG b (xV l)) (hyV : ∀ l, DG b (yV l)) (j : Fin 9) :
    DG b (fun x => inputsOf e (D x) (fun l => xU l x) (fun l => yU l x)
      (fun l => xV l x) (fun l => yV l x) j) := by
  have hO : ∀ l, DG b (fun x => oTr e (xU l x) (yU l x)) := fun l => dg_oTr e (hxU l) (hyU l)
  have hC : ∀ l, DG b (fun x => cTr e (xV l x) (yV l x)) := fun l => dg_cTr e (hxV l) (hyV l)
  have hDe : DG b (fun x => D x ^ (e - 1)) := hD.pow _
  fin_cases j
  · exact (hxU 0).inv
  · exact (hxU 1).inv
  · exact (hxU 2).inv
  · exact (hxV 0).inv.linear E.sigma.toLinearMap
  · exact (hxV 1).inv.linear E.sigma.toLinearMap
  · exact (hxV 2).inv.linear E.sigma.toLinearMap
  · exact (((hO 1).div (hO 0)).sub ((hC 1).div (hC 0))).div hDe
  · exact (((hO 2).div (hO 0)).sub ((hC 2).div (hC 0))).div hDe
  · exact ((((hO 1).div (hO 0)).pow 2).sub ((hO 2).div (hO 0))).div hDe

end DGInputs

/-! ### Point relations -/

omit [Module.Finite ℚ E.F] in
theorem ne_zero_diophF :
    (pointCodingF E).Dioph (fun a : Fin 1 → E.points => a 0 ≠ 0) := by
  refine Coding.Dioph.of_code (P := fun x => x (0, 0) = 1) (by dioph) fun a => ?_
  show a 0 ≠ 0 ↔ enc E.B (a 0) 0 = 1
  rcases a 0 with _ | ⟨x, y, h⟩
  · exact ⟨fun h => absurd rfl h, fun h => absurd h zero_ne_one⟩
  · exact ⟨fun _ => rfl, fun _ => WeierstrassCurve.Affine.Point.some_ne_zero h⟩

omit [Module.Finite ℚ E.F] in
theorem ne_zero_diophK (b : Module.Basis ιb K.carrier E.F) :
    (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => a 0 ≠ 0) :=
  (ne_zero_diophF (E := E)).restrict b

omit [Module.Finite ℚ E.F] in
theorem tripleSum_diophK (b : Module.Basis ιb K.carrier E.F) :
    (pointCodingK E b).Dioph (fun a : Fin 3 → E.points => (3 : ℕ) • a 0 = a 1 + a 2) := by
  refine (Coding.Dioph.exists_one (R := fun a t => (3 : ℕ) • a 0 = t ∧ t = a 1 + a 2)
    (((triple_diophK E b).pull2 (Rel := fun x y => (3 : ℕ) • x = y) (Sum.inl 0) (Sum.inr ())).and
      ((add_diophK E b).add_at (Sum.inl 1) (Sum.inl 2) (Sum.inr ())))).congr fun a => ?_
  exact ⟨fun ⟨t, h1, h2⟩ => h1.trans h2, fun h => ⟨_, h, rfl⟩⟩

/-! ### Variables of the flattened test -/

variable (E)

/-- The index of the `8 [F : ℚ]` groups. -/
abbrev GI : Type := Fin (8 * Module.finrank ℚ E.F)

/-- Witnesses of the flattened test: `U`, `V = [3]P - U`, `Y`, `Yinv`, and `(c, s, t, z)`. -/
abbrev Kap : Type :=
  (GI E × Fin 3) ⊕ ((GI E × Fin 3) ⊕ ((GI E × Fin 9) ⊕ ((GI E × Fin 9) ⊕ Fin 4)))

/-- All variables of the flattened test: the three points, the shift, and the witnesses. -/
abbrev TV : Type := (Fin 3 ⊕ Unit) ⊕ Kap E

abbrev iP (j : Fin 3) : TV E := Sum.inl (Sum.inl j)
abbrev iξ : TV E := Sum.inl (Sum.inr ())
abbrev iU (p : GI E × Fin 3) : TV E := Sum.inr (Sum.inl p)
abbrev iV (p : GI E × Fin 3) : TV E := Sum.inr (Sum.inr (Sum.inl p))
abbrev iY (p : GI E × Fin 9) : TV E := Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
abbrev iW (p : GI E × Fin 9) : TV E := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
abbrev iC (l : Fin 4) : TV E := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))

variable {E}

/-- The flattened body of `SqTest`: every witness is a mixed object. -/
def Body (T : HeightTube K) (e : ℕ) (a : TV E → Obj E) : Prop :=
  (contact T (a (iξ E)).2.2.2 ^ (e - 1) ≠ 0 ∧ T.inTube (a (iξ E)).2.2.2) ∧
  (∀ p : GI E × Fin 3, ∃ Q : E.points, (3 : ℕ) • Q = (a (iU E p)).1) ∧
  (∀ p : GI E × Fin 3, (3 : ℕ) • (a (iP E p.2)).1 = (a (iV E p)).1 + (a (iU E p)).1) ∧
  (∀ i : GI E, (a (iU E (i, 0))).1 ≠ 0 ∧ (a (iV E (i, 0))).1 ≠ 0) ∧
  (∀ i : GI E, oTr e (xCoord (a (iU E (i, 0))).1) (yCoord (a (iU E (i, 0))).1) ≠ 0 ∧
    cTr e (xCoord (a (iV E (i, 0))).1) (yCoord (a (iV E (i, 0))).1) ≠ 0) ∧
  (∀ p : GI E × Fin 9, project (a (iY E p)).2.2.1 =
    inputsOf e (algebraMap K.carrier E.F (contact T (a (iξ E)).2.2.2))
      (fun l => xCoord (a (iU E (p.1, l))).1) (fun l => yCoord (a (iU E (p.1, l))).1)
      (fun l => xCoord (a (iV E (p.1, l))).1) (fun l => yCoord (a (iV E (p.1, l))).1) p.2) ∧
  (∀ p : GI E × Fin 9,
    (algebraMap K.carrier (EtaleTensor K E) (contact T (a (iξ E)).2.2.2) +
      (a (iY E p)).2.2.1 ^ 2) * (a (iW E p)).2.2.1 = 1) ∧
  (contact T (a (iξ E)).2.2.2 +
      gatedNorm (contact T (a (iξ E)).2.2.2) (fun i j => (a (iW E (i, j))).2.2.1) ^ 2 ≠ 0 ∧
    (a (iC E 0)).2.2.2 * (contact T (a (iξ E)).2.2.2 +
      gatedNorm (contact T (a (iξ E)).2.2.2) (fun i j => (a (iW E (i, j))).2.2.1) ^ 2) ^ 2 =
        2 * contact T (a (iξ E)).2.2.2 ∧
    (1 - (a (iC E 0)).2.2.2) * ((a (iC E 1)).2.2.2 ^ 4 - (a (iC E 0)).2.2.2 ^ 2) *
      ((a (iC E 2)).2.2.2 ^ 4 - (a (iC E 0)).2.2.2 ^ 2) = (a (iC E 3)).2.2.2 ^ 2)

theorem contact_polyFn (T : HeightTube K) {σ : Type*} {f : (σ → K.carrier) → K.carrier}
    (hf : IsPolyFn f) : IsPolyFn (fun x => contact T (f x)) := by
  unfold contact
  exact (IsPolyFn.const 14).mul (polyFn_aeval _ hf)

theorem body_dioph (T : HeightTube K) (e : ℕ) : (objCoding E b).Dioph (Body T e) := by
  have hD : IsPolyFn (fun x : TV E × OIdx E ιb → K.carrier =>
      contact T (decK E x (iξ E))) := contact_polyFn T (polyK E (iξ E))
  have hN : IsPolyFn (fun x : TV E × OIdx E ιb → K.carrier =>
      gatedNorm (contact T (decK E x (iξ E)))
        (fun i j => decA E x (iW E (i, j)))) := by
    unfold Sec6_MarkedSquaring.gatedNorm Sec5_LocalGate.gatedNorm Sec5_LocalGate.gateComplement
    exact IsPolyA.norm (b := tb E) (IsPolyA.sub (IsPolyA.const 1) (IsPolyA.prod _ fun i _ =>
      IsPolyA.sub (IsPolyA.const 1) (IsPolyA.prod _ fun j _ =>
        IsPolyA.mul (IsPolyA.algebraMap hD) (polyA E (iW E (i, j))))))
  have hDα : DG b (fun x : TV E × OIdx E ιb → K.carrier =>
      algebraMap K.carrier E.F (contact T (decK E x (iξ E)))) :=
    DG.of_poly (IsPolyA.algebraMap hD)
  unfold Body
  refine Coding.Dioph.and ?_ (Coding.Dioph.and ?_ (Coding.Dioph.and ?_ (Coding.Dioph.and ?_
    (Coding.Dioph.and ?_ (Coding.Dioph.and ?_ (Coding.Dioph.and ?_ ?_))))))
  · exact of_dec (P := fun _ _ _ _ Kc => contact T (Kc (iξ E)) ^ (e - 1) ≠ 0 ∧
        T.inTube (Kc (iξ E)))
      (IsDiophantineOn.and (dio_ne (hD.pow _) (IsPolyFn.const 0))
        ((Wave3_TubeAndGate.isDiophantineOn_of_isDiophantine T.inTube_dioph).reindex
          (fun _ : Unit => ((iξ E, Sum.inr (Sum.inr (Sum.inr ()))) : TV E × OIdx E ιb))))
  · exact dforall fun p => lift
      ((lambda_diophK E b).pull1 (Rel := fun S => ∃ Q : E.points, (3 : ℕ) • Q = S) (iU E p))
  · exact dforall fun p => lift
      ((tripleSum_diophK b).pull3 (Rel := fun x y z => (3 : ℕ) • x = y + z)
        (iP E p.2) (iV E p) (iU E p))
  · exact dforall fun i =>
      (lift ((ne_zero_diophK b).pull1 (Rel := fun S => S ≠ 0) (iU E (i, 0)))).and
        (lift ((ne_zero_diophK b).pull1 (Rel := fun S => S ≠ 0) (iV E (i, 0))))
  · exact dforall fun i =>
      (of_dec (P := fun X Y _ _ _ => oTr e (X (iU E (i, 0))) (Y (iU E (i, 0))) ≠ 0)
        (DG.dio_ne_zero (dg_oTr e (DG.of_poly (polyX E b _)) (DG.of_poly (polyY E b _))))).and
      (of_dec (P := fun X Y _ _ _ => cTr e (X (iV E (i, 0))) (Y (iV E (i, 0))) ≠ 0)
        (DG.dio_ne_zero (dg_cTr e (DG.of_poly (polyX E b _)) (DG.of_poly (polyY E b _)))))
  · exact dforall fun p =>
      of_dec (P := fun X Y _ Ac Kc => project (Ac (iY E p)) =
          inputsOf e (algebraMap K.carrier E.F (contact T (Kc (iξ E))))
            (fun l => X (iU E (p.1, l))) (fun l => Y (iU E (p.1, l)))
            (fun l => X (iV E (p.1, l))) (fun l => Y (iV E (p.1, l))) p.2)
        (DG.dio_eq_poly
          (dg_inputs e hDα (fun l => DG.of_poly (polyX E b (iU E (p.1, l))))
            (fun l => DG.of_poly (polyY E b (iU E (p.1, l))))
            (fun l => DG.of_poly (polyX E b (iV E (p.1, l))))
            (fun l => DG.of_poly (polyY E b (iV E (p.1, l)))) p.2)
          (isPolyA_linear b (project (K := K) (E := E)).toLinearMap (polyA E (iY E p))))
  · exact dforall fun p =>
      of_dec (P := fun _ _ _ Ac Kc =>
          (algebraMap K.carrier (EtaleTensor K E) (contact T (Kc (iξ E))) + Ac (iY E p) ^ 2) *
            Ac (iW E p) = 1)
        (dio_eqA (b := tb E)
          (((IsPolyA.algebraMap hD).add ((polyA E (iY E p)).pow 2)).mul (polyA E (iW E p)))
          (IsPolyA.const 1))
  · exact of_dec (P := fun _ _ _ Ac Kc =>
        contact T (Kc (iξ E)) +
            gatedNorm (contact T (Kc (iξ E))) (fun i j => Ac (iW E (i, j))) ^ 2 ≠ 0 ∧
          Kc (iC E 0) * (contact T (Kc (iξ E)) +
            gatedNorm (contact T (Kc (iξ E))) (fun i j => Ac (iW E (i, j))) ^ 2) ^ 2 =
              2 * contact T (Kc (iξ E)) ∧
          (1 - Kc (iC E 0)) * (Kc (iC E 1) ^ 4 - Kc (iC E 0) ^ 2) *
            (Kc (iC E 2) ^ 4 - Kc (iC E 0) ^ 2) = Kc (iC E 3) ^ 2)
      (IsDiophantineOn.and (dio_ne (hD.add (hN.pow 2)) (IsPolyFn.const 0))
        (IsDiophantineOn.and
          (dio_eq ((polyK E (iC E 0)).mul ((hD.add (hN.pow 2)).pow 2)) ((IsPolyFn.const 2).mul hD))
          (dio_eq ((((IsPolyFn.const 1).sub (polyK E (iC E 0))).mul
              (((polyK E (iC E 1)).pow 4).sub ((polyK E (iC E 0)).pow 2))).mul
              (((polyK E (iC E 2)).pow 4).sub ((polyK E (iC E 0)).pow 2)))
            ((polyK E (iC E 3)).pow 2))))

theorem sqTest_iff (T : HeightTube K) (e : ℕ) (a : Fin 3 ⊕ Unit → Obj E) :
    SqTest e (fun j => (a (Sum.inl j)).1) T (a (Sum.inr ())).2.2.2 ↔
      ∃ c : Kap E → Obj E, Body T e (Sum.elim a c) := by
  constructor
  · rintro ⟨hne, U, hL, hU, htube, Y, Yinv, hproj, hinv, hDu, c, s, t, z, hc, hBB⟩
    refine ⟨Sum.elim (fun p => (U p.1 p.2, 0, 0, 0))
      (Sum.elim (fun p => (complement (fun j => (a (Sum.inl j)).1) (U p.1) p.2, 0, 0, 0))
        (Sum.elim (fun p => (0, 0, Y p.1 p.2, 0))
          (Sum.elim (fun p => (0, 0, Yinv p.1 p.2, 0))
            (fun l => (0, 0, 0, ![c, s, t, z] l))))), ?_⟩
    exact ⟨⟨hne, htube⟩, fun p => hL p.1 p.2, fun p => (sub_add_cancel _ _).symm,
      fun i => ⟨(hU i).1, (hU i).2.1⟩, fun i => ⟨(hU i).2.2.1, (hU i).2.2.2⟩,
      fun p => hproj p.1 p.2, fun p => hinv p.1 p.2, hDu, hc, hBB⟩
  · rintro ⟨c, ⟨hne, htube⟩, hL, hV, hU, hTr, hproj, hinv, hDu, hc, hBB⟩
    let P : Fin 3 → E.points := fun j => (a (Sum.inl j)).1
    let U : GI E → Fin 3 → E.points := fun i l => (c (Sum.inl (i, l))).1
    let V : GI E → Fin 3 → E.points := fun i l => (c (Sum.inr (Sum.inl (i, l)))).1
    have hVc : ∀ i, V i = complement P (U i) := fun i =>
      funext fun l => eq_sub_of_add_eq (hV (i, l)).symm
    have h1 : ∀ i, complement P (U i) 0 ≠ 0 := fun i => by
      rw [← hVc i]
      exact (hU i).2
    have h2 : ∀ i, conjugateTruncation e (complement P (U i) 0) ≠ 0 := fun i => by
      rw [← hVc i]
      exact (hTr i).2
    have h3 : ∀ i j, project ((c (Sum.inr (Sum.inr (Sum.inl (i, j))))).2.2.1) =
        groupInputs e (algebraMap K.carrier E.F (contact T (a (Sum.inr ())).2.2.2))
          (U i) (complement P (U i)) j := fun i j => by
      rw [← hVc i]
      exact hproj (i, j)
    exact ⟨hne, U, fun i l => hL (i, l), fun i => ⟨(hU i).1, h1 i, (hTr i).1, h2 i⟩, htube,
      fun i j => (c (Sum.inr (Sum.inr (Sum.inl (i, j))))).2.2.1,
      fun i j => (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))).2.2.1,
      h3, fun i j => hinv (i, j), hDu, _, _, _, _, hc, hBB⟩

/-- **The single-shift test is Diophantine over `K`**, as a relation between the three points
and the shift `ξ`. -/
theorem sqTest_dioph (T : HeightTube K) (e : ℕ) :
    (objCoding E b).Dioph (fun a : Fin 3 ⊕ Unit → Obj E =>
      SqTest e (fun j => (a (Sum.inl j)).1) T (a (Sum.inr ())).2.2.2) :=
  (Coding.Dioph.exists_ (body_dioph T e)).congr fun a => (sqTest_iff T e a).symm

end Test

/-! ## 4. The squaring relation `Sq` is Diophantine -/

section Squaring

open Sec6_MarkedSquaring

variable {K : TotallyRealField} {E : MarkedCarrier K} [CharZero E.F] [Module.Finite ℚ E.F]
  {ιb : Type*} [Fintype ιb] {b : Module.Basis ιb K.carrier E.F}

omit [Module.Finite ℚ E.F] in
theorem nsmul_diophK (b : Module.Basis ιb K.carrier E.F) (n : ℕ) :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => a 1 = n • a 0) := by
  induction n with
  | zero =>
    refine ((add_diophK E b).add_at (1 : Fin 2) 1 1).congr fun a => ?_
    rw [zero_nsmul]
    exact ⟨fun h => by simpa using h, fun h => by rw [h, add_zero]⟩
  | succ n ih =>
    refine (Coding.Dioph.exists_one (R := fun a t => t = n • a 0 ∧ a 1 = t + a 0)
      ((ih.pull2 (Rel := fun x y => y = n • x) (Sum.inl 0) (Sum.inr ())).and
        ((add_diophK E b).add_at (Sum.inr ()) (Sum.inl 0) (Sum.inl 1)))).congr fun a => ?_
    rw [succ_nsmul]
    exact ⟨fun ⟨t, ht, h⟩ => by rw [h, ht], fun h => ⟨_, rfl, h⟩⟩

variable (E)

/-- Witnesses of the flattened squaring relation: the base point, `[M₀]P_j`, the lifts `X_j`,
the shift `ξ`, and the shifted values `ξ + c_i(X_j)`. -/
abbrev Kap2 : Type :=
  Unit ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Unit ⊕ (Fin 2 × Fin (Module.finrank ℚ E.F)))))

abbrev SV : Type := Fin 2 ⊕ Kap2 E

abbrev jP0 : SV E := Sum.inr (Sum.inl ())
abbrev jM (j : Fin 2) : SV E := Sum.inr (Sum.inr (Sum.inl j))
abbrev jX (j : Fin 2) : SV E := Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
abbrev jξ : SV E := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
abbrev jS (q : Fin 2 × Fin (Module.finrank ℚ E.F)) : SV E :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))

/-- The variables fed to a single-shift test: `(P₀, P₁, P₂; shift)`. -/
def tau (s : SV E) : Fin 3 ⊕ Unit → SV E :=
  Sum.elim ![jP0 E, Sum.inl 0, Sum.inl 1] (fun _ => s)

variable {E}

/-- The flattened non-identity branch of `Sq`. -/
def SqBody (T : HeightTube K) (e M0 : ℕ) (P0 : E.points) (a : SV E → Obj E) : Prop :=
  (a (jP0 E)).1 = P0 ∧
  (∀ j : Fin 2, (∃ Q : E.points, (3 : ℕ) • Q = (a (Sum.inl j)).1) ∧ (a (Sum.inl j)).1 ≠ 0 ∧
    (a (jM E j)).1 = M0 • (a (Sum.inl j)).1) ∧
  (∀ j : Fin 2, project (a (jX E j)).2.2.1 = xCoord (a (jM E j)).1) ∧
  SqTest e (fun l => (a (tau E (jξ E) (Sum.inl l))).1) T (a (tau E (jξ E) (Sum.inr ()))).2.2.2 ∧
  ∀ q : Fin 2 × Fin (Module.finrank ℚ E.F),
    (a (jS E q)).2.2.2 = (a (jξ E)).2.2.2 + nonleadingCoefficient (a (jX E q.1)).2.2.1 q.2 ∧
    SqTest e (fun l => (a (tau E (jS E q) (Sum.inl l))).1) T
      (a (tau E (jS E q) (Sum.inr ()))).2.2.2

theorem sqBody_dioph (T : HeightTube K) (e M0 : ℕ) (P0 : E.points) :
    (objCoding E b).Dioph (SqBody T e M0 P0) := by
  unfold SqBody
  refine Coding.Dioph.and ?_ (Coding.Dioph.and ?_ (Coding.Dioph.and ?_ (Coding.Dioph.and ?_ ?_)))
  · exact lift ((const_diophK E b P0).pull1 (Rel := fun S => S = P0) (jP0 E))
  · exact dforall fun j =>
      (lift ((lambda_diophK E b).pull1
        (Rel := fun S => ∃ Q : E.points, (3 : ℕ) • Q = S) (Sum.inl j))).and
      ((lift ((ne_zero_diophK b).pull1 (Rel := fun S => S ≠ 0) (Sum.inl j))).and
        (lift ((nsmul_diophK b M0).pull2 (Rel := fun x y => y = M0 • x) (Sum.inl j) (jM E j))))
  · exact dforall fun j =>
      of_dec (P := fun X _ _ Ac _ => project (Ac (jX E j)) = X (jM E j))
        (dio_eqA (b := b)
          (isPolyA_linear b (project (K := K) (E := E)).toLinearMap (polyA E (jX E j)))
          (polyX E b (jM E j)))
  · exact (sqTest_dioph T e).pullback (tau E (jξ E))
  · exact dforall fun q =>
      (of_dec (P := fun _ _ _ Ac Kc =>
          Kc (jS E q) = Kc (jξ E) + nonleadingCoefficient (Ac (jX E q.1)) q.2)
        (dio_eq (polyK E (jS E q)) ((polyK E (jξ E)).add (by
          unfold nonleadingCoefficient characteristicPolynomial
          exact charpoly_coeff_polyFn (b := tb E) (polyA E (jX E q.1)) _)))).and
      ((sqTest_dioph T e).pullback (tau E (jS E q)))

theorem sq_iff (T : HeightTube K) (e M0 : ℕ) (P0 : E.points) (a : Fin 2 → Obj E) :
    Sq T e M0 P0 (a 0).1 (a 1).1 ↔
      ((a 0).1 = 0 ∧ (a 1).1 = 0) ∨ ∃ c : Kap2 E → Obj E, SqBody T e M0 P0 (Sum.elim a c) := by
  have hPs : ∀ j : Fin 2, (![(a 0).1, (a 1).1] : Fin 2 → E.points) j = (a j).1 := fun j => by
    fin_cases j <;> rfl
  have hP3 : ∀ (c : Kap2 E → Obj E) (s : SV E), (c (Sum.inl ())).1 = P0 →
      (fun l : Fin 3 => ((Sum.elim a c) (tau E s (Sum.inl l))).1) =
        ![P0, (a 0).1, (a 1).1] := fun c s h => by
    funext l
    fin_cases l
    · exact h
    · rfl
    · rfl
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨hL1, hL2, h1, h2, X, hX, ξ, hξ, hall⟩
    refine ⟨Sum.elim (fun _ => (P0, 0, 0, 0))
      (Sum.elim (fun j => (M0 • (a j).1, 0, 0, 0))
        (Sum.elim (fun j => (0, 0, X j, 0))
          (Sum.elim (fun _ => (0, 0, 0, ξ))
            (fun q => (0, 0, 0, ξ + nonleadingCoefficient (X q.1) q.2))))), rfl, fun j => ?_,
      fun j => ?_, ?_, fun q => ⟨rfl, ?_⟩⟩
    · fin_cases j
      · exact ⟨hL1, h1, rfl⟩
      · exact ⟨hL2, h2, rfl⟩
    · have := hX j
      rw [hPs j] at this
      exact this
    · rw [hP3 _ _ rfl]
      exact hξ
    · rw [hP3 _ _ rfl]
      exact hall q.1 q.2
  · rintro ⟨c, hP0, hj, hX, hξ, hall⟩
    rw [hP3 c _ hP0] at hξ
    refine ⟨(hj 0).1, (hj 1).1, (hj 0).2.1, (hj 1).2.1,
      fun j => (c (Sum.inr (Sum.inr (Sum.inl j)))).2.2.1, fun j => ?_,
      (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))).2.2.2, hξ, fun j i => ?_⟩
    · have hm : (c (Sum.inr (Sum.inl j))).1 = M0 • (a j).1 := (hj j).2.2
      rw [hPs j, ← hm]
      exact hX j
    · have h := (hall (j, i)).2
      rw [hP3 c _ hP0] at h
      have hs : (c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, i)))))).2.2.2 =
          (c (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))).2.2.2 +
            nonleadingCoefficient (c (Sum.inr (Sum.inr (Sum.inl j)))).2.2.1 i := (hall (j, i)).1
      rw [← hs]
      exact h

/-- **Field `dioph` of `TubeGateSquaringPremise`, unconditionally.** For every height tube `T`,
all parameters `e, M₀` and every base point `P₀`, the manuscript's squaring relation
`Sec6_MarkedSquaring.Sq T e M₀ P₀` is Diophantine over `K` in the coordinates `pointCodingK`. -/
theorem sq_diophK (b : Module.Basis ιb K.carrier E.F) (T : HeightTube K) (e M0 : ℕ)
    (P0 : E.points) :
    (pointCodingK E b).Dioph (fun a : Fin 2 → E.points => Sq T e M0 P0 (a 0) (a 1)) := by
  apply lower
  refine ((lift (((const_diophK E b 0).pull1 (Rel := fun S => S = 0) (0 : Fin 2)).and
    ((const_diophK E b 0).pull1 (Rel := fun S => S = 0) (1 : Fin 2)))).or
    (Coding.Dioph.exists_ (sqBody_dioph (b := b) T e M0 P0))).congr fun a => ?_
  exact (sq_iff T e M0 P0 a).symm

end Squaring

/-! ## 5. The tube/gate premise reduced to its arithmetic content

`TubeGateSquaringPremise` has three fields. Its `dioph` field is `sq_diophK`, for every choice
of `T, e, M₀`. So the premise is *equivalent* to its two arithmetic fields (`TubeGateArithmetic`),
and everything downstream (Theorem 6.2, the interpretation of `ℤ`, `Nat_K`) needs only the
semantic statement `SquaringOnLambda`: for some `T, e, M₀`, the relation `Sq T e M₀ P` is the
graph of `z ↦ z²` on `Λ`. -/

section Premise

open Sec6_MarkedSquaring Wave3_SquaringAndRecognition

variable {K : TotallyRealField} (E : MarkedCarrier K) [CharZero E.F] [Module.Finite ℚ E.F]
  {ιb : Type*} [Fintype ιb] (b : Module.Basis ιb K.carrier E.F)

/-- The arithmetic content of `TubeGateSquaringPremise`: its `sound` and `shift` fields. -/
def TubeGateArithmetic (P Q : E.points) : Prop :=
  ∃ (T : HeightTube K) (e M0 : ℕ),
    (∀ z w : EisensteinInt, z ≠ 0 → Sq T e M0 P (phi P Q z) (phi P Q w) → w = z ^ 2) ∧
      ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
        ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
          SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T (algebraMap ℚ K.carrier (ξ + a))

/-- The semantic content of Theorem 6.2: some `Sq T e M₀ P` is the graph of squaring on `Λ`. -/
def SquaringOnLambda (P Q : E.points) : Prop :=
  ∃ (T : HeightTube K) (e M0 : ℕ),
    ∀ z w : EisensteinInt, Sq T e M0 P (phi P Q z) (phi P Q w) ↔ w = z ^ 2

/-- The CM-coordinates clause of `ConcreteCMRankOne`: `Q = [ζ]P`, i.e. `[ζ]` acts on
`a • P + b • Q` by `(a, b) ↦ (-b, a - b)`. `CMBasis` forgets this clause. -/
def CMCompatible (P Q : E.points) : Prop :=
  ∀ a b : ℤ, E.CMCoordinates (a • P + b • Q) ((-b) • P + (a - b) • Q)

/-- **The premise from its arithmetic fields.** -/
theorem tubeGateSquaringPremise_of (P Q : E.points) (T : HeightTube K) (e M0 : ℕ)
    (hsound : ∀ z w : EisensteinInt, z ≠ 0 →
      Sq T e M0 P (phi P Q z) (phi P Q w) → w = z ^ 2)
    (hshift : ∀ z : EisensteinInt, z ≠ 0 → ∃ ξ : ℚ,
      ∀ a ∈ commonShiftOffsets E M0 (phi P Q z) (phi P Q (z ^ 2)),
        SqTest e ![P, phi P Q z, phi P Q (z ^ 2)] T (algebraMap ℚ K.carrier (ξ + a))) :
    TubeGateSquaringPremise E b P Q :=
  ⟨T, e, M0, sq_diophK b T e M0 P, hsound, hshift⟩

/-- **The premise is equivalent to its arithmetic fields**: the Diophantine field is free. -/
theorem tubeGateSquaringPremise_iff (P Q : E.points) :
    TubeGateSquaringPremise E b P Q ↔ TubeGateArithmetic E P Q :=
  ⟨fun ⟨T, e, M0, _, hs, hc⟩ => ⟨T, e, M0, hs, hc⟩,
    fun ⟨T, e, M0, hs, hc⟩ => tubeGateSquaringPremise_of E b P Q T e M0 hs hc⟩

/-- The arithmetic fields give the semantic statement (the identity branch, membership in `Λ`
and the passage from single tests to `Sq` are `theorem_6_2_marked`). -/
theorem squaringOnLambda_of_arithmetic {P Q : E.points} (hB : CMBasis E P Q)
    (h : TubeGateArithmetic E P Q) : SquaringOnLambda E P Q := by
  obtain ⟨T, e, M0, hs, hc⟩ := h
  have : Module.Finite K.carrier E.F := Module.Finite.of_restrictScalars_finite ℚ K.carrier E.F
  exact ⟨T, e, M0,
    (theorem_6_2_marked E (Module.finBasis K.carrier E.F) P Q hB T e M0
      (sq_diophK _ T e M0 P) hs hc).2⟩

/-- **Theorem 6.2 from the semantic statement alone.** -/
theorem isDiophSquaring_of_squaringOnLambda {P Q : E.points} (h : SquaringOnLambda E P Q) :
    ∃ (T : HeightTube K) (e M0 : ℕ), IsDiophSquaring E b P Q (Sq T e M0 P) := by
  obtain ⟨T, e, M0, h⟩ := h
  exact ⟨T, e, M0, sq_diophK b T e M0 P, h⟩

/-- `ConcreteCMRankOne` gives a basis that is CM-compatible, not only a `CMBasis`. -/
theorem exists_cmCompatibleBasis (hE : ConcreteCMRankOne E) :
    ∃ P Q : E.points, CMBasis E P Q ∧ CMCompatible E P Q := by
  obtain ⟨P, Q, hP, hinj, hΛ, hCM⟩ := hE
  exact ⟨P, Q, ⟨hP, hinj, hΛ⟩, hCM⟩

/-- **`theorem_6_2_bridge`, with the hypothesis only on CM-compatible bases and only the
semantic statement.** The Diophantine presentation is supplied by `sq_diophK`. -/
theorem theorem_6_2_bridge_cm (hE : ConcreteCMRankOne E)
    (hTG : ∀ P Q : E.points, CMBasis E P Q → CMCompatible E P Q → SquaringOnLambda E P Q) :
    ∃ P Q : E.points, CMBasis E P Q ∧ CMCompatible E P Q ∧ ∃ (T : HeightTube K) (e M0 : ℕ),
      IsDiophSquaring E b P Q (Sq T e M0 P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) := by
  obtain ⟨P, Q, hB, hCM⟩ := exists_cmCompatibleBasis E hE
  obtain ⟨T, e, M0, hSq⟩ := isDiophSquaring_of_squaringOnLambda E b (hTG P Q hB hCM)
  obtain ⟨-, -, hZ, hA, hM⟩ := interpretation_Z_diophK_of_basis E b P Q hB _ hSq
  exact ⟨P, Q, hB, hCM, T, e, M0, hSq, hZ, hA, hM⟩

/-- The same bridge from the arithmetic fields (`sound`, `shift`) on CM-compatible bases. -/
theorem theorem_6_2_bridge_arithmetic (hE : ConcreteCMRankOne E)
    (hTG : ∀ P Q : E.points, CMBasis E P Q → CMCompatible E P Q → TubeGateArithmetic E P Q) :
    ∃ P Q : E.points, CMBasis E P Q ∧ CMCompatible E P Q ∧ ∃ (T : HeightTube K) (e M0 : ℕ),
      IsDiophSquaring E b P Q (Sq T e M0 P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 1 → E.points => ∃ n : ℤ, a 0 = n • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m + n) • P) ∧
      (pointCodingK E b).Dioph (fun a : Fin 3 → E.points =>
        ∃ m n : ℤ, a 0 = m • P ∧ a 1 = n • P ∧ a 2 = (m * n) • P) :=
  theorem_6_2_bridge_cm E b hE fun P Q hB hCM =>
    squaringOnLambda_of_arithmetic E hB (hTG P Q hB hCM)

/-- **`ℤ` is Diophantine in `K`, with `tubeGate` replaced by `SquaringOnLambda`** on
CM-compatible bases. This is `Wave4_FinalAssembly.natIntegers_isDiophantine_master` with the
`tubeGate` field of `ResidualClassicalGlue` weakened to its semantic content. -/
theorem natIntegers_isDiophantine_of_squaringOnLambda [NumberField K.carrier]
    (hD : External.DPRM_REDiophantine) (hE : ConcreteCMRankOne E)
    (hTG : ∀ P Q : E.points, CMBasis E P Q → CMCompatible E P Q → SquaringOnLambda E P Q)
    (hR : ∀ P Q : E.points, CMBasis E P Q → CMCompatible E P Q → RecognitionPremise E b P) :
    IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = n) := by
  obtain ⟨P, Q, hB, hCM, T, e, M0, hSq, -⟩ := theorem_6_2_bridge_cm E b hE hTG
  exact theorem_7_1_natK E b hD P Q hB _ hSq (hR P Q hB hCM)

end Premise

#print axioms sq_diophK
#print axioms tubeGateSquaringPremise_of
#print axioms tubeGateSquaringPremise_iff
#print axioms squaringOnLambda_of_arithmetic
#print axioms isDiophSquaring_of_squaringOnLambda
#print axioms theorem_6_2_bridge_cm
#print axioms theorem_6_2_bridge_arithmetic
#print axioms natIntegers_isDiophantine_of_squaringOnLambda

end TotallyRealH10.Wave5_TubeGateElimination
