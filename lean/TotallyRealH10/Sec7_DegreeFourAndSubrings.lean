import TotallyRealH10.Sec7_IntegerCoefficients

set_option autoImplicit false

/-!
# Degree-at-most-4 reduction and subring-uniform Diophantine definitions of `ℤ`

This module formalizes (purely in Mathlib, with zero custom axioms and zero `sorry`)
two strengthenings of `Sec7_IntegerCoefficients`:

1. **Quadratic Tseitin/Skolem reduction and quartic collapse**
   (`exists_degree_le_four_native_definition`):
   Any multivariate polynomial `D ∈ ℤ[X, Y₁, …, Yᵣ]` defining `ℤ` in an ordered field `K`
   (in particular any number field with a real embedding, or any totally real field)
   can be replaced by a single polynomial `D₄ ∈ ℤ[X, Z₁, …, Zₛ]` of total degree at most `4`
   defining `ℤ` in `K`.

2. **Bhargava–Burungale Proposition 4.3 (subring uniformity)**
   (`exists_degree_le_four_all_unital_subrings`):
   For any number field `K` admitting a real embedding `f : K →+* ℝ`, if `ℤ` is Diophantine
   in `K` (or defined by a native integer polynomial `D`), then there exist `s > 0` and a
   single polynomial `D₄ ∈ ℤ[X, W₁, …, Wₛ]` of total degree at most `4` such that:
   * for every `n : ℤ`, there exist **integer** witnesses `w : Fin s → ℤ` with
     `D₄(n, w) = 0`; and
   * for **every** unital subring `R : Subring K` and every `x : R`,
     `(∃ n : ℤ, x = n) ↔ ∃ w : Fin s → R, D₄(x, w) = 0`.
-/

namespace TotallyRealH10.Sec7_DegreeFourAndSubrings

open MvPolynomial

/-! ### 1. Degree bounds and sum-of-squares helpers -/

private lemma totalDegree_X_le {σ R : Type*} [CommSemiring R] [Nontrivial R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

private lemma totalDegree_sq_le {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p ^ 2).totalDegree ≤ 2 * p.totalDegree := by
  rw [sq, two_mul]
  exact MvPolynomial.totalDegree_mul p p

private lemma totalDegree_sum_sq_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) {d : ℕ} (hd : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i ^ 2).totalDegree ≤ 2 * d := by
  refine le_trans (MvPolynomial.totalDegree_finsetSum s _) ?_
  rw [Finset.sup_le_iff]
  intro i hi
  exact le_trans (totalDegree_sq_le (f i)) (Nat.mul_le_mul_left 2 (hd i hi))

private lemma eval₂_sum_sq_eq_zero_iff
    {σ ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (v : σ → K) :
    (∑ i ∈ s, f i ^ 2).eval₂ (Int.castRingHom K) v = 0 ↔
      ∀ i ∈ s, (f i).eval₂ (Int.castRingHom K) v = 0 := by
  rw [MvPolynomial.eval₂_sum]
  have h : ∀ i, (f i ^ 2).eval₂ (Int.castRingHom K) v =
      ((f i).eval₂ (Int.castRingHom K) v) ^ 2 := fun i => by
    rw [MvPolynomial.eval₂_pow]
  simp_rw [h]
  exact Finset.sum_sq_eq_zero_iff (s := s) (f := fun i => (f i).eval₂ (Int.castRingHom K) v)

private lemma totalDegree_eval₂_C_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) :
    (p.eval₂ (MvPolynomial.C.comp φ) f).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hterm :
      (C (φ (p.coeff e)) * ∏ i ∈ e.support, f i ^ e i).totalDegree ≤ e.sum (fun _ k => k) := by
    calc
      (C (φ (p.coeff e)) * ∏ i ∈ e.support, f i ^ e i).totalDegree
          ≤ (C (φ (p.coeff e))).totalDegree + (∏ i ∈ e.support, f i ^ e i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = (∏ i ∈ e.support, f i ^ e i).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ ∑ i ∈ e.support, (f i ^ e i).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ e.support, e i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow (f i) (e i)
      _ ≤ ∑ i ∈ e.support, e i * 1 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hf i)
      _ = e.sum (fun _ k => k) := by
        simp [Finsupp.sum]
  exact le_trans hterm (MvPolynomial.le_totalDegree he)

private lemma map_intCast_eval₂ {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial σ ℤ) (v : σ → R) :
    φ (p.eval₂ (Int.castRingHom R) v) = p.eval₂ (Int.castRingHom S) (fun i => φ (v i)) := by
  have hcomp : φ.comp (Int.castRingHom R) = Int.castRingHom S := RingHom.ext_int _ _
  simpa [hcomp] using MvPolynomial.hom_eval₂ p (Int.castRingHom R) φ v

/-! ### 2. Tseitin / Skolem reduction to quadratic equations -/

/-- Any integer polynomial `P` can be computed by a linear output expression `out`
(`out.totalDegree ≤ 1`) subject to a finite list of quadratic equations (`totalDegree ≤ 2`)
in fresh auxiliary variables. The evaluation semantics hold uniformly in every commutative ring. -/
private theorem exists_quadratic_witness_circuit.{u} {σ : Type*} (P : MvPolynomial σ ℤ) :
    ∃ (m : ℕ) (out : MvPolynomial (σ ⊕ Fin m) ℤ) (eqs : List (MvPolynomial (σ ⊕ Fin m) ℤ)),
      out.totalDegree ≤ 1 ∧
      (∀ q ∈ eqs, q.totalDegree ≤ 2) ∧
      (∀ {A : Type u} [CommRing A] (v : σ → A),
        ∃ z : Fin m → A,
          (∀ q ∈ eqs, q.eval₂ (Int.castRingHom A) (Sum.elim v z) = 0) ∧
          out.eval₂ (Int.castRingHom A) (Sum.elim v z) = P.eval₂ (Int.castRingHom A) v) ∧
      (∀ {A : Type u} [CommRing A] (v : σ → A) (z : Fin m → A),
        (∀ q ∈ eqs, q.eval₂ (Int.castRingHom A) (Sum.elim v z) = 0) →
          out.eval₂ (Int.castRingHom A) (Sum.elim v z) = P.eval₂ (Int.castRingHom A) v) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, C c, [], ?_, by simp, ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
    · intro A _ v
      refine ⟨Fin.elim0, by simp, ?_⟩
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    · intro A _ v z _
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
  | add p q ihp ihq =>
    obtain ⟨m₁, out₁, eqs₁, hdeg₁, heqs₁, hcomp₁, hsound₁⟩ := ihp
    obtain ⟨m₂, out₂, eqs₂, hdeg₂, heqs₂, hcomp₂, hsound₂⟩ := ihq
    let emb₁ : σ ⊕ Fin m₁ → σ ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.castAdd m₂)
    let emb₂ : σ ⊕ Fin m₂ → σ ⊕ Fin (m₁ + m₂) := Sum.map id (Fin.natAdd m₁)
    refine ⟨m₁ + m₂, rename emb₁ out₁ + rename emb₂ out₂,
      eqs₁.map (rename emb₁) ++ eqs₂.map (rename emb₂), ?_, ?_, ?_, ?_⟩
    · exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_rename_le emb₁ out₁) hdeg₁)
        (le_trans (MvPolynomial.totalDegree_rename_le emb₂ out₂) hdeg₂))
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_map.mp hr with ⟨r₁, hr₁, rfl⟩
        exact le_trans (MvPolynomial.totalDegree_rename_le emb₁ r₁) (heqs₁ r₁ hr₁)
      · rcases List.mem_map.mp hr with ⟨r₂, hr₂, rfl⟩
        exact le_trans (MvPolynomial.totalDegree_rename_le emb₂ r₂) (heqs₂ r₂ hr₂)
    · intro A _ v
      obtain ⟨z₁, hz₁, ho₁⟩ := hcomp₁ v
      obtain ⟨z₂, hz₂, ho₂⟩ := hcomp₂ v
      refine ⟨Fin.append z₁ z₂, ?_, ?_⟩
      · have h1 : Sum.elim v (Fin.append z₁ z₂) ∘ emb₁ = Sum.elim v z₁ := by
          funext x; cases x with
          | inl s => rfl
          | inr i => simp [emb₁, Fin.append_left]
        have h2 : Sum.elim v (Fin.append z₁ z₂) ∘ emb₂ = Sum.elim v z₂ := by
          funext x; cases x with
          | inl s => rfl
          | inr i => simp [emb₂, Fin.append_right]
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_map.mp hr with ⟨r₁, hr₁, rfl⟩
          rw [MvPolynomial.eval₂_rename, h1]
          exact hz₁ r₁ hr₁
        · rcases List.mem_map.mp hr with ⟨r₂, hr₂, rfl⟩
          rw [MvPolynomial.eval₂_rename, h2]
          exact hz₂ r₂ hr₂
      · have h1 : Sum.elim v (Fin.append z₁ z₂) ∘ emb₁ = Sum.elim v z₁ := by
          funext x; cases x with
          | inl s => rfl
          | inr i => simp [emb₁, Fin.append_left]
        have h2 : Sum.elim v (Fin.append z₁ z₂) ∘ emb₂ = Sum.elim v z₂ := by
          funext x; cases x with
          | inl s => rfl
          | inr i => simp [emb₂, Fin.append_right]
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename,
          h1, h2, ho₁, ho₂, MvPolynomial.eval₂_add]
    · intro A _ v z hz
      have h1 : Sum.elim v z ∘ emb₁ = Sum.elim v (z ∘ Fin.castAdd m₂) := by
        funext x; cases x <;> rfl
      have h2 : Sum.elim v z ∘ emb₂ = Sum.elim v (z ∘ Fin.natAdd m₁) := by
        funext x; cases x <;> rfl
      have hz₁ : ∀ r₁ ∈ eqs₁, r₁.eval₂ (Int.castRingHom A) (Sum.elim v (z ∘ Fin.castAdd m₂)) = 0 := by
        intro r₁ hr₁
        have := hz (rename emb₁ r₁) (List.mem_append_left _ (List.mem_map_of_mem hr₁))
        rwa [MvPolynomial.eval₂_rename, h1] at this
      have hz₂ : ∀ r₂ ∈ eqs₂, r₂.eval₂ (Int.castRingHom A) (Sum.elim v (z ∘ Fin.natAdd m₁)) = 0 := by
        intro r₂ hr₂
        have := hz (rename emb₂ r₂) (List.mem_append_right _ (List.mem_map_of_mem hr₂))
        rwa [MvPolynomial.eval₂_rename, h2] at this
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename,
        h1, h2, hsound₁ v _ hz₁, hsound₂ v _ hz₂, MvPolynomial.eval₂_add]
  | mul_X p i ihp =>
    obtain ⟨m₁, out₁, eqs₁, hdeg₁, heqs₁, hcomp₁, hsound₁⟩ := ihp
    let emb : σ ⊕ Fin m₁ → σ ⊕ Fin (m₁ + 1) := Sum.map id Fin.succ
    let newEq : MvPolynomial (σ ⊕ Fin (m₁ + 1)) ℤ :=
      X (Sum.inr 0) - rename emb out₁ * X (Sum.inl i)
    refine ⟨m₁ + 1, X (Sum.inr 0), newEq :: eqs₁.map (rename emb), ?_, ?_, ?_, ?_⟩
    · exact totalDegree_X_le _
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · exact le_trans (totalDegree_X_le _) (by decide)
        · calc
            (rename emb out₁ * X (Sum.inl i)).totalDegree
                ≤ (rename emb out₁).totalDegree + (X (Sum.inl i) : MvPolynomial _ ℤ).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
            _ ≤ 1 + 1 := Nat.add_le_add
              (le_trans (MvPolynomial.totalDegree_rename_le emb out₁) hdeg₁)
              (totalDegree_X_le _)
            _ = 2 := rfl
      · rcases List.mem_map.mp hr with ⟨r₁, hr₁, rfl⟩
        exact le_trans (MvPolynomial.totalDegree_rename_le emb r₁) (heqs₁ r₁ hr₁)
    · intro A _ v
      obtain ⟨z₁, hz₁, ho₁⟩ := hcomp₁ v
      let z : Fin (m₁ + 1) → A := Fin.cons (p.eval₂ (Int.castRingHom A) v * v i) z₁
      have he : Sum.elim v z ∘ emb = Sum.elim v z₁ := by
        funext x; cases x with
        | inl s => rfl
        | inr j => simp [emb, z]
      refine ⟨z, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simp only [newEq, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
            MvPolynomial.eval₂_rename, he, ho₁, Sum.elim_inr, Sum.elim_inl, z, Fin.cons_zero,
            sub_self]
        · rcases List.mem_map.mp hr with ⟨r₁, hr₁, rfl⟩
          rw [MvPolynomial.eval₂_rename, he]
          exact hz₁ r₁ hr₁
      · simp [z, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    · intro A _ v z hz
      have he : Sum.elim v z ∘ emb = Sum.elim v (z ∘ Fin.succ) := by
        funext x; cases x <;> rfl
      have hz₁ : ∀ r₁ ∈ eqs₁, r₁.eval₂ (Int.castRingHom A) (Sum.elim v (z ∘ Fin.succ)) = 0 := by
        intro r₁ hr₁
        have := hz (rename emb r₁) (List.mem_cons_of_mem _ (List.mem_map_of_mem hr₁))
        rwa [MvPolynomial.eval₂_rename, he] at this
      have hnew := hz newEq (List.mem_cons_self ..)
      simp only [newEq, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_rename, he, hsound₁ v _ hz₁, Sum.elim_inr, Sum.elim_inl] at hnew
      have hz0 : z 0 = p.eval₂ (Int.castRingHom A) v * v i := sub_eq_zero.mp hnew
      simp [hz0, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

/-- Reduce a single integer polynomial `D(X, Y₁, …, Yᵣ)` to a finite system of quadratic
integer polynomials `qs : Fin k → MvPolynomial (Fin (m + 1)) ℤ` (`totalDegree ≤ 2`) with
equivalent existential solvability in any commutative ring `A`. -/
theorem exists_quadratic_system_of_poly.{u} {r : ℕ} (D : MvPolynomial (Fin (r + 1)) ℤ) :
    ∃ (m k : ℕ) (qs : Fin k → MvPolynomial (Fin (m + 1)) ℤ),
      (∀ i : Fin k, (qs i).totalDegree ≤ 2) ∧
      ∀ {A : Type u} [CommRing A] (x : A),
        (∃ w : Fin r → A, D.eval₂ (Int.castRingHom A) (Fin.cons x w) = 0) ↔
          ∃ y : Fin m → A, ∀ i : Fin k, (qs i).eval₂ (Int.castRingHom A) (Fin.cons x y) = 0 := by
  obtain ⟨mAux, out, eqs, houtDeg, heqsDeg, hcomp, hsound⟩ :=
    exists_quadratic_witness_circuit.{u} D
  let idx : Fin (r + 1) ⊕ Fin mAux → Fin (r + mAux + 1) :=
    Sum.elim (Fin.cases 0 (fun j => (Fin.castAdd mAux j).succ)) (fun t => (Fin.natAdd r t).succ)
  let allEqs : List (MvPolynomial (Fin (r + mAux + 1)) ℤ) :=
    (out :: eqs).map (rename idx)
  refine ⟨r + mAux, allEqs.length, allEqs.get, ?_, ?_⟩
  · intro i
    have hmem : allEqs.get i ∈ allEqs := List.get_mem allEqs i
    rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
    rw [← hqeq]
    refine le_trans (MvPolynomial.totalDegree_rename_le idx q) ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_trans houtDeg (by decide)
    · exact heqsDeg q hq
  · intro A _ x
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨z, hz, hout⟩ := hcomp (Fin.cons x w)
      refine ⟨Fin.append w z, ?_⟩
      have hidx : Fin.cons x (Fin.append w z) ∘ idx = Sum.elim (Fin.cons x w) z := by
        funext a
        cases a with
        | inl i =>
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [idx]
          · simp [idx, Fin.append_left]
        | inr t => simp [idx, Fin.append_right]
      intro i
      have hmem : allEqs.get i ∈ allEqs := List.get_mem allEqs i
      rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
      rw [← hqeq, MvPolynomial.eval₂_rename, hidx]
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hout, hw]
      · exact hz q hq
    · rintro ⟨y, hy⟩
      let w : Fin r → A := y ∘ Fin.castAdd mAux
      let z : Fin mAux → A := y ∘ Fin.natAdd r
      have hidx : Fin.cons x y ∘ idx = Sum.elim (Fin.cons x w) z := by
        funext a
        cases a with
        | inl i =>
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [idx]
          · simp [idx, w]
        | inr t => simp [idx, z]
      have hall : ∀ q ∈ out :: eqs, q.eval₂ (Int.castRingHom A) (Sum.elim (Fin.cons x w) z) = 0 := by
        intro q hq
        have hmem : rename idx q ∈ allEqs := List.mem_map_of_mem hq
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
        have := hy i
        rw [hi, MvPolynomial.eval₂_rename, hidx] at this
        exact this
      refine ⟨w, ?_⟩
      have hout0 := hall out (List.mem_cons_self ..)
      have heqs0 : ∀ q ∈ eqs, q.eval₂ (Int.castRingHom A) (Sum.elim (Fin.cons x w) z) = 0 :=
        fun q hq => hall q (List.mem_cons_of_mem _ hq)
      rw [← hsound (Fin.cons x w) z heqs0, hout0]

/-- **Theorem 1 (Degree-`≤ 4` reduction for any ordered field):**
From any integer polynomial `D` defining `ℤ` in an ordered field `K`, there exists a
single integer polynomial `D₄` of total degree at most `4` defining `ℤ` in `K`. -/
theorem exists_degree_le_four_native_definition
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : ℕ} {D : MvPolynomial (Fin (r + 1)) ℤ}
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) :
    ∃ (s : ℕ) (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 := by
  obtain ⟨m, k, qs, hdeg, hsys⟩ := exists_quadratic_system_of_poly D
  refine ⟨m, ∑ i : Fin k, qs i ^ 2, ?_, ?_⟩
  · exact totalDegree_sum_sq_le Finset.univ qs (fun i _ => hdeg i)
  · intro x
    rw [hD x, hsys x]
    refine exists_congr fun y => ?_
    rw [eval₂_sum_sq_eq_zero_iff]
    simp

/-- Degree-`≤ 4` reduction for any field `K` admitting a real embedding `f : K →+* ℝ`. -/
theorem exists_degree_le_four_native_definition_of_real_embedding
    {K : Type*} [Field K] (f : K →+* ℝ)
    {r : ℕ} {D : MvPolynomial (Fin (r + 1)) ℤ}
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) :
    ∃ (s : ℕ) (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D4 := by
  let _ : LinearOrder K := LinearOrder.lift' f f.injective
  let _ : IsStrictOrderedRing K := Function.Injective.isStrictOrderedRing
    f f.map_zero f.map_one f.map_add f.map_mul (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  exact exists_degree_le_four_native_definition hD

/-! ### 3. Basis expansion of a quadratic system over a number field -/

private noncomputable def coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (t : Fin d) (P : MvPolynomial σ K) :
    MvPolynomial σ ℚ :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (B.repr (P.coeff e) t)

private lemma coeff_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (t : Fin d) (P : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (coordPoly B t P).coeff e = B.repr (P.coeff e) t := by
  classical
  rw [coordPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ P.support
  · simp [he]
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero, Finsupp.zero_apply]
    simp [he]

private lemma totalDegree_coordPoly_le {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (t : Fin d) (P : MvPolynomial σ K) :
    (coordPoly B t P).totalDegree ≤ P.totalDegree := by
  classical
  rw [coordPoly]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro e he
  exact le_trans (MvPolynomial.totalDegree_monomial_le e _) (MvPolynomial.le_totalDegree he)

private lemma eq_sum_C_mul_map_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (P : MvPolynomial σ K) :
    P = ∑ t : Fin d, C (B t) * MvPolynomial.map (algebraMap ℚ K) (coordPoly B t P) := by
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_coordPoly]
  conv_lhs => rw [← B.sum_repr (P.coeff e)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Algebra.smul_def, mul_comm]

private lemma eval_eq_sum_coordPoly {σ K : Type*} [Field K] [CharZero K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (P : MvPolynomial σ K) (v : σ → K) :
    P.eval v = ∑ t : Fin d, B t * (coordPoly B t P).eval₂ (algebraMap ℚ K) v := by
  conv_lhs => rw [eq_sum_C_mul_map_coordPoly B P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]

private lemma clear_rational_coefficients_degree {σ : Type*} (p : MvPolynomial σ ℚ) :
    ∃ (D : MvPolynomial σ ℤ) (b : ℤ), b ≠ 0 ∧
      D.totalDegree ≤ p.totalDegree ∧
      MvPolynomial.map (Int.castRingHom ℚ) D = C (b : ℚ) * p := by
  obtain ⟨D, b, hb, hD⟩ := Sec7_IntegerCoefficients.clear_rational_coefficients p
  refine ⟨D, b, hb, ?_, hD⟩
  have hsup : D.support = (MvPolynomial.map (Int.castRingHom ℚ) D).support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, eq_intCast, ne_eq,
      Int.cast_eq_zero]
  have hdegEq : D.totalDegree = (MvPolynomial.map (Int.castRingHom ℚ) D).totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [hsup]
  rw [hdegEq, hD]
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])

/-- Expand a quadratic integer system defining `ℤ` in a number field `K` in a `ℚ`-basis of `K`,
producing a quadratic integer system with rational witnesses for every `n : ℤ` and soundness
over `K`. -/
private theorem exists_quadratic_rational_witness_system
    {K : Type*} [Field K] [NumberField K]
    {m k : ℕ} (qs : Fin k → MvPolynomial (Fin (m + 1)) ℤ)
    (hdeg : ∀ i : Fin k, (qs i).totalDegree ≤ 2)
    (hdef : ∀ x : K, (∃ n : ℤ, x = (n : K)) ↔
      ∃ y : Fin m → K, ∀ i : Fin k, (qs i).eval₂ (Int.castRingHom K) (Fin.cons x y) = 0) :
    ∃ (N k' : ℕ) (hs : Fin k' → MvPolynomial (Fin (N + 1)) ℤ),
      (∀ ℓ : Fin k', (hs ℓ).totalDegree ≤ 2) ∧
      (∀ n : ℤ, ∃ u : Fin N → ℚ,
        ∀ ℓ : Fin k', (hs ℓ).eval₂ (Int.castRingHom ℚ) (Fin.cons (n : ℚ) u) = 0) ∧
      (∀ (x : K) (u : Fin N → K),
        (∀ ℓ : Fin k', (hs ℓ).eval₂ (Int.castRingHom K) (Fin.cons x u) = 0) →
          ∃ n : ℤ, x = (n : K)) := by
  classical
  let d := Module.finrank ℚ K
  let B : Module.Basis (Fin d) ℚ K := Module.finBasis ℚ K
  let N := m * d
  let basisSubst : Fin (m + 1) → MvPolynomial (Fin (N + 1)) K :=
    Fin.cases (X 0) (fun j => ∑ r : Fin d, C (B r) * X (finProdFinEquiv (j, r)).succ)
  have hsubstDeg : ∀ i : Fin (m + 1), (basisSubst i).totalDegree ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact totalDegree_X_le _
    · dsimp only [basisSubst, Fin.cases_succ]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro r _
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact totalDegree_X_le _)
  let expanded : Fin k → MvPolynomial (Fin (N + 1)) K :=
    fun i => (qs i).eval₂ (C.comp (Int.castRingHom K)) basisSubst
  have hexpDeg : ∀ i : Fin k, (expanded i).totalDegree ≤ 2 := fun i =>
    le_trans (totalDegree_eval₂_C_le (Int.castRingHom K) basisSubst hsubstDeg (qs i)) (hdeg i)
  have hexpEval : ∀ (i : Fin k) (x : K) (u : Fin N → K),
      (expanded i).eval (Fin.cons x u) =
        (qs i).eval₂ (Int.castRingHom K)
          (Fin.cons x (fun j => ∑ r : Fin d, B r * u (finProdFinEquiv (j, r)))) := by
    intro i x u
    dsimp only [expanded]
    rw [MvPolynomial.hom_eval₂ (qs i) (C.comp (Int.castRingHom K))
      (MvPolynomial.eval (Fin.cons x u)) basisSubst]
    have hring : (MvPolynomial.eval (Fin.cons x u)).comp (C.comp (Int.castRingHom K)) =
        Int.castRingHom K := RingHom.ext_int _ _
    rw [hring]
    congr 1
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [basisSubst]
    · simp [basisSubst, map_sum, map_mul]
  have hclear : ∀ p : Fin k × Fin d,
      ∃ (H : MvPolynomial (Fin (N + 1)) ℤ) (b : ℤ), b ≠ 0 ∧
        H.totalDegree ≤ 2 ∧
        MvPolynomial.map (Int.castRingHom ℚ) H = C (b : ℚ) * coordPoly B p.2 (expanded p.1) := by
    intro p
    obtain ⟨H, b, hb, hHdeg, hHeq⟩ :=
      clear_rational_coefficients_degree (coordPoly B p.2 (expanded p.1))
    exact ⟨H, b, hb, le_trans hHdeg (le_trans (totalDegree_coordPoly_le B p.2 _) (hexpDeg p.1)),
      hHeq⟩
  choose H b hb hHdeg hHeq using hclear
  let idxE : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  refine ⟨N, k * d, fun ℓ => H (idxE.symm ℓ), ?_, ?_, ?_⟩
  · intro ℓ
    exact hHdeg (idxE.symm ℓ)
  · intro n
    obtain ⟨y, hy⟩ := (hdef (n : K)).mp ⟨n, rfl⟩
    let u : Fin N → ℚ := fun a => B.repr (y (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2
    refine ⟨u, ?_⟩
    intro ℓ
    set p := idxE.symm ℓ
    let nuQ : Fin (N + 1) → ℚ := Fin.cons (n : ℚ) u
    have hcoord0 : ∀ t : Fin d,
        (coordPoly B t (expanded p.1)).eval nuQ = 0 := by
      have hy_repr : ∀ j : Fin m,
          ∑ r : Fin d, B r * algebraMap ℚ K (u (finProdFinEquiv (j, r))) = y j := by
        intro j
        have hsum : ∑ r : Fin d, (B.repr (y j) r) • B r = y j := B.sum_repr (y j)
        rw [← hsum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [u, Equiv.symm_apply_apply, Algebra.smul_def, mul_comm]
      have hexp0 : (expanded p.1).eval (fun a => algebraMap ℚ K (nuQ a)) = 0 := by
        have hcons : (fun a => algebraMap ℚ K (nuQ a)) =
            Fin.cons (n : K) (fun a => algebraMap ℚ K (u a)) := by
          funext a
          refine Fin.cases ?_ (fun j => ?_) a <;> simp [nuQ]
        rw [hcons, hexpEval]
        simp_rw [hy_repr]
        exact hy p.1
      rw [eval_eq_sum_coordPoly B] at hexp0
      have hlin : ∑ t : Fin d,
          ((coordPoly B t (expanded p.1)).eval nuQ) • B t = 0 := by
        rw [← hexp0]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Algebra.smul_def, mul_comm]
        congr 1
        exact MvPolynomial.hom_eval₂ (coordPoly B t (expanded p.1))
          (RingHom.id ℚ) (algebraMap ℚ K) nuQ
      exact Fintype.linearIndependent_iff.mp B.linearIndependent _ hlin
    have hq := congrArg (MvPolynomial.eval nuQ) (hHeq p)
    rw [MvPolynomial.eval_map, map_mul, MvPolynomial.eval_C, hcoord0 p.2, mul_zero] at hq
    exact hq
  · intro x u hu
    refine (hdef x).mpr ⟨fun j => ∑ r : Fin d, B r * u (finProdFinEquiv (j, r)), ?_⟩
    intro i
    rw [← hexpEval i x u, eval_eq_sum_coordPoly B]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hℓ := hu (idxE (i, t))
    simp only [Equiv.symm_apply_apply] at hℓ
    have hK := congrArg (MvPolynomial.eval₂ (algebraMap ℚ K) (Fin.cons x u)) (hHeq (i, t))
    have hcast : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
      RingHom.ext_int _ _
    rw [MvPolynomial.eval₂_map, hcast, hℓ, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at hK
    have hbK : algebraMap ℚ K (b (i, t) : ℚ) ≠ 0 := by
      have hbq : (b (i, t) : ℚ) ≠ 0 := by exact_mod_cast hb (i, t)
      exact (map_ne_zero (algebraMap ℚ K)).mpr hbq
    have hzero : (coordPoly B t (expanded i)).eval₂ (algebraMap ℚ K) (Fin.cons x u) = 0 :=
      (mul_eq_zero.mp hK.symm).resolve_left hbK
    rw [hzero, mul_zero]

/-! ### 4. Degree-2 homogenization and Lagrange four-square denominator clearing -/

private abbrev HomWitness (N : ℕ) := Fin (N + 1) ⊕ Unit ⊕ Fin 4

private def varX {N : ℕ} : Option (HomWitness N) := none
private def varA {N : ℕ} (i : Fin (N + 1)) : Option (HomWitness N) := some (Sum.inl i)
private def varQ {N : ℕ} : Option (HomWitness N) := some (Sum.inr (Sum.inl ()))
private def varT {N : ℕ} (k : Fin 4) : Option (HomWitness N) := some (Sum.inr (Sum.inr k))

/-- Degree-2 homogenization of a polynomial `h ∈ ℤ[X₀, …, X_N]` of total degree `≤ 2`,
placing the homogeneous variables at `varA i` and the homogenizing variable at `varQ`. -/
private noncomputable def hom2 {N : ℕ} (h : MvPolynomial (Fin (N + 1)) ℤ) :
    MvPolynomial (Option (HomWitness N)) ℤ :=
  ∑ e ∈ h.support,
    MvPolynomial.monomial
      (Finsupp.mapDomain varA e + Finsupp.single varQ (2 - e.sum (fun _ k => k)))
      (h.coeff e)

private lemma totalDegree_hom2_le {N : ℕ} (h : MvPolynomial (Fin (N + 1)) ℤ)
    (hdeg : h.totalDegree ≤ 2) : (hom2 h).totalDegree ≤ 2 := by
  classical
  unfold hom2
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hed : e.sum (fun _ k => k) ≤ 2 := le_trans (MvPolynomial.le_totalDegree he) hdeg
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl]
  dsimp only [id]
  omega

private lemma eval₂_hom2_scale {N : ℕ} {R : Type*} [CommRing R]
    (h : MvPolynomial (Fin (N + 1)) ℤ) (hdeg : h.totalDegree ≤ 2)
    (x : R) (u : Fin (N + 1) → R) (q : R) (t : Fin 4 → R) :
    (hom2 h).eval₂ (Int.castRingHom R)
        (Option.elim' x (Sum.elim (fun i => q * u i) (Sum.elim (fun _ => q) t))) =
      q ^ 2 * h.eval₂ (Int.castRingHom R) u := by
  classical
  let val : Option (HomWitness N) → R :=
    Option.elim' x (Sum.elim (fun i => q * u i) (Sum.elim (fun _ => q) t))
  change (hom2 h).eval₂ (Int.castRingHom R) val = q ^ 2 * h.eval₂ (Int.castRingHom R) u
  rw [hom2, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e.sum (fun _ k => k) ≤ 2 := le_trans (MvPolynomial.le_totalDegree he) hdeg
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_single_index (h := fun a m => val a ^ m) (pow_zero _)]
  have hvalA : ∀ i, val (varA i) = q * u i := fun _ => rfl
  have hvalQ : val varQ = q := rfl
  simp only [hvalA, hvalQ, mul_pow]
  rw [Finsupp.prod_mul]
  have hqpow : e.prod (fun _ k => q ^ k) = q ^ (e.sum fun _ k => k) := by
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hqpow]
  have hq2 : q ^ (e.sum fun _ k => k) * q ^ (2 - e.sum fun _ k => k) = q ^ 2 := by
    rw [← pow_add, Nat.add_sub_of_le hed]
  have hprod : e.prod (fun i k => u i ^ k) = ∏ i ∈ e.support, u i ^ e i := rfl
  rw [hprod]
  calc
    (Int.castRingHom R) (h.coeff e) *
        (((q ^ (e.sum fun _ k => k)) * ∏ i ∈ e.support, u i ^ e i) * q ^ (2 - e.sum fun _ k => k))
        = (q ^ (e.sum fun _ k => k) * q ^ (2 - e.sum fun _ k => k)) *
            ((Int.castRingHom R) (h.coeff e) * ∏ i ∈ e.support, u i ^ e i) := by ring
    _ = q ^ 2 * ((Int.castRingHom R) (h.coeff e) * ∏ i ∈ e.support, u i ^ e i) := by rw [hq2]

private def optionFinEquiv {ι : Type*} {s : ℕ} (eW : ι ≃ Fin s) :
    Option ι ≃ Fin (s + 1) where
  toFun := Option.elim' 0 (fun w => (eW w).succ)
  invFun := Fin.cases none (fun i => some (eW.symm i))
  left_inv v := by cases v <;> simp
  right_inv i := Fin.cases (by simp) (fun j => by simp) i

private lemma eval₂_rename_optionFinEquiv {ι : Type*} {s : ℕ} (eW : ι ≃ Fin s)
    (P : MvPolynomial (Option ι) ℤ) {A : Type*} [CommRing A] (x : A) (w : Fin s → A) :
    (MvPolynomial.rename (optionFinEquiv eW) P).eval₂ (Int.castRingHom A) (Fin.cons x w) =
      P.eval₂ (Int.castRingHom A) (Option.elim' x (w ∘ eW)) := by
  rw [MvPolynomial.eval₂_rename]
  congr 1
  funext v
  cases v <;> simp [optionFinEquiv]

/-- Core subring-uniformity construction from a native integer polynomial definition over a
number field `K` with a real embedding `f : K →+* ℝ`. -/
theorem exists_degree_le_four_all_unital_subrings_of_native
    {K : Type*} [Field K] [NumberField K] (f : K →+* ℝ)
    {r : ℕ} {D : MvPolynomial (Fin (r + 1)) ℤ}
    (hD : Sec7_IntegerReduction.DefinesNativeIntegers (K := K) D) :
    ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) := by
  classical
  let _ : LinearOrder K := LinearOrder.lift' f f.injective
  let _ : IsStrictOrderedRing K := Function.Injective.isStrictOrderedRing
    f f.map_zero f.map_one f.map_add f.map_mul (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  obtain ⟨m, k, qs, hqdeg, hqsys⟩ := exists_quadratic_system_of_poly D
  have hqdef : ∀ x : K, (∃ n : ℤ, x = (n : K)) ↔
      ∃ y : Fin m → K, ∀ i : Fin k, (qs i).eval₂ (Int.castRingHom K) (Fin.cons x y) = 0 :=
    fun x => (hD x).trans (hqsys x)
  obtain ⟨N, k', hs, hhsDeg, hhsRat, hhsSound⟩ :=
    exists_quadratic_rational_witness_system (K := K) qs hqdeg hqdef
  let eqA0 : MvPolynomial (Option (HomWitness N)) ℤ :=
    X (varA 0) - X varQ * X varX
  let eqQ : MvPolynomial (Option (HomWitness N)) ℤ :=
    X varQ - (1 + ∑ j : Fin 4, (X (varT j)) ^ 2)
  let Fhom : MvPolynomial (Option (HomWitness N)) ℤ :=
    eqA0 ^ 2 + eqQ ^ 2 + ∑ ℓ : Fin k', (hom2 (hs ℓ)) ^ 2
  have heqA0Deg : eqA0.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le _) (by decide)
    · calc
        (X (varQ (N := N)) * X varX : MvPolynomial _ ℤ).totalDegree
            ≤ (X (varQ (N := N)) : MvPolynomial _ ℤ).totalDegree +
              (X (varX (N := N)) : MvPolynomial _ ℤ).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le _) (totalDegree_X_le _)
        _ = 2 := rfl
  have heqQDeg : eqQ.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_X_le _) (by decide)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · exact totalDegree_sum_sq_le Finset.univ (fun j : Fin 4 => X (varT j))
          (fun j _ => totalDegree_X_le _)
  have hFhomDeg : Fhom.totalDegree ≤ 4 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (totalDegree_sq_le eqA0) (by omega)
      · exact le_trans (totalDegree_sq_le eqQ) (by omega)
    · exact totalDegree_sum_sq_le Finset.univ (fun ℓ : Fin k' => hom2 (hs ℓ))
        (fun ℓ _ => totalDegree_hom2_le (hs ℓ) (hhsDeg ℓ))
  -- Completeness of `Fhom` with integer witnesses
  have hFhomInt : ∀ n : ℤ, ∃ w : HomWitness N → ℤ,
      Fhom.eval₂ (Int.castRingHom ℤ) (Option.elim' n w) = 0 := by
    intro n
    obtain ⟨u, hu⟩ := hhsRat n
    let nuQ : Fin (N + 1) → ℚ := Fin.cons (n : ℚ) u
    let qNat : ℕ := ∏ j : Fin N, (u j).den
    have hqPos : 0 < qNat := Finset.prod_pos fun j _ => (u j).pos
    obtain ⟨t0, t1, t2, t3, ht⟩ := Nat.sum_four_squares (qNat - 1)
    let tZ : Fin 4 → ℤ := ![((t0 : ℕ) : ℤ), ((t1 : ℕ) : ℤ), ((t2 : ℕ) : ℤ), ((t3 : ℕ) : ℤ)]
    let qZ : ℤ := (qNat : ℤ)
    let aTail : Fin N → ℤ :=
      fun j => (u j).num * ((∏ i ∈ Finset.univ.erase j, (u i).den : ℕ) : ℤ)
    let aZ : Fin (N + 1) → ℤ := Fin.cons (qZ * n) aTail
    let wZ : HomWitness N → ℤ := Sum.elim aZ (Sum.elim (fun _ => qZ) tZ)
    refine ⟨wZ, ?_⟩
    have haQ : ∀ i : Fin (N + 1), (aZ i : ℚ) = (qZ : ℚ) * nuQ i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [aZ, nuQ]
      · simp only [aZ, nuQ, Fin.cons_succ, aTail, qZ]
        have hmul_den : qNat = (u j).den * ∏ i ∈ Finset.univ.erase j, (u i).den :=
          (Finset.mul_prod_erase Finset.univ (fun i : Fin N => (u i).den) (Finset.mem_univ j)).symm
        have hcast_q : ((qNat : ℤ) : ℚ) =
            ((u j).den : ℚ) * ((∏ i ∈ Finset.univ.erase j, (u i).den : ℕ) : ℚ) := by
          exact_mod_cast hmul_den
        rw [Int.cast_mul, Int.cast_natCast, hcast_q]
        have hnum : (u j).den * u j = ((u j).num : ℚ) := by
          rw [mul_comm, Rat.mul_den_eq_num]
        calc
          ((u j).num : ℚ) * ((∏ i ∈ Finset.univ.erase j, (u i).den : ℕ) : ℚ)
              = ((u j).den * u j) * ((∏ i ∈ Finset.univ.erase j, (u i).den : ℕ) : ℚ) := by
                rw [hnum]
          _ = (((u j).den : ℚ) * ((∏ i ∈ Finset.univ.erase j, (u i).den : ℕ) : ℚ)) * u j := by
                ring
    have heqA0 : eqA0.eval₂ (Int.castRingHom ℤ) (Option.elim' n wZ) = 0 := by
      simp [eqA0, varA, varQ, varX, wZ, aZ]
    have heqQ : eqQ.eval₂ (Int.castRingHom ℤ) (Option.elim' n wZ) = 0 := by
      have hsum4 : (∑ j : Fin 4, (tZ j) ^ 2) = (t0 : ℤ) ^ 2 + (t1 : ℤ) ^ 2 + (t2 : ℤ) ^ 2 + (t3 : ℤ) ^ 2 := by
        simp [Fin.sum_univ_four, tZ]
      have hqeq : qZ = 1 + ((t0 : ℤ) ^ 2 + (t1 : ℤ) ^ 2 + (t2 : ℤ) ^ 2 + (t3 : ℤ) ^ 2) := by
        have htZ : (t0 : ℤ) ^ 2 + (t1 : ℤ) ^ 2 + (t2 : ℤ) ^ 2 + (t3 : ℤ) ^ 2 = ((qNat - 1 : ℕ) : ℤ) := by
          exact_mod_cast ht
        rw [htZ]
        dsimp only [qZ]
        omega
      simp only [eqQ, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        varQ, varT, wZ, Option.elim'_some, Sum.elim_inr, Sum.elim_inl]
      rw [hsum4, ← hqeq, sub_self]
    have hhom0 : ∀ ℓ : Fin k', (hom2 (hs ℓ)).eval₂ (Int.castRingHom ℤ) (Option.elim' n wZ) = 0 := by
      intro ℓ
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero]
      change (Int.castRingHom ℚ) ((hom2 (hs ℓ)).eval₂ (Int.castRingHom ℤ) (Option.elim' n wZ)) = 0
      rw [map_intCast_eval₂ (Int.castRingHom ℚ)]
      have hvalEq : (fun v => (Int.castRingHom ℚ) (Option.elim' n wZ v)) =
          Option.elim' (n : ℚ)
            (Sum.elim (fun i => (qZ : ℚ) * nuQ i)
              (Sum.elim (fun _ => (qZ : ℚ)) (fun j => (tZ j : ℚ)))) := by
        funext v
        cases v with
        | none => simp
        | some w =>
          cases w with
          | inl i => simpa [wZ] using haQ i
          | inr w' =>
            cases w' with
            | inl u' => simp [wZ]
            | inr k => simp [wZ]
      rw [hvalEq, eval₂_hom2_scale (hs ℓ) (hhsDeg ℓ), hu ℓ, mul_zero]
    simp only [Fhom, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sum,
      heqA0, heqQ, hhom0, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
  -- Soundness of `Fhom` over `K`
  have hFhomSound : ∀ (x : K) (w : HomWitness N → K),
      Fhom.eval₂ (Int.castRingHom K) (Option.elim' x w) = 0 →
        ∃ n : ℤ, x = (n : K) := by
    intro x w hw
    let eA0 := eqA0.eval₂ (Int.castRingHom K) (Option.elim' x w)
    let eQ := eqQ.eval₂ (Int.castRingHom K) (Option.elim' x w)
    let eH : Fin k' → K := fun ℓ => (hom2 (hs ℓ)).eval₂ (Int.castRingHom K) (Option.elim' x w)
    have hw' : eA0 ^ 2 + eQ ^ 2 + ∑ ℓ : Fin k', (eH ℓ) ^ 2 = 0 := by
      simpa [Fhom, eA0, eQ, eH, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_sum] using hw
    have hsumNonneg : 0 ≤ ∑ ℓ : Fin k', (eH ℓ) ^ 2 :=
      Finset.sum_nonneg fun ℓ _ => sq_nonneg (eH ℓ)
    have hleftNonneg : 0 ≤ eA0 ^ 2 + eQ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsplit := (add_eq_zero_iff_of_nonneg hleftNonneg hsumNonneg).mp hw'
    have hleft := (add_eq_zero_iff_of_nonneg (sq_nonneg eA0) (sq_nonneg eQ)).mp hsplit.1
    have heA0 : eA0 = 0 := sq_eq_zero_iff.mp hleft.1
    have heQ : eQ = 0 := sq_eq_zero_iff.mp hleft.2
    have heH : ∀ ℓ : Fin k', eH ℓ = 0 := fun ℓ =>
      (Finset.sum_sq_eq_zero_iff (s := Finset.univ) (f := eH)).mp hsplit.2 ℓ (Finset.mem_univ ℓ)
    let q : K := w (Sum.inr (Sum.inl ()))
    let t : Fin 4 → K := fun j => w (Sum.inr (Sum.inr j))
    have hqEq : q = 1 + ∑ j : Fin 4, (t j) ^ 2 := by
      have : q - (1 + ∑ j : Fin 4, (t j) ^ 2) = 0 := by
        simpa [eQ, eqQ, varQ, varT, q, t, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
          MvPolynomial.eval₂_one, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow,
          MvPolynomial.eval₂_X] using heQ
      exact sub_eq_zero.mp this
    have hqPos : 0 < q := by
      rw [hqEq]
      have htsq : 0 ≤ ∑ j : Fin 4, (t j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (t j)
      linarith
    have hqNe : q ≠ 0 := ne_of_gt hqPos
    have ha0Eq : w (Sum.inl 0) = q * x := by
      have : w (Sum.inl 0) - q * x = 0 := by
        simpa [eA0, eqA0, varA, varQ, varX, q, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X] using heA0
      exact sub_eq_zero.mp this
    let u : Fin N → K := fun j => w (Sum.inl j.succ) / q
    let xu : Fin (N + 1) → K := Fin.cons x u
    have hvalEq : Option.elim' x w =
        Option.elim' x (Sum.elim (fun i => q * xu i) (Sum.elim (fun _ => q) t)) := by
      funext v
      cases v with
      | none => rfl
      | some wv =>
        cases wv with
        | inl i =>
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [xu] using ha0Eq
          · simp [xu, u, mul_div_cancel₀ _ hqNe]
        | inr wv' =>
          cases wv' with
          | inl u' => rfl
          | inr j => rfl
    refine hhsSound x u fun ℓ => ?_
    have h0 := heH ℓ
    dsimp only [eH] at h0
    rw [hvalEq, eval₂_hom2_scale (hs ℓ) (hhsDeg ℓ)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hqNe)
  -- Re-index `Option (HomWitness N)` to `Fin (s + 1)` keeping `varX = none` at index `0`
  let s := Fintype.card (HomWitness N)
  have hsPos : 0 < s := Fintype.card_pos_iff.mpr ⟨Sum.inr (Sum.inl ())⟩
  let eW : HomWitness N ≃ Fin s := Fintype.equivFin (HomWitness N)
  let D4 : MvPolynomial (Fin (s + 1)) ℤ := MvPolynomial.rename (optionFinEquiv eW) Fhom
  have hD4Int : ∀ n : ℤ, ∃ w : Fin s → ℤ,
      D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0 := by
    intro n
    obtain ⟨w, hw⟩ := hFhomInt n
    refine ⟨w ∘ eW.symm, ?_⟩
    rw [eval₂_rename_optionFinEquiv]
    simpa [Function.comp_assoc] using hw
  refine ⟨s, hsPos, D4, le_trans (MvPolynomial.totalDegree_rename_le _ Fhom) hFhomDeg, hD4Int, ?_⟩
  intro R x
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨wZ, hwZ⟩ := hD4Int n
    refine ⟨fun i => (wZ i : R), ?_⟩
    let nwZ : Fin (s + 1) → ℤ := Fin.cons n wZ
    have hcons : Fin.cons (n : R) (fun i => (wZ i : R)) =
        fun j => (Int.castRingHom R) (nwZ j) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [nwZ]
    rw [hcons, ← map_intCast_eval₂ (Int.castRingHom R), hwZ, map_zero]
  · rintro ⟨w, hw⟩
    let xwR : Fin (s + 1) → R := Fin.cons x w
    have hK : D4.eval₂ (Int.castRingHom K) (Fin.cons (x : K) (fun i => (w i : K))) = 0 := by
      have hcons : Fin.cons (x : K) (fun i => (w i : K)) =
          fun j => R.subtype (xwR j) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      rw [hcons, ← map_intCast_eval₂ R.subtype, hw, map_zero]
    rw [eval₂_rename_optionFinEquiv] at hK
    obtain ⟨n, hn⟩ := hFhomSound (x : K) ((fun i => (w i : K)) ∘ eW) hK
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- **Theorem 2 (Bhargava–Burungale Proposition 4.3 — Subring-uniform quartic definition):**
Let `K` be a number field with a real embedding `f : K →+* ℝ`, and suppose that `ℤ` is
Diophantine in `K`. Then there exist `s > 0` and a single polynomial
`D₄ ∈ ℤ[X, W₁, …, Wₛ]` of total degree at most `4` such that:
1. for every `n : ℤ`, there are integer witnesses `w : Fin s → ℤ` with `D₄(n, w) = 0`; and
2. for every unital subring `R : Subring K` and every `x : R`,
   `(∃ n : ℤ, x = n) ↔ ∃ w : Fin s → R, D₄(x, w) = 0`. -/
theorem exists_degree_le_four_all_unital_subrings
    {K : Type} [Field K] [NumberField K] (f : K →+* ℝ)
    (h : IsDiophantine (fun x : K => ∃ n : ℤ, x = (n : K))) :
    ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) := by
  obtain ⟨_, _, D, hD⟩ := Sec7_IntegerCoefficients.exists_native_polynomial f h
  exact exists_degree_le_four_all_unital_subrings_of_native f hD

/-- Specialization of `exists_degree_le_four_all_unital_subrings` to any genuine totally real
number field `K` (extracting a real embedding from `GenuineTotallyReal K`), also certifying
`DefinesNativeIntegers (K := K.carrier) D₄`. -/
theorem exists_degree_le_four_all_unital_subrings_totally_real
    (K : TotallyRealField) (hGen : GenuineTotallyReal K)
    (h : IsDiophantine (fun x : K.carrier => ∃ n : ℤ, x = (n : K.carrier))) :
    ∃ (s : ℕ), 0 < s ∧ ∃ (D4 : MvPolynomial (Fin (s + 1)) ℤ),
      D4.totalDegree ≤ 4 ∧
      Sec7_IntegerReduction.DefinesNativeIntegers (K := K.carrier) D4 ∧
      (∀ n : ℤ, ∃ w : Fin s → ℤ,
        D4.eval₂ (Int.castRingHom ℤ) (Fin.cons n w) = 0) ∧
      (∀ (R : Subring K.carrier) (x : R),
        (∃ n : ℤ, x = (n : R)) ↔
          ∃ w : Fin s → R, D4.eval₂ (Int.castRingHom R) (Fin.cons x w) = 0) := by
  let _ := hGen.isNumberField
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K.carrier))
  let f := NumberField.InfinitePlace.embedding_of_isReal (hGen.totallyReal v)
  obtain ⟨s, hs, D4, hdeg, hInt, hSub⟩ := exists_degree_le_four_all_unital_subrings f h
  refine ⟨s, hs, D4, hdeg, ?_, hInt, hSub⟩
  intro x
  have htop := hSub ⊤ ⟨x, trivial⟩
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨w, hw⟩ := htop.mp ⟨n, Subtype.ext (by simp)⟩
    refine ⟨fun i => (w i : K.carrier), ?_⟩
    let nwT : Fin (s + 1) → (⊤ : Subring K.carrier) :=
      Fin.cons ⟨(n : K.carrier), trivial⟩ w
    have hcons : Fin.cons (n : K.carrier) (fun i => (w i : K.carrier)) =
        fun j => (⊤ : Subring K.carrier).subtype (nwT j) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    rw [hcons, ← map_intCast_eval₂ (⊤ : Subring K.carrier).subtype, hw, map_zero]
  · rintro ⟨w, hw⟩
    let xwT : Fin (s + 1) → (⊤ : Subring K.carrier) :=
      Fin.cons ⟨x, trivial⟩ (fun i => ⟨w i, trivial⟩)
    have htopW : D4.eval₂ (Int.castRingHom (⊤ : Subring K.carrier)) xwT = 0 := by
      apply Subtype.ext
      have hcons : (fun j => (⊤ : Subring K.carrier).subtype (xwT j)) = Fin.cons x w := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      change (⊤ : Subring K.carrier).subtype _ = 0
      rw [map_intCast_eval₂ (⊤ : Subring K.carrier).subtype, hcons, hw]
    obtain ⟨n, hn⟩ := htop.mpr ⟨fun i => ⟨w i, trivial⟩, htopW⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩

end TotallyRealH10.Sec7_DegreeFourAndSubrings
