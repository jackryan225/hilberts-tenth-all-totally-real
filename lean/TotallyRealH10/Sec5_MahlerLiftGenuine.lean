import NormBaseChange
import TotallyRealH10.ExternalInputs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# §5.1–5.2: étale-algebra lifts and Mahler-measure height bounds on genuine number fields

Everything here is proved from Mathlib (no proof holes, no custom axioms, no structure records):

* `piMul : K ⊗[ℚ] F →ₐ[K] F`, its surjectivity, the distinguished lift `1 ⊗ x`, rationality of
  `charpoly (mult_{1 ⊗ x})`, and `charpoly_K(x) ∣ charpoly_K(mult_X)` for **every** lift `X`
  (`charpoly_dvd_charpoly_lift`, via the block-triangular charpoly of `mult_X` on `ker π`).
* Height invariance `genuineWeilHeight F (algebraMap K F b) = genuineWeilHeight K b`
  (complex embeddings for archimedean places, `Ideal.absNorm_algebraMap` for finite places).
* Coordinate-lift bound `h(∑ b_i ω_i) ≤ ∑ h(b_i) + ∑ h(ω_i) + log m`.
* Mahler/Landau root bound: archimedean places use `Polynomial.mahlerMeasure` and
  `mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`; finite places use the Gauss bound.
  Assembled as `arbitraryLift_height_bound`:
  `h(π X) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1) ≤ ∑ h(c_j) + ½ log(m+1)`.

**Scope note.** `arbitraryLift_height_bound` has coefficient `1` on `h(x)`, whereas the paper's
Lemma 5.1 has `[F:K] = 4`. The factor `[F:K]` needs all `K`-conjugates of `x` at each place
of `K`, which means extending finite places from `K` to `F` (Gauss's content lemma over Dedekind
domains). Mathlib does not have this yet, and it is not proved here.
-/

open scoped TensorProduct
open Polynomial

namespace TotallyRealH10.MahlerLiftGenuine

section CharpolyBlock

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (W : Submodule R V)

open Module.Basis in
/-- Characteristic polynomial of an endomorphism preserving a submodule is the product of the
characteristic polynomials of the restriction and of the induced quotient map. -/
theorem charpoly_eq_charpoly_restrict_mul_mapQ (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

end CharpolyBlock

section Etale

variable (K F : Type*) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- The multiplication surjection `π : K ⊗[ℚ] F →ₐ[K] F`, `a ⊗ b ↦ a • b`. -/
noncomputable def piMul : K ⊗[ℚ] F →ₐ[K] F :=
  Algebra.TensorProduct.lift (Algebra.ofId K F) (AlgHom.id ℚ F) fun _ _ => Commute.all _ _

variable {K F}

@[simp] theorem piMul_tmul (a : K) (b : F) : piMul K F (a ⊗ₜ[ℚ] b) = algebraMap K F a * b := by
  simp [piMul]

/-- The distinguished lift `1 ⊗ x` lifts `x`. -/
theorem piMul_one_tmul (x : F) : piMul K F ((1 : K) ⊗ₜ[ℚ] x) = x := by simp

theorem piMul_surjective : Function.Surjective (piMul K F) :=
  fun x => ⟨(1 : K) ⊗ₜ[ℚ] x, piMul_one_tmul x⟩

omit [Algebra K F] in
/-- The characteristic polynomial of multiplication by the distinguished lift `1 ⊗ x` on the
étale algebra `K ⊗[ℚ] F` is the base change of the `ℚ`-characteristic polynomial of `x` on `F`;
in particular it has rational coefficients. -/
theorem charpoly_distinguishedLift (x : F) :
    (Algebra.lmul K (K ⊗[ℚ] F) ((1 : K) ⊗ₜ[ℚ] x)).charpoly =
      (Algebra.lmul ℚ F x).charpoly.map (algebraMap ℚ K) :=
  EtaleNorm.charpoly_baseChange ℚ K x

omit [Algebra K F] in
theorem charpoly_distinguishedLift_coeff_rat (x : F) (j : ℕ) :
    ∃ q : ℚ, (Algebra.lmul K (K ⊗[ℚ] F) ((1 : K) ⊗ₜ[ℚ] x)).charpoly.coeff j = algebraMap ℚ K q :=
  ⟨((Algebra.lmul ℚ F x).charpoly).coeff j, by rw [charpoly_distinguishedLift, coeff_map]⟩

/-- Every lift is the distinguished lift plus an element of `ker π`. -/
theorem lift_sub_distinguished_mem_ker (X : K ⊗[ℚ] F) :
    X - (1 : K) ⊗ₜ[ℚ] (piMul K F X) ∈ RingHom.ker (piMul K F) := by
  simp [RingHom.mem_ker]

/-- **Arbitrary-lift divisibility.** For any lift `X` of `x = π X`, the characteristic
polynomial of `x` over `K` divides the characteristic polynomial of multiplication by `X` on
`K ⊗[ℚ] F`. -/
theorem charpoly_dvd_charpoly_lift (X : K ⊗[ℚ] F) :
    (Algebra.lmul K F (piMul K F X)).charpoly ∣ (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly := by
  let π : K ⊗[ℚ] F →ₗ[K] F := (piMul K F).toLinearMap
  let W : Submodule K (K ⊗[ℚ] F) := LinearMap.ker π
  let e : K ⊗[ℚ] F →ₗ[K] K ⊗[ℚ] F := Algebra.lmul K (K ⊗[ℚ] F) X
  have he : W ≤ W.comap e := by
    intro y hy
    simp only [W, Submodule.mem_comap, LinearMap.mem_ker, π, e,
      AlgHom.toLinearMap_apply] at hy ⊢
    change piMul K F (X * y) = 0
    rw [map_mul, hy, mul_zero]
  rw [charpoly_eq_charpoly_restrict_mul_mapQ W e he]
  refine Dvd.intro_left (e.restrict he).charpoly ?_
  let q : (K ⊗[ℚ] F ⧸ W) ≃ₗ[K] F := π.quotKerEquivOfSurjective (piMul_surjective)
  rw [← q.symm.charpoly_conj (Algebra.lmul K F (piMul K F X))]
  congr 2
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
  apply q.injective
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  simp only [q, e, π, W]
  erw [LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  · simp
  · exact piMul_surjective

/-- The image `x = π X` is a root of the characteristic polynomial of `X` (mapped to `F`). -/
theorem aeval_piMul_charpoly_lift (X : K ⊗[ℚ] F) :
    aeval (piMul K F X) (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly = 0 := by
  obtain ⟨Q, hQ⟩ := charpoly_dvd_charpoly_lift X
  rw [hQ, map_mul]
  have h0 := LinearMap.aeval_self_charpoly (Algebra.lmul K F (piMul K F X))
  generalize (Algebra.lmul K F (piMul K F X)).charpoly = p at h0 ⊢
  rw [Polynomial.aeval_algHom_apply, ← map_zero (Algebra.lmul K F)] at h0
  rw [Algebra.lmul_injective h0, zero_mul]

end Etale

section LocalBounds

open Height AdmissibleAbsValues

/-- **Nonarchimedean (Gauss) root bound.** A root of a monic polynomial has absolute value at
most the Gauss norm `max_i |c_i|` of its coefficient vector (which contains the leading `1`). -/
theorem max_abv_root_le_of_isNonarchimedean {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) {P : F[X]} (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    max (v x) 1 ≤ ⨆ i : Fin (P.natDegree + 1), v (P.coeff i) := by
  set m := P.natDegree
  have hC1 : 1 ≤ ⨆ i : Fin (m + 1), v (P.coeff i) := by
    refine Finite.le_ciSup_of_le (Fin.last m) ?_
    simp [m, hP.coeff_natDegree]
  refine max_le ?_ hC1
  by_contra! hlt
  have hx1 : 1 < v x := hC1.trans_lt hlt
  set C := ⨆ i : Fin (m + 1), v (P.coeff i)
  have hm : m ≠ 0 := by
    intro h0
    rw [hP.natDegree_eq_zero.mp h0] at hx
    simp at hx
  have hsum := hx
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hsum
  have hxm : x ^ m = -∑ i ∈ Finset.range m, P.coeff i * x ^ i := eq_neg_of_add_eq_zero_right hsum
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm
  have hbound : v (x ^ m) ≤ C * v x ^ (m - 1) := by
    rw [hxm, AbsoluteValue.map_neg]
    refine (hv.apply_sum_le_sup hne).trans (Finset.sup'_le _ _ fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    have hci : v (P.coeff i) ≤ C :=
      Finite.le_ciSup_of_le (⟨i, by omega⟩ : Fin (m + 1)) le_rfl
    have hpow : v x ^ i ≤ v x ^ (m - 1) := pow_le_pow_right₀ hx1.le (by omega)
    exact mul_le_mul hci hpow (by positivity) (zero_le_one.trans hC1)
  rw [map_pow, show m = (m - 1) + 1 by omega, pow_succ, mul_comm] at hbound
  have hpos : 0 < v x ^ (m - 1) := by positivity
  have : v x ≤ C := le_of_mul_le_mul_right hbound hpos
  linarith

/-- Monotonicity of the Mahler measure under monic divisibility: a monic factor has Mahler
measure at most that of the polynomial it divides. -/
theorem mahlerMeasure_le_of_monic_dvd {p q : ℂ[X]} (hq : q.Monic) (hp : p.Monic) (h : q ∣ p) :
    q.mahlerMeasure ≤ p.mahlerMeasure := by
  obtain ⟨r, rfl⟩ := h
  have hr : r.Monic := hq.of_mul_monic_left hp
  rw [mahlerMeasure_mul]
  have h1 : 1 ≤ r.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hr.leadingCoeff])
  have h0 := q.mahlerMeasure_nonneg
  nlinarith

/-- **Archimedean root bound via the Mahler measure.** For a complex embedding `φ` and a root `x`
of a monic polynomial `P`, `max(|φ x|, 1)` is at most the Mahler measure of `φ(P)`. -/
theorem max_norm_root_le_mahlerMeasure {F : Type*} [Field F] (φ : F →+* ℂ) {P : F[X]}
    (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    max ‖φ x‖ 1 ≤ (P.map φ).mahlerMeasure := by
  have hQ : (P.map φ).Monic := hP.map φ
  have hmem : φ x ∈ (P.map φ).roots := by
    rw [mem_roots hQ.ne_zero, IsRoot, eval_map_apply, hx, map_zero]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  refine le_trans ?_ (prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff
    (by simp [hQ.leadingCoeff]))
  rw [ht, Multiset.map_cons, Multiset.prod_cons, max_comm]
  have : 1 ≤ (t.map fun a => max 1 ‖a‖).prod :=
    Multiset.one_le_prod_map fun _ _ => le_max_left _ _
  have h0 : 0 ≤ max 1 ‖φ x‖ := zero_le_one.trans (le_max_left _ _)
  nlinarith

/-- **Landau's inequality** (Jensen + Parseval, via Mathlib's
`mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm`), stated for the coefficient vector. -/
theorem mahlerMeasure_map_le_sqrt_mul_iSup {F : Type*} [Field F] (φ : F →+* ℂ) {P : F[X]}
    (hP : P.Monic) :
    (P.map φ).mahlerMeasure ≤
      √((P.natDegree : ℝ) + 1) * ⨆ i : Fin (P.natDegree + 1), ‖φ (P.coeff i)‖ := by
  have hdeg : (P.map φ).natDegree = P.natDegree := hP.natDegree_map φ
  refine (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans ?_
  rw [hdeg]
  gcongr
  obtain ⟨i, hi⟩ := (P.map φ).exists_eq_supNorm
  rw [hi, coeff_map]
  by_cases h : i ≤ P.natDegree
  · exact Finite.le_ciSup_of_le (⟨i, by omega⟩ : Fin (P.natDegree + 1)) le_rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]
    exact Real.iSup_nonneg fun _ => norm_nonneg _

end LocalBounds

section GlobalBound

open Height AdmissibleAbsValues Function

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem hasFiniteMulSupport_iSup_nonarch {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := F) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

theorem hasFiniteMulSupport_max_nonarch (x : F) :
    (fun v : nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteMulSupport]
  fun_prop

/-- Abstract global assembly: if at every archimedean place `max(|x|_v,1) ≤ s · max_i |c_i|_v`
and at every nonarchimedean place `max(|x|_v,1) ≤ max_i |c_i|_v`, then
`H(x) ≤ s ^ totalWeight · H(c)`. -/
theorem mulHeight₁_le_of_local {ι : Type*} [Finite ι] {c : ι → F} (hc : c ≠ 0) (x : F)
    {s : ℝ} (hs : 0 ≤ s)
    (harch : ∀ v ∈ archAbsVal (K := F), max (v x) 1 ≤ s * ⨆ i, v (c i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := F), max (v x) 1 ≤ ⨆ i, v (c i)) :
    mulHeight₁ x ≤ s ^ totalWeight F * mulHeight c := by
  rw [mulHeight₁_eq, mulHeight_eq hc, ← mul_assoc]
  have hA : (archAbsVal.map fun v ↦ max (v x) 1).prod ≤
      s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
    calc (archAbsVal.map fun v ↦ max (v x) 1).prod
        ≤ (archAbsVal.map fun v ↦ s * ⨆ i, v (c i)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) harch
      _ = s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hB : (∏ᶠ v : nonarchAbsVal (K := F), max (v.val x) 1) ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (c i) :=
    finprod_le_finprod₀ (hasFiniteMulSupport_max_nonarch x) (fun _ ↦ by positivity)
      (hasFiniteMulSupport_iSup_nonarch hc) fun v ↦ hnon v.val v.prop
  have h0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := F), max (v.val x) 1 :=
    finprod_nonneg fun _ ↦ by positivity
  have h1 : 0 ≤ s ^ totalWeight F * (archAbsVal.map fun v ↦ ⨆ i, v (c i)).prod := by
    have := Multiset.prod_map_nonneg (s := archAbsVal (K := F))
      (f := fun v ↦ ⨆ i, v (c i)) fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _
    positivity
  exact mul_le_mul hA hB h0 h1

/-- The projective height of a tuple is at most the product of the heights of its entries
(`max(1, |c_1|_w, …) ≤ ∏_j max(1, |c_j|_w)` at every place). -/
theorem mulHeight_le_prod_mulHeight₁ {ι : Type*} [Fintype ι] (c : ι → F) :
    mulHeight c ≤ ∏ i, mulHeight₁ (c i) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mulHeight_zero]
    exact Finset.one_le_prod₀ fun i _ => one_le_mulHeight₁ _
  have : Nonempty ι := (Function.ne_iff.mp hc).nonempty
  rw [mulHeight_eq hc]
  simp only [mulHeight₁_eq]
  rw [Finset.prod_mul_distrib,
    ← finprod_prod_comm _ _ (fun i _ => hasFiniteMulSupport_max_nonarch (c i))]
  have hA : ∏ i, (archAbsVal.map fun v => max (v (c i)) 1).prod =
      (archAbsVal.map fun v => ∏ i, max (v (c i)) 1).prod := by
    rw [Finset.prod_eq_multiset_prod]
    exact Multiset.prod_map_prod_map _ _
  rw [hA]
  have hpt : ∀ v : AbsoluteValue F ℝ, ⨆ i, v (c i) ≤ ∏ i, max (v (c i)) 1 := fun v =>
    ciSup_le fun i => Finset.le_prod_max_one (Finset.mem_univ i) (fun i => v (c i))
  have hfin : (fun v : nonarchAbsVal (K := F) => ∏ i, max (v.val (c i)) 1).HasFiniteMulSupport :=
    HasFiniteMulSupport.prod (fun i => hasFiniteMulSupport_max_nonarch (c i)) _
  refine mul_le_mul
    (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ => hpt v)
    (finprod_le_finprod₀ (hasFiniteMulSupport_iSup_nonarch hc)
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) hfin fun v => hpt v.val)
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (Multiset.prod_map_nonneg fun v _ => Finset.prod_nonneg fun i _ => by positivity)

theorem logHeight_le_sum_logHeight₁ {ι : Type*} [Fintype ι] (c : ι → F) :
    logHeight c ≤ ∑ i, logHeight₁ (c i) := by
  rw [logHeight_eq_log_mulHeight]
  simp only [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun i _ => (mulHeight₁_pos (c i)).ne')]
  exact Real.log_le_log (mulHeight_pos c) (mulHeight_le_prod_mulHeight₁ c)

omit [AdmissibleAbsValues F] in
theorem coeffVec_ne_zero {P : F[X]} (hP : P.Monic) :
    (fun i : Fin (P.natDegree + 1) => P.coeff i) ≠ 0 := by
  intro h
  have := congrFun h (Fin.last _)
  simp [hP.coeff_natDegree] at this

end GlobalBound

section NumberFieldBound

open Height AdmissibleAbsValues NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **Mahler/Landau height bound for a root of a monic polynomial** (genuine Mathlib heights on a
number field). For `P = X^m + c₁X^{m-1} + ⋯ + c_m ∈ F[X]` and `P(x) = 0`,
`H(x) ≤ (m+1)^{[F:ℚ]/2} · H(c_m : ⋯ : c₁ : 1)`. Archimedean places use the Mahler measure and
Landau's inequality; nonarchimedean places use the Gauss bound. -/
theorem mulHeight₁_le_of_monic_root {P : F[X]} (hP : P.Monic) {x : F} (hx : P.eval x = 0) :
    mulHeight₁ x ≤ √((P.natDegree : ℝ) + 1) ^ totalWeight F *
      mulHeight (fun i : Fin (P.natDegree + 1) => P.coeff i) := by
  refine mulHeight₁_le_of_local (coeffVec_ne_zero hP) x (Real.sqrt_nonneg _) ?_ ?_
  · intro v hv
    have hv' : IsInfinitePlace v := mem_multisetInfinitePlace.mp hv
    obtain ⟨φ, rfl⟩ := hv'
    simp only [place_apply]
    exact (max_norm_root_le_mahlerMeasure φ hP hx).trans (mahlerMeasure_map_le_sqrt_mul_iSup φ hP)
  · intro v hv
    exact max_abv_root_le_of_isNonarchimedean v (isNonarchimedean v hv) hP hx

/-- Logarithmic form: `h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1)` with the genuine absolute
logarithmic Weil height `genuineWeilHeight` and the normalised projective height of the
coefficient vector. -/
theorem genuineWeilHeight_le_of_monic_root {P : F[X]} (hP : P.Monic) {x : F}
    (hx : P.eval x = 0) :
    genuineWeilHeight F x ≤
      logHeight (fun i : Fin (P.natDegree + 1) => P.coeff i) / (Module.finrank ℚ F : ℝ) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hT : (totalWeight F : ℝ) = Module.finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := mulHeight₁_le_of_monic_root hP hx
  have hlog := Real.log_le_log (mulHeight₁_pos x) h
  rw [Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, Real.log_sqrt (by positivity),
    hT] at hlog
  rw [genuineWeilHeight, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', logHeight₁_eq_log_mulHeight₁,
    logHeight_eq_log_mulHeight]
  linarith

end NumberFieldBound

section Invariance

open NumberField NumberField.InfinitePlace Module

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [Field F] [NumberField F] [Algebra K F] in
theorem prod_pow_mult_eq_prod_embeddings (f : InfinitePlace K → ℝ) :
    ∏ w, f w ^ w.mult = ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]

/-- Every complex embedding of `K` has exactly `[F:K]` extensions to `F`. -/
theorem card_embeddings_extending (σ : K →+* ℂ) :
    Nat.card {τ : F →+* ℂ // τ.comp (algebraMap K F) = σ} = finrank K F := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  rw [← AlgHom.card K F ℂ, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun τ => { toRingHom := τ.1, commutes' := fun r => ?_ }
      invFun := fun f => ⟨f.toRingHom, ?_⟩
      left_inv := fun τ => rfl
      right_inv := fun f => rfl }
  · have := congrArg (fun g : K →+* ℂ => g r) τ.2
    simpa [RingHom.algebraMap_toAlgebra] using this
  · exact RingHom.ext fun r => f.commutes r

theorem prod_embeddings_comp_algebraMap (h : (K →+* ℂ) → ℝ) :
    ∏ τ : F →+* ℂ, h (τ.comp (algebraMap K F)) = (∏ σ : K →+* ℂ, h σ) ^ finrank K F := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : F →+* ℂ => τ.comp (algebraMap K F)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Finset.prod_congr rfl (fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]), Finset.prod_const]
  congr 1
  rw [← card_embeddings_extending (F := F) σ, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Archimedean part of the height is multiplicative under base extension. -/
theorem prod_infinitePlace_algebraMap {ι : Type*} (x : ι → K) :
    ∏ w : InfinitePlace F, (⨆ i, w (algebraMap K F (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K F := by
  rw [prod_pow_mult_eq_prod_embeddings (fun w : InfinitePlace F => ⨆ i, w (algebraMap K F (x i))),
    prod_pow_mult_eq_prod_embeddings (fun v : InfinitePlace K => ⨆ i, v (x i))]
  simp only [InfinitePlace.apply]
  exact prod_embeddings_comp_algebraMap (fun σ => ⨆ i, ‖σ (x i)‖)

theorem finrank_ringOfIntegers_eq : finrank (𝓞 K) (𝓞 F) = finrank K F :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F).symm

omit [NumberField K] [NumberField F] in
theorem coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 F) a : 𝓞 F) : F) = algebraMap K F (a : K) := rfl

/-- The finite part of the height of an integral tuple, transported to `F`. -/
theorem absNorm_span_map {ι : Type*} (y : ι → 𝓞 K) :
    (Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 F) (y i))).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ finrank K F := by
  have h : Ideal.span (Set.range fun i => algebraMap (𝓞 K) (𝓞 F) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 F)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [h, Ideal.absNorm_algebraMap, finrank_ringOfIntegers_eq]

/-- Height invariance for integral tuples: `H_F(y) = H_K(y)^[F:K]`. -/
theorem mulHeight_algebraMap_of_integral {ι : Type*} [Finite ι] (y : ι → 𝓞 K) :
    Height.mulHeight (fun i => algebraMap K F (y i)) =
      Height.mulHeight (fun i => (y i : K)) ^ finrank K F := by
  by_cases hy : y = 0
  · subst hy
    simp only [Pi.zero_apply, map_zero]
    rw [show (fun _ : ι => (0 : F)) = 0 from rfl, show (fun _ : ι => (0 : K)) = 0 from rfl,
      Height.mulHeight_zero, Height.mulHeight_zero, one_pow]
  have hx : (fun i => (y i : K)) ≠ 0 := by
    intro h
    apply hy
    funext i
    exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have hx' : (fun i => algebraMap K F (y i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap K F).injective (by simpa using congrFun h i)
  let y' : ι → 𝓞 F := fun i => algebraMap (𝓞 K) (𝓞 F) (y i)
  have hy' : y' ≠ 0 := by
    intro h
    apply hx'
    funext i
    have := congrArg (fun z : 𝓞 F => (z : F)) (congrFun h i)
    simpa [y', coe_algebraMap_ringOfIntegers] using this
  have hK := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have hF := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy'
  simp only [y', coe_algebraMap_ringOfIntegers] at hF
  rw [absNorm_span_map] at hF
  rw [NumberField.mulHeight_eq hx', NumberField.mulHeight_eq hx, prod_infinitePlace_algebraMap]
  set N : ℝ := ((Ideal.span (Set.range y)).absNorm : ℝ)
  have hN : N ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hK
    exact zero_ne_one hK
  push_cast at hF
  rw [eq_inv_of_mul_eq_one_right hF, eq_inv_of_mul_eq_one_right hK, mul_pow, inv_pow]

/-- **Height invariance under extension** for arbitrary tuples:
`H_F(x) = H_K(x)^[F:K]` for `x : ι → K` viewed in `F`. -/
theorem mulHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.mulHeight (fun i => algebraMap K F (x i)) = Height.mulHeight x ^ finrank K F := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose y hy using hb
  set c : K := algebraMap (𝓞 K) K b
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.prop
  have h1 : (fun i => (y i : K)) = c • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, ← hy i]
  have h2 : (fun i => algebraMap K F (y i)) = algebraMap K F c • fun i => algebraMap K F (x i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← Pi.smul_apply c x, ← h1]
  have key := mulHeight_algebraMap_of_integral (F := F) y
  rw [h2, h1, Height.mulHeight_smul_eq_mulHeight _ hc,
    Height.mulHeight_smul_eq_mulHeight _ ((_root_.map_ne_zero _).mpr hc)] at key
  exact key

theorem logHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.logHeight (fun i => algebraMap K F (x i)) = finrank K F * Height.logHeight x := by
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight, mulHeight_algebraMap,
    Real.log_pow]

theorem logHeight₁_algebraMap (b : K) :
    Height.logHeight₁ (algebraMap K F b) = finrank K F * Height.logHeight₁ b := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight, ← logHeight_algebraMap]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **Invariance of the absolute logarithmic Weil height** under the extension `F/K`. -/
theorem genuineWeilHeight_algebraMap (b : K) :
    genuineWeilHeight F (algebraMap K F b) = genuineWeilHeight K b := by
  have hK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hKF : (0 : ℝ) < finrank K F := by
    have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact_mod_cast Module.finrank_pos
  rw [genuineWeilHeight, genuineWeilHeight, logHeight₁_algebraMap, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  field_simp

end Invariance

section Final

open Module

/-- Normalised absolute logarithmic projective height `h(c₀ : ⋯ : c_n) = log H_K(c) / [K:ℚ]`
(Mathlib's `Height.logHeight`, normalised like `genuineWeilHeight`). -/
noncomputable def genuineProjHeight (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (c : ι → K) : ℝ :=
  Height.logHeight c / (finrank ℚ K : ℝ)

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [Field F] [NumberField F] [Algebra K F] in
theorem genuineProjHeight_le_sum {ι : Type*} [Fintype ι] (c : ι → K) :
    genuineProjHeight K c ≤ ∑ i, genuineWeilHeight K (c i) := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [genuineProjHeight, genuineWeilHeight, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (logHeight_le_sum_logHeight₁ c) hd.le

theorem genuineProjHeight_algebraMap {ι : Type*} [Finite ι] (c : ι → K) :
    genuineProjHeight F (fun i => algebraMap K F (c i)) = genuineProjHeight K c := by
  have hK : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hKF : (0 : ℝ) < finrank K F := by
    have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
    exact_mod_cast Module.finrank_pos
  rw [genuineProjHeight, genuineProjHeight, logHeight_algebraMap,
    ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  field_simp

/-- **Coordinate-lift height bound (BB Prop. 4.1 / S2).** For any vectors `ω : Fin m → F` and
any coordinates `b : Fin m → K`,
`h(∑ b_i ω_i) ≤ ∑ h(b_i) + ∑ h(ω_i) + log m`, with the genuine Weil heights of `K` and `F`. -/
theorem genuineWeilHeight_coordinateLift_le {m : ℕ} (ω : Fin m → F) (b : Fin m → K) :
    genuineWeilHeight F (∑ i, algebraMap K F (b i) * ω i) ≤
      ∑ i, genuineWeilHeight K (b i) + ∑ i, genuineWeilHeight F (ω i) + Real.log m := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hT : (Height.totalWeight F : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h1 := Height.logHeight₁_sum_le (K := F) Finset.univ fun i => algebraMap K F (b i) * ω i
  have h2 : ∑ i, Height.logHeight₁ (algebraMap K F (b i) * ω i) ≤
      ∑ i, Height.logHeight₁ (algebraMap K F (b i)) + ∑ i, Height.logHeight₁ (ω i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Height.logHeight₁_mul_le _ _
  rw [Finset.card_univ, Fintype.card_fin, hT] at h1
  rw [show ∑ i, genuineWeilHeight K (b i) = ∑ i, genuineWeilHeight F (algebraMap K F (b i)) from
    Finset.sum_congr rfl fun i _ => (genuineWeilHeight_algebraMap _).symm]
  simp only [genuineWeilHeight, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  nlinarith

/-- **Mahler-measure root bound over `K`.** If `x ∈ F` is a root of a monic `P ∈ K[X]` of degree
`m`, then `h(x) ≤ h(coefficients of P) + ½ log(m+1)` (genuine Weil heights; the coefficient
vector contains the leading `1`). -/
theorem genuineWeilHeight_le_of_aeval_eq_zero {P : K[X]} (hP : P.Monic) {x : F}
    (hx : aeval x P = 0) :
    genuineWeilHeight F x ≤
      genuineProjHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  set Q := P.map (algebraMap K F)
  have hQ : Q.Monic := hP.map _
  have hdeg : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hxQ : Q.eval x = 0 := by rw [eval_map_algebraMap, hx]
  have h := genuineWeilHeight_le_of_monic_root hQ hxQ
  have hco : Height.logHeight (fun i : Fin (Q.natDegree + 1) => Q.coeff i) =
      Height.logHeight (fun i : Fin (P.natDegree + 1) => algebraMap K F (P.coeff i)) := by
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
    funext i
    simp [Q, coeff_map]
  rw [hco, hdeg] at h
  rw [← genuineProjHeight_algebraMap (F := F)]
  exact h

/-- **Lemma 5.1 (arbitrary-lift height bound), Mathlib form.** Let `X ∈ K ⊗[ℚ] F` be any lift of
`x = π X` and `P = det(U - mult_X) ∈ K[U]`, of degree `m = [F:ℚ]`. Then
`h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m+1) ≤ ∑ h(c_j) + ½ log(m+1)`. -/
theorem arbitraryLift_height_bound (X : K ⊗[ℚ] F) :
    genuineWeilHeight F (piMul K F X) ≤
        genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
          (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((finrank ℚ F : ℝ) + 1) ∧
      genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
          (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1),
          genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  refine ⟨?_, genuineProjHeight_le_sum _⟩
  have h := genuineWeilHeight_le_of_aeval_eq_zero (LinearMap.charpoly_monic _)
    (aeval_piMul_charpoly_lift X)
  rwa [hdeg] at h ⊢

end Final

end TotallyRealH10.MahlerLiftGenuine
