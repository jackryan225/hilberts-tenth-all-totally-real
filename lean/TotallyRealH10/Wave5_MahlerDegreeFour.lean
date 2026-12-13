import TotallyRealH10.Sec5_MahlerLiftGenuine
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wave 5: Full Degree-`[F:K]` (and Degree-4) Mahler-Measure Lift Bound (Lemma 5.1)

This module closes the Part 3 Mahler degree-4 coefficient gap from
`Sec5_MahlerLiftGenuine.lean`: whereas `Sec5_MahlerLiftGenuine.arbitraryLift_height_bound`
proved `h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1)` with coefficient `1` on `h(x)`,
here we prove the full degree-`[F:K]` inequality

  `[F:K] * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`

for any finite extension of number fields `F / K` and any monic polynomial `P ∈ K[X]` divisible
by `χ_{F/K}(x)` (in particular `P = det(U - mult_X)` for any arbitrary lift `X ∈ K ⊗[ℚ] F` of
`x = π(X)`), and specialize to `[F:K] = 4` (paper Lemma 5.1) and `GenuineMarkedCarrier`.

## Proof strategy (pure Mathlib, zero completions needed)

1. **Gauss's content lemma** (`gaussNorm_mul`): for any nonarchimedean absolute value `v` on
   a field `L`, the Gauss norm `‖p‖_v = sup_i v(p_i)` is multiplicative on `L[X]`. Hence if
   `∏_i (X - C (y i)) ∣ P` with `P` monic, then `∏_i max (v (y i)) 1 ≤ ‖P‖_v`.
2. **Archimedean Mahler-measure product bound** (`prod_max_norm_le_sqrt_mul_iSup_of_dvd`):
   for any complex embedding `φ : L →+* ℂ` and `∏_i (X - C (y i)) ∣ P` (`P` monic),
   multiplicativity of `Polynomial.mahlerMeasure` and Landau's inequality give
   `∏_i max ‖φ (y i)‖ 1 ≤ √(deg P + 1) * sup_j ‖φ (P_j)‖`.
3. **Global product assembly** (`sum_genuineWeilHeight_le_of_prod_linear_dvd`): multiplying
   over all archimedean and nonarchimedean places of a number field `L` yields
   `∑_i h(y_i) ≤ h(coeffs P) + ½ log(deg P + 1)`.
4. **Splitting of `χ_{F/K}(x)` over a finite splitting field `L`** (`charpoly_map_eq_prod_algHom`):
   taking `L` to be the splitting field over `K` of the minimal polynomial of a primitive
   element of `F / K`, `L` is a number field (`NumberField.of_module_finite`), Dedekind's
   linear independence of algebra homomorphisms (`linearIndependent_algHom_toLinearMap`)
   shows `L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L)`, and base change of `charpoly` gives
   `χ_{F/K}(x).map (algebraMap K L) = ∏_{τ : F →ₐ[K] L} (X - C (τ x))`.
5. **Height invariance**: applying step 3 in `L` and using `genuineWeilHeight_algebraMap`
   (each conjugate `τ x` has `h_L(τ x) = h_F(x)`) together with `genuineProjHeight_algebraMap`
   (`h_L(coeffs P) = h_K(coeffs P)`) and `Fintype.card (F →ₐ[K] L) = [F:K]` yields the exact
   factor `[F:K]` on `genuineWeilHeight F x`.
-/

open scoped TensorProduct
open Polynomial

namespace TotallyRealH10.Wave5_MahlerDegreeFour

open TotallyRealH10.MahlerLiftGenuine

/-! ## Section 1: Gauss's Lemma for Nonarchimedean Absolute Values -/

section GaussLemma

variable {L : Type*} [Field L]

/-- The Gauss norm of a polynomial with respect to an absolute value `v : AbsoluteValue L ℝ`. -/
noncomputable def gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) : ℝ :=
  ⨆ i : Fin (p.natDegree + 1), v (p.coeff i)

theorem gaussNorm_nonneg (v : AbsoluteValue L ℝ) (p : L[X]) : 0 ≤ gaussNorm v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

theorem abv_coeff_le_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) (i : ℕ) :
    v (p.coeff i) ≤ gaussNorm v p := by
  by_cases hi : i ≤ p.natDegree
  · exact Finite.le_ciSup_of_le ⟨i, by omega⟩ le_rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    exact gaussNorm_nonneg v p

theorem gaussNorm_le_iff (v : AbsoluteValue L ℝ) (p : L[X]) (r : ℝ) :
    gaussNorm v p ≤ r ↔ ∀ i : ℕ, v (p.coeff i) ≤ r := by
  constructor
  · intro h i
    exact (abv_coeff_le_gaussNorm v p i).trans h
  · intro h
    exact ciSup_le fun i => h i.val

theorem gaussNorm_zero (v : AbsoluteValue L ℝ) : gaussNorm v 0 = 0 := by
  apply le_antisymm _ (gaussNorm_nonneg v 0)
  rw [gaussNorm_le_iff]
  intro i
  simp

theorem gaussNorm_one (v : AbsoluteValue L ℝ) : gaussNorm v 1 = 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro i
    rw [coeff_one]
    split_ifs <;> simp
  · have h := abv_coeff_le_gaussNorm v 1 0
    rw [coeff_one_zero, map_one] at h
    exact h

theorem one_le_gaussNorm_of_monic (v : AbsoluteValue L ℝ) {p : L[X]} (hp : p.Monic) :
    1 ≤ gaussNorm v p := by
  simpa [hp.coeff_natDegree] using abv_coeff_le_gaussNorm v p p.natDegree

theorem gaussNorm_pos_of_ne_zero (v : AbsoluteValue L ℝ) {p : L[X]} (hp : p ≠ 0) :
    0 < gaussNorm v p := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hpos : 0 < v p.leadingCoeff := v.pos hlc
  exact hpos.trans_le (abv_coeff_le_gaussNorm v p p.natDegree)

theorem exists_coeff_eq_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) :
    ∃ i : ℕ, v (p.coeff i) = gaussNorm v p := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin (p.natDegree + 1) => v (p.coeff j))
  refine ⟨i.val, le_antisymm (abv_coeff_le_gaussNorm v p i.val) ?_⟩
  exact ciSup_le fun j => hi j

theorem exists_least_coeff_eq_gaussNorm (v : AbsoluteValue L ℝ) (p : L[X]) :
    ∃ i₀ : ℕ, v (p.coeff i₀) = gaussNorm v p ∧ ∀ i < i₀, v (p.coeff i) < gaussNorm v p := by
  classical
  have hex := exists_coeff_eq_gaussNorm v p
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  exact lt_of_le_of_ne (abv_coeff_le_gaussNorm v p i) (Nat.find_min hex hi)

theorem abv_add_eq_left_of_lt {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {a b : L} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hv a b).trans (max_le le_rfl h.le)
  · have h1 : v a = v ((a + b) + (-b)) := by simp
    have h2 : v ((a + b) + (-b)) ≤ max (v (a + b)) (v (-b)) := hv (a + b) (-b)
    rw [AbsoluteValue.map_neg] at h2
    rw [h1]
    rcases le_total (v (a + b)) (v b) with hle | hle
    · exfalso
      have := h2.trans (max_le hle le_rfl)
      linarith
    · exact h2.trans (max_le le_rfl hle)

theorem abv_sum_lt_of_forall_lt {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L) {M : ℝ} (hM : 0 < M)
    (hf : ∀ x ∈ s, v (f x) < M) : v (∑ x ∈ s, f x) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : v (f a) < M := hf a (Finset.mem_insert_self a s)
    have hs' : v (∑ x ∈ s, f x) < M := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact (hv (f a) (∑ x ∈ s, f x)).trans_lt (max_lt ha' hs')

theorem abv_sum_le_of_forall_le {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, v (f x) ≤ M) : v (∑ x ∈ s, f x) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : v (f a) ≤ M := hf a (Finset.mem_insert_self a s)
    have hs' : v (∑ x ∈ s, f x) ≤ M := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact (hv (f a) (∑ x ∈ s, f x)).trans (max_le ha' hs')

/-- **Gauss's content lemma** for any nonarchimedean absolute value `v` on a field `L`:
the Gauss norm is multiplicative on `L[X]`. -/
theorem gaussNorm_mul {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) (p q : L[X]) :
    gaussNorm v (p * q) = gaussNorm v p * gaussNorm v q := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gaussNorm_zero]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [gaussNorm_zero]
  have hp0 : 0 < gaussNorm v p := gaussNorm_pos_of_ne_zero v hp
  have hq0 : 0 < gaussNorm v q := gaussNorm_pos_of_ne_zero v hq
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro k
    rw [coeff_mul]
    refine abv_sum_le_of_forall_le hv _ _ (by positivity) fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul (abv_coeff_le_gaussNorm v p x.1) (abv_coeff_le_gaussNorm v q x.2)
      (v.nonneg _) hp0.le
  · obtain ⟨i₀, hi₀_eq, hi₀_min⟩ := exists_least_coeff_eq_gaussNorm v p
    obtain ⟨j₀, hj₀_eq, hj₀_min⟩ := exists_least_coeff_eq_gaussNorm v q
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
    have hcoeff : (p * q).coeff (i₀ + j₀) =
        p.coeff i₀ * q.coeff j₀ +
          ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), p.coeff x.1 * q.coeff x.2 := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : v (p.coeff i₀ * q.coeff j₀) = gaussNorm v p * gaussNorm v q := by
      rw [map_mul, hi₀_eq, hj₀_eq]
    have hrest : v (∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        p.coeff x.1 * q.coeff x.2) < v (p.coeff i₀ * q.coeff j₀) := by
      rw [hmain]
      refine abv_sum_lt_of_forall_lt hv _ _ (by positivity) fun x hx => ?_
      have hne : x ≠ (i₀, j₀) := Finset.ne_of_mem_erase hx
      have hsum : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hlt : x.1 < i₀ ∨ x.2 < j₀ := by
        by_contra! hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [map_mul]
      rcases hlt with hx1 | hx2
      · have h1 := hi₀_min x.1 hx1
        have h2 := abv_coeff_le_gaussNorm v q x.2
        have h3 := v.nonneg (p.coeff x.1)
        have h4 := v.nonneg (q.coeff x.2)
        nlinarith
      · have h1 := abv_coeff_le_gaussNorm v p x.1
        have h2 := hj₀_min x.2 hx2
        have h3 := v.nonneg (p.coeff x.1)
        have h4 := v.nonneg (q.coeff x.2)
        nlinarith
    have heq : v ((p * q).coeff (i₀ + j₀)) = gaussNorm v p * gaussNorm v q := by
      rw [hcoeff, abv_add_eq_left_of_lt hv hrest, hmain]
    exact heq ▸ abv_coeff_le_gaussNorm v (p * q) (i₀ + j₀)

theorem gaussNorm_prod {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} (s : Finset ι) (f : ι → L[X]) :
    gaussNorm v (∏ i ∈ s, f i) = ∏ i ∈ s, gaussNorm v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNorm_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, gaussNorm_mul hv, ih]

theorem gaussNorm_X_sub_C (v : AbsoluteValue L ℝ) (a : L) :
    gaussNorm v (X - C a) = max (v a) 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff]
    intro i
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [coeff_X]
  · refine max_le ?_ ?_
    · have h0 := abv_coeff_le_gaussNorm v (X - C a) 0
      simpa [coeff_X, coeff_C] using h0
    · have h1 := abv_coeff_le_gaussNorm v (X - C a) 1
      simpa [coeff_X, coeff_C] using h1

theorem gaussNorm_le_of_monic_dvd {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {p q : L[X]} (hp : p.Monic) (hq : q.Monic) (h : q ∣ p) :
    gaussNorm v q ≤ gaussNorm v p := by
  obtain ⟨r, rfl⟩ := h
  have hr : r.Monic := hq.of_mul_monic_left hp
  rw [gaussNorm_mul hv]
  have h1 : 1 ≤ gaussNorm v r := one_le_gaussNorm_of_monic v hr
  have h0 : 0 ≤ gaussNorm v q := gaussNorm_nonneg v q
  nlinarith

/-- **Nonarchimedean product bound.** If `∏ i, (X - C (y i))` divides a monic polynomial `P`,
then `∏ i, max (v (y i)) 1 ≤ ⨆ j, v (P.coeff j)`. -/
theorem prod_max_abv_le_gaussNorm_of_dvd {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {ι : Type*} [Fintype ι] {y : ι → L} {P : L[X]} (hP : P.Monic)
    (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, max (v (y i)) 1 ≤ ⨆ j : Fin (P.natDegree + 1), v (P.coeff j) := by
  have hQ : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  calc ∏ i, max (v (y i)) 1
      = ∏ i, gaussNorm v (X - C (y i)) :=
        Finset.prod_congr rfl fun i _ => (gaussNorm_X_sub_C v (y i)).symm
    _ = gaussNorm v (∏ i, (X - C (y i))) := (gaussNorm_prod hv _ _).symm
    _ ≤ gaussNorm v P := gaussNorm_le_of_monic_dvd hv hP hQ hdvd

end GaussLemma

/-! ## Section 2: Archimedean Product Bound via Mahler Measure -/

section ArchimedeanProduct

variable {L : Type*} [Field L]

theorem mahlerMeasure_prod_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_mul, ih]

/-- **Archimedean product bound.** If `∏ i, (X - C (y i))` divides a monic polynomial `P ∈ L[X]`,
then for every complex embedding `φ : L →+* ℂ`,
`∏ i, max ‖φ (y i)‖ 1 ≤ √(deg P + 1) * sup_j ‖φ (P.coeff j)‖`. -/
theorem prod_max_norm_le_sqrt_mul_iSup_of_dvd (φ : L →+* ℂ)
    {ι : Type*} [Fintype ι] {y : ι → L} {P : L[X]} (hP : P.Monic)
    (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, max ‖φ (y i)‖ 1 ≤
      √((P.natDegree : ℝ) + 1) * ⨆ j : Fin (P.natDegree + 1), ‖φ (P.coeff j)‖ := by
  set Q : L[X] := ∏ i, (X - C (y i))
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hmapQ : Q.map φ = ∏ i, (X - C (φ (y i))) := by
    simp [Q, Polynomial.map_prod]
  have h1 : ∏ i, max ‖φ (y i)‖ 1 ≤ (Q.map φ).mahlerMeasure := by
    rw [hmapQ, mahlerMeasure_prod_complex]
    gcongr with i _
    have hroot : (X - C (φ (y i))).eval (φ (y i)) = 0 := by simp
    have hle := max_norm_root_le_mahlerMeasure (RingHom.id ℂ) (monic_X_sub_C (φ (y i))) hroot
    simpa using hle
  have h2 : (Q.map φ).mahlerMeasure ≤ (P.map φ).mahlerMeasure :=
    mahlerMeasure_le_of_monic_dvd (hQ.map φ) (hP.map φ) (Polynomial.map_dvd φ hdvd)
  exact h1.trans (h2.trans (mahlerMeasure_map_le_sqrt_mul_iSup φ hP))

end ArchimedeanProduct

/-! ## Section 3: Global Product Assembly on a Number Field -/

section GlobalProduct

open Height AdmissibleAbsValues NumberField

variable {L : Type*} [Field L] [NumberField L]

/-- Abstract global product assembly over all places of `L`:
if `∏ i, max (v (y i)) 1 ≤ s * ⨆ j, v (c j)` at every archimedean place and
`∏ i, max (v (y i)) 1 ≤ ⨆ j, v (c j)` at every nonarchimedean place, then
`∏ i, H_L(y i) ≤ s ^ [L:ℚ] * H_L(c)`. -/
theorem prod_mulHeight₁_le_of_local {ι κ : Type*} [Fintype ι] [Finite κ]
    {c : κ → L} (hc : c ≠ 0) (y : ι → L) {s : ℝ} (hs : 0 ≤ s)
    (harch : ∀ v ∈ archAbsVal (K := L), ∏ i, max (v (y i)) 1 ≤ s * ⨆ j, v (c j))
    (hnon : ∀ v ∈ nonarchAbsVal (K := L), ∏ i, max (v (y i)) 1 ≤ ⨆ j, v (c j)) :
    ∏ i, mulHeight₁ (y i) ≤ s ^ totalWeight L * mulHeight c := by
  simp only [Height.mulHeight₁_eq]
  rw [Finset.prod_mul_distrib,
    ← finprod_prod_comm _ _ (fun i _ => hasFiniteMulSupport_max_nonarch (y i)),
    Height.mulHeight_eq hc, ← mul_assoc]
  have hArchEq : ∏ i, (archAbsVal.map fun v => max (v (y i)) 1).prod =
      (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod := by
    rw [Finset.prod_eq_multiset_prod]
    exact Multiset.prod_map_prod_map _ _
  rw [hArchEq]
  have hA : (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod ≤
      s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
    calc (archAbsVal.map fun v => ∏ i, max (v (y i)) 1).prod
        ≤ (archAbsVal.map fun v => s * ⨆ j, v (c j)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) harch
      _ = s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hfin : (fun v : nonarchAbsVal (K := L) => ∏ i, max (v.val (y i)) 1).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun i => hasFiniteMulSupport_max_nonarch (y i)) _
  have hB : (∏ᶠ v : nonarchAbsVal (K := L), ∏ i, max (v.val (y i)) 1) ≤
      ∏ᶠ v : nonarchAbsVal (K := L), ⨆ j, v.val (c j) :=
    finprod_le_finprod₀ hfin (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      (hasFiniteMulSupport_iSup_nonarch hc) fun v => hnon v.val v.prop
  have h0 : 0 ≤ ∏ᶠ v : nonarchAbsVal (K := L), ∏ i, max (v.val (y i)) 1 :=
    finprod_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have h1 : 0 ≤ s ^ totalWeight L * (archAbsVal.map fun v => ⨆ j, v (c j)).prod := by
    have := Multiset.prod_map_nonneg (s := archAbsVal (K := L))
      (f := fun v => ⨆ j, v (c j)) fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _
    positivity
  exact mul_le_mul hA hB h0 h1

/-- Multiplicative Mahler product bound on a number field `L`: if `∏ i, (X - C (y i)) ∣ P`
with `P ∈ L[X]` monic, then `∏ i, H_L(y i) ≤ √(deg P + 1) ^ [L:ℚ] * H_L(coeffs P)`. -/
theorem prod_mulHeight₁_le_of_prod_linear_dvd {ι : Type*} [Fintype ι] {y : ι → L}
    {P : L[X]} (hP : P.Monic) (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∏ i, mulHeight₁ (y i) ≤
      √((P.natDegree : ℝ) + 1) ^ totalWeight L *
        mulHeight (fun j : Fin (P.natDegree + 1) => P.coeff j) := by
  refine prod_mulHeight₁_le_of_local (coeffVec_ne_zero hP) y (Real.sqrt_nonneg _) ?_ ?_
  · intro v hv
    have hv' : IsInfinitePlace v := mem_multisetInfinitePlace.mp hv
    obtain ⟨φ, rfl⟩ := hv'
    simp only [place_apply]
    exact prod_max_norm_le_sqrt_mul_iSup_of_dvd φ hP hdvd
  · intro v hv
    exact prod_max_abv_le_gaussNorm_of_dvd (isNonarchimedean v hv) hP hdvd

/-- Logarithmic Mahler product bound on a number field `L`: if `∏ i, (X - C (y i)) ∣ P`
with `P ∈ L[X]` monic, then
`∑ i, genuineWeilHeight L (y i) ≤ genuineProjHeight L (coeffs P) + ½ log(deg P + 1)`. -/
theorem sum_genuineWeilHeight_le_of_prod_linear_dvd {ι : Type*} [Fintype ι] {y : ι → L}
    {P : L[X]} (hP : P.Monic) (hdvd : (∏ i, (X - C (y i))) ∣ P) :
    ∑ i, genuineWeilHeight L (y i) ≤
      genuineProjHeight L (fun j : Fin (P.natDegree + 1) => P.coeff j) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hT : (totalWeight L : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast totalWeight_eq_finrank L
  have h := prod_mulHeight₁_le_of_prod_linear_dvd hP hdvd
  have hpos : 0 < ∏ i, mulHeight₁ (y i) := Finset.prod_pos fun i _ => mulHeight₁_pos (y i)
  have hlog := Real.log_le_log hpos h
  rw [Real.log_prod (fun i _ => (mulHeight₁_pos (y i)).ne'),
    Real.log_mul (by positivity) (mulHeight_ne_zero _),
    Real.log_pow, Real.log_sqrt (by positivity), hT] at hlog
  simp only [genuineWeilHeight, genuineProjHeight, ← Finset.sum_div,
    logHeight₁_eq_log_mulHeight₁, logHeight_eq_log_mulHeight]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end GlobalProduct

/-! ## Section 4: Splitting of `charpoly_K(x)` over a Splitting Field `L` -/

section CharpolySplitting

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [FiniteDimensional K F]

/-- The canonical `L`-algebra map `L ⊗[K] F →ₐ[L] ((F →ₐ[K] L) → L)` sending `l ⊗ y` to
`τ ↦ l * τ y`. -/
noncomputable def baseChangeHomPiAlgHom : L ⊗[K] F →ₐ[L] ((F →ₐ[K] L) → L) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId L ((F →ₐ[K] L) → L))
    { toFun := fun y τ => τ y
      map_one' := funext fun τ => map_one τ
      map_mul' := fun a b => funext fun τ => map_mul τ a b
      map_zero' := funext fun τ => map_zero τ
      map_add' := fun a b => funext fun τ => map_add τ a b
      commutes' := fun r => funext fun τ => τ.commutes r }
    (fun _ _ => Commute.all _ _)

omit [FiniteDimensional K F] in
@[simp]
theorem baseChangeHomPiAlgHom_tmul (l : L) (y : F) (τ : F →ₐ[K] L) :
    baseChangeHomPiAlgHom (K := K) (F := F) (L := L) (l ⊗ₜ[K] y) τ = l * τ y := by
  simp [baseChangeHomPiAlgHom]

/-- When `L` admits `[F:K]` distinct `K`-algebra homomorphisms from `F`, the base-change algebra
`L ⊗[K] F` splits as the product `L`-algebra `(F →ₐ[K] L) → L`. -/
noncomputable def baseChangeEquivPiAlgHom [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) :
    L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L) := by
  classical
  let Φ := baseChangeHomPiAlgHom (K := K) (F := F) (L := L)
  have hΦ_tmul : ∀ (l : L) (y : F) (τ : F →ₐ[K] L), Φ (l ⊗ₜ[K] y) τ = l * τ y :=
    baseChangeHomPiAlgHom_tmul
  -- Prove surjectivity via Dedekind's linear independence of algebra homomorphisms.
  have hsurj : Function.Surjective Φ := by
    let b := Module.Free.chooseBasis K F
    let ι := Module.Free.ChooseBasisIndex K F
    have hcard_eq : Fintype.card (F →ₐ[K] L) = Fintype.card ι := by
      rw [hcard, ← Module.finrank_eq_card_basis b]
    let e : (F →ₐ[K] L) ≃ ι := Fintype.equivOfCardEq hcard_eq
    let A : Matrix (F →ₐ[K] L) (F →ₐ[K] L) L := Matrix.of fun τ σ => τ (b (e σ))
    have hinjT : Function.Injective A.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hlin : ∑ τ : F →ₐ[K] L, c τ • τ.toLinearMap = (0 : F →ₗ[K] L) := by
        apply b.ext
        intro i
        have hσ := congrFun hc (e.symm i)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          A, Matrix.of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hσ
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          smul_eq_mul, LinearMap.zero_apply]
        simpa [mul_comm] using hσ
      have hli := Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K F L)
      funext τ
      exact hli c hlin τ
    have hdetT : IsUnit A.transpose.det := by
      rw [isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have : v = 0 := hinjT (by rw [Matrix.mulVecLin_apply, map_zero]; exact hv)
      exact hv0 this
    have hdetA : IsUnit A.det := by
      rw [← Matrix.det_transpose]
      exact hdetT
    intro v
    let w : (F →ₐ[K] L) → L := A⁻¹.mulVec v
    refine ⟨∑ σ : F →ₐ[K] L, w σ ⊗ₜ[K] b (e σ), ?_⟩
    funext τ
    rw [map_sum, Finset.sum_apply]
    have hmul : A.mulVec w = v := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA]
    calc ∑ σ : F →ₐ[K] L, Φ (w σ ⊗ₜ[K] b (e σ)) τ
        = ∑ σ : F →ₐ[K] L, A τ σ * w σ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hΦ_tmul, mul_comm]
          rfl
      _ = (A.mulVec w) τ := rfl
      _ = v τ := congrFun hmul τ
  have hfin : Module.finrank L (L ⊗[K] F) = Module.finrank L ((F →ₐ[K] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, hcard]
  have hbij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  exact AlgEquiv.ofBijective Φ hbij

/-- Under the base-change equivalence, `1 ⊗ x` maps to the tuple of conjugates `(τ x)_τ`. -/
theorem baseChangeEquivPiAlgHom_one_tmul [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) (x : F) (τ : F →ₐ[K] L) :
    baseChangeEquivPiAlgHom hcard ((1 : L) ⊗ₜ[K] x) τ = τ x := by
  change baseChangeHomPiAlgHom (K := K) (F := F) (L := L) ((1 : L) ⊗ₜ[K] x) τ = τ x
  simp

/-- Over a field `L` admitting `[F:K]` distinct `K`-embeddings of `F`, the characteristic
polynomial of `x ∈ F` over `K` splits over `L` as `∏_{τ : F →ₐ[K] L} (X - C (τ x))`. -/
theorem charpoly_map_eq_prod_algHom [Fintype (F →ₐ[K] L)]
    (hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F) (x : F) :
    (Algebra.lmul K F x).charpoly.map (algebraMap K L) =
      ∏ τ : F →ₐ[K] L, (X - C (τ x)) := by
  classical
  let e : L ⊗[K] F ≃ₐ[L] ((F →ₐ[K] L) → L) := baseChangeEquivPiAlgHom hcard
  have h1 : (Algebra.lmul K F x).charpoly.map (algebraMap K L) =
      (Algebra.lmul L (L ⊗[K] F) ((1 : L) ⊗ₜ[K] x)).charpoly :=
    (EtaleNorm.charpoly_baseChange K L x).symm
  have h2 : (Algebra.lmul L (L ⊗[K] F) ((1 : L) ⊗ₜ[K] x)).charpoly =
      (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)).charpoly := by
    rw [← e.toLinearEquiv.charpoly_conj]
    congr 1
    refine LinearMap.ext fun v => funext fun τ => ?_
    change e (((1 : L) ⊗ₜ[K] x) * e.symm v) τ = τ x * v τ
    rw [map_mul, e.apply_symm_apply]
    exact congrArg (· * v τ) (baseChangeEquivPiAlgHom_one_tmul hcard x τ)
  have h3 : (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)).charpoly =
      ∏ τ : F →ₐ[K] L, (X - C (τ x)) := by
    let b := Pi.basisFun L (F →ₐ[K] L)
    rw [← LinearMap.charpoly_toMatrix _ b]
    have hmat : LinearMap.toMatrix b b (Algebra.lmul L ((F →ₐ[K] L) → L) (fun τ => τ x)) =
        Matrix.diagonal (fun τ => τ x) := by
      ext τ σ
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr,
        Matrix.diagonal_apply]
      change τ x * (Pi.single (M := fun _ : F →ₐ[K] L => L) σ (1 : L)) τ =
        if τ = σ then τ x else 0
      by_cases h : τ = σ
      · subst h; simp
      · simp [h]
    rw [hmat, Matrix.charpoly_diagonal]
  rw [h1, h2, h3]

end CharpolySplitting

/-! ## Section 5: Main Degree-`[F:K]` and Degree-4 Mahler Lift Inequalities -/

section MahlerDegreeBounds

open Module

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

omit [NumberField K] in
/-- Every `K`-algebra embedding `τ : F →ₐ[K] L` between number fields preserves the absolute
logarithmic Weil height. -/
theorem genuineWeilHeight_algHom {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (τ : F →ₐ[K] L) (x : F) :
    genuineWeilHeight L (τ x) = genuineWeilHeight F x := by
  let : Algebra F L := τ.toRingHom.toAlgebra
  exact genuineWeilHeight_algebraMap (K := F) (F := L) x

/-- **Full degree-`[F:K]` Mahler-measure bound for any monic multiple of `χ_{F/K}(x)`.**
If `P ∈ K[X]` is monic and `(Algebra.lmul K F x).charpoly ∣ P`, then
`[F:K] * h(x) ≤ h(coeffs of P) + ½ log(deg P + 1)`. -/
theorem finrank_mul_genuineWeilHeight_le_of_charpoly_dvd {P : K[X]} (hP : P.Monic) {x : F}
    (hdvd : (Algebra.lmul K F x).charpoly ∣ P) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F x ≤
      genuineProjHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) +
        (1 / 2) * Real.log ((P.natDegree : ℝ) + 1) := by
  classical
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let pb : PowerBasis K F := Field.powerBasisOfFiniteOfSeparable K F
  let L := (minpoly K pb.gen).SplittingField
  have : FiniteDimensional K L :=
    Polynomial.IsSplittingField.finiteDimensional L (minpoly K pb.gen)
  have : NumberField L := NumberField.of_module_finite K L
  let : Fintype (F →ₐ[K] L) := PowerBasis.AlgHom.fintype pb
  have hsplits : ((minpoly K pb.gen).map (algebraMap K L)).Splits :=
    Polynomial.SplittingField.splits (minpoly K pb.gen)
  have hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F := by
    rw [Fintype.card_eq_nat_card,
      AlgHom.natCard_of_powerBasis pb (Algebra.IsSeparable.isSeparable K pb.gen) hsplits,
      pb.finrank]
  set PL : L[X] := P.map (algebraMap K L)
  have hPL : PL.Monic := hP.map (algebraMap K L)
  have hdeg : PL.natDegree = P.natDegree := hP.natDegree_map (algebraMap K L)
  have hdvdL : (∏ τ : F →ₐ[K] L, (X - C (τ x))) ∣ PL := by
    rw [← charpoly_map_eq_prod_algHom hcard x]
    exact Polynomial.map_dvd (algebraMap K L) hdvd
  have hL := sum_genuineWeilHeight_le_of_prod_linear_dvd hPL hdvdL
  have hlhs : ∑ τ : F →ₐ[K] L, genuineWeilHeight L (τ x) =
      (Module.finrank K F : ℝ) * genuineWeilHeight F x := by
    calc ∑ τ : F →ₐ[K] L, genuineWeilHeight L (τ x)
        = ∑ _τ : F →ₐ[K] L, genuineWeilHeight F x :=
          Finset.sum_congr rfl fun τ _ => genuineWeilHeight_algHom τ x
      _ = (Fintype.card (F →ₐ[K] L) : ℝ) * genuineWeilHeight F x := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Module.finrank K F : ℝ) * genuineWeilHeight F x := by rw [hcard]
  have hco : Height.logHeight (fun j : Fin (PL.natDegree + 1) => PL.coeff j) =
      Height.logHeight (fun i : Fin (P.natDegree + 1) => algebraMap K L (P.coeff i)) := by
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
    funext i
    simp [PL, coeff_map]
  have hrhs : genuineProjHeight L (fun j : Fin (PL.natDegree + 1) => PL.coeff j) =
      genuineProjHeight K (fun i : Fin (P.natDegree + 1) => P.coeff i) := by
    rw [← genuineProjHeight_algebraMap (K := K) (F := L)]
    simp only [genuineProjHeight, hco]
  rw [hlhs, hrhs, hdeg] at hL
  exact hL

/-- Helper: the leading coefficient `1` of a monic polynomial contributes `0` to the sum of
Weil heights of all coefficients. -/
theorem genuineWeilHeight_one (K : Type*) [Field K] [NumberField K] :
    genuineWeilHeight K (1 : K) = 0 := by
  simp [genuineWeilHeight]

/-- Sum of Weil heights over all `m + 1` coefficients of a monic polynomial equals the sum over
the `m` nonleading coefficients. -/
theorem sum_genuineWeilHeight_coeffs_eq_nonleading {P : K[X]} (hP : P.Monic) :
    ∑ i : Fin (P.natDegree + 1), genuineWeilHeight K (P.coeff i) =
      ∑ i : Fin P.natDegree, genuineWeilHeight K (P.coeff i) := by
  rw [Fin.sum_univ_castSucc]
  simp [hP.coeff_natDegree, genuineWeilHeight_one]

/-- **Full degree-`[F:K]` Mahler bound directly for the characteristic polynomial `χ_{F/K}(x)`**,
both in projective-height form and in sum-of-coefficient-heights form. -/
theorem finrank_mul_genuineWeilHeight_le_charpoly (x : F) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F x ≤
        genuineProjHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
            (Algebra.lmul K F x).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) ∧
      genuineProjHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
            (Algebra.lmul K F x).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K F x).charpoly.natDegree,
          genuineWeilHeight K ((Algebra.lmul K F x).charpoly.coeff i) := by
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hdeg : (Algebra.lmul K F x).charpoly.natDegree = Module.finrank K F :=
    LinearMap.charpoly_natDegree _
  have hmonic : (Algebra.lmul K F x).charpoly.Monic := LinearMap.charpoly_monic _
  refine ⟨?_, ?_⟩
  · have h := finrank_mul_genuineWeilHeight_le_of_charpoly_dvd hmonic dvd_rfl
    exact h.trans_eq (by rw [hdeg])
  · rw [← sum_genuineWeilHeight_coeffs_eq_nonleading hmonic]
    exact genuineProjHeight_le_sum _

/-- **Full general-degree Lemma 5.1 (arbitrary-lift height bound).**
For any finite extension of number fields `F / K` and any arbitrary lift `X ∈ K ⊗[ℚ] F` of
`x = π X`, letting `P = det(U - mult_X) ∈ K[U]` of degree `m = [F:ℚ]`:
`[F:K] * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`. -/
theorem arbitraryLift_height_bound_full (X : K ⊗[ℚ] F) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F (piMul K F X) ≤
        genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) ∧
      genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
          genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = Module.finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hmonic : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.Monic := LinearMap.charpoly_monic _
  refine ⟨?_, ?_⟩
  · have h := finrank_mul_genuineWeilHeight_le_of_charpoly_dvd hmonic (charpoly_dvd_charpoly_lift X)
    exact h.trans_eq (by rw [hdeg])
  · rw [← sum_genuineWeilHeight_coeffs_eq_nonleading hmonic]
    exact genuineProjHeight_le_sum _

/-- Sum-of-heights form of the general-degree arbitrary-lift bound:
`[F:K] * h(π X) ≤ ∑_{j=0}^{m-1} h(c_j) + ½ log(m + 1)`. -/
theorem arbitraryLift_height_bound_full_sum (X : K ⊗[ℚ] F) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F (piMul K F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := arbitraryLift_height_bound_full X
  linarith

/-- **Paper Lemma 5.1 (degree-4 specialization).**
When `[F:K] = 4`, for any arbitrary lift `X ∈ K ⊗[ℚ] F` of `x = π X` with
`P = det(U - mult_X) = U^m + c₁ U^{m-1} + ⋯ + c_m ∈ K[U]` (`m = [F:ℚ]`):
`4 * h(x) ≤ h(1 : c₁ : ⋯ : c_m) + ½ log(m + 1) ≤ ∑_{j=1}^m h(c_j) + ½ log(m + 1)`. -/
theorem lemma_5_1_degree_four (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F) :
    (4 : ℝ) * genuineWeilHeight F (piMul K F X) ≤
        genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
          (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) ∧
      genuineProjHeight K (fun i : Fin ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree + 1) =>
            (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
        ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
          genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) := by
  have h := arbitraryLift_height_bound_full X
  rw [hdeg4] at h
  simpa using h

/-- **Paper Lemma 5.1 (degree-4 specialization, combined sum form).** -/
theorem lemma_5_1_degree_four_sum (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F) :
    (4 : ℝ) * genuineWeilHeight F (piMul K F X) ≤
      ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := lemma_5_1_degree_four hdeg4 X
  linarith

/-- Coefficient vector `(c_0, c_1, …, c_n)` (including leading `c_n = 1`) of the relative
characteristic polynomial `χ_{F/K}(x)`. -/
noncomputable def charpolyCoeffs (K : Type*) {F : Type*} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (x : F) : Fin (Module.finrank K F + 1) → K :=
  fun i => (Algebra.lmul K F x).charpoly.coeff i

/-- Full degree-`[F:K]` Mahler bound stated directly with `charpolyCoeffs K x`, both in
projective-height form and in sum-of-nonleading-coefficient-heights form. -/
theorem finrank_mul_genuineWeilHeight_le_charpolyCoeffs (x : F) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F x ≤
        genuineProjHeight K (charpolyCoeffs K x) +
          (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) ∧
      genuineProjHeight K (charpolyCoeffs K x) ≤
        ∑ i : Fin (Module.finrank K F),
          genuineWeilHeight K ((Algebra.lmul K F x).charpoly.coeff i) := by
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hdeg : (Algebra.lmul K F x).charpoly.natDegree = Module.finrank K F :=
    LinearMap.charpoly_natDegree _
  have ⟨h1, h2⟩ := finrank_mul_genuineWeilHeight_le_charpoly (K := K) x
  have hproj : genuineProjHeight K (fun i : Fin ((Algebra.lmul K F x).charpoly.natDegree + 1) =>
        (Algebra.lmul K F x).charpoly.coeff i) =
      genuineProjHeight K (charpolyCoeffs K x) := by
    simp only [genuineProjHeight]
    congr 1
    rw [← Height.logHeight_comp_equiv (finCongr (congrArg (· + 1) hdeg))]
    congr 1
  have hsum : ∑ i : Fin (Algebra.lmul K F x).charpoly.natDegree,
        genuineWeilHeight K ((Algebra.lmul K F x).charpoly.coeff i) =
      ∑ i : Fin (Module.finrank K F),
        genuineWeilHeight K ((Algebra.lmul K F x).charpoly.coeff i) :=
    Fintype.sum_equiv (finCongr hdeg) _ _ fun _ => rfl
  rw [hproj] at h1 h2
  rw [hsum] at h2
  exact ⟨h1, h2⟩

/-- Combined sum-of-heights form directly for `χ_{F/K}(x)`. -/
theorem finrank_mul_genuineWeilHeight_le_charpoly_sum (x : F) :
    (Module.finrank K F : ℝ) * genuineWeilHeight F x ≤
      ∑ i : Fin (Module.finrank K F),
        genuineWeilHeight K ((Algebra.lmul K F x).charpoly.coeff i) +
        (1 / 2) * Real.log ((Module.finrank K F : ℝ) + 1) := by
  have ⟨h1, h2⟩ := finrank_mul_genuineWeilHeight_le_charpolyCoeffs (K := K) x
  linarith

/-- **Paper Lemma 5.1 instantiated directly on a `GenuineTotallyReal` base `K` and
`GenuineMarkedCarrier` quartic extension `E.F / K.carrier`.** -/
theorem lemma_5_1_genuineMarkedCarrier (K : TotallyRealField) (hK : GenuineTotallyReal K)
    (E : MarkedCarrier K) (hE : GenuineMarkedCarrier K E) :
    letI := hK.isNumberField
    letI := hE.isNumberFieldF
    ∀ X : K.carrier ⊗[ℚ] E.F,
      (4 : ℝ) * genuineWeilHeight E.F (piMul K.carrier E.F X) ≤
          genuineProjHeight K.carrier
              (fun i : Fin ((Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.natDegree + 1) =>
                (Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.coeff i) +
            (1 / 2) * Real.log ((Module.finrank ℚ E.F : ℝ) + 1) ∧
        genuineProjHeight K.carrier
              (fun i : Fin ((Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.natDegree + 1) =>
                (Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.coeff i) ≤
          ∑ i : Fin (Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.natDegree,
            genuineWeilHeight K.carrier
              ((Algebra.lmul K.carrier (K.carrier ⊗[ℚ] E.F) X).charpoly.coeff i) := by
  let := hK.isNumberField
  let := hE.isNumberFieldF
  exact fun X => lemma_5_1_degree_four hE.degF_over_K X

/-- **Exact §6.1 constant `C₁` deduction from Lemma 5.1 (degree-4).**
When `[F:K] = 4` and each of the `m = [F:ℚ]` nonleading coefficients of `det(U - mult_X)` has
Weil height at most `B`, then `h(π X) ≤ (1 / 4) * (m * B + ½ log(m + 1))`. -/
theorem height_le_quarter_of_coeff_bound (hdeg4 : Module.finrank K F = 4) (X : K ⊗[ℚ] F)
    {B : ℝ}
    (hB : ∀ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
      genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤ B) :
    genuineWeilHeight F (piMul K F X) ≤
      (1 / 4) * ((Module.finrank ℚ F : ℝ) * B +
        (1 / 2) * Real.log ((Module.finrank ℚ F : ℝ) + 1)) := by
  have hdeg : (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree = Module.finrank ℚ F := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]
  have hsum : ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
        genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i) ≤
      (Module.finrank ℚ F : ℝ) * B := by
    calc ∑ i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree,
            genuineWeilHeight K ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.coeff i)
        ≤ ∑ _i : Fin (Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree, B :=
          Finset.sum_le_sum fun i _ => hB i
      _ = ((Algebra.lmul K (K ⊗[ℚ] F) X).charpoly.natDegree : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Module.finrank ℚ F : ℝ) * B := by rw [hdeg]
  have hmain := lemma_5_1_degree_four_sum hdeg4 X
  linarith

end MahlerDegreeBounds

end TotallyRealH10.Wave5_MahlerDegreeFour

#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.gaussNorm_mul
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.prod_max_abv_le_gaussNorm_of_dvd
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.prod_max_norm_le_sqrt_mul_iSup_of_dvd
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.sum_genuineWeilHeight_le_of_prod_linear_dvd
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.charpoly_map_eq_prod_algHom
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.finrank_mul_genuineWeilHeight_le_of_charpoly_dvd
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.finrank_mul_genuineWeilHeight_le_charpoly
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.finrank_mul_genuineWeilHeight_le_charpolyCoeffs
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.finrank_mul_genuineWeilHeight_le_charpoly_sum
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.arbitraryLift_height_bound_full
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.arbitraryLift_height_bound_full_sum
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.lemma_5_1_degree_four
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.lemma_5_1_degree_four_sum
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.lemma_5_1_genuineMarkedCarrier
#print axioms TotallyRealH10.Wave5_MahlerDegreeFour.height_le_quarter_of_coeff_bound
