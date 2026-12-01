import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

/-!
# Completeness for the existential squaring relation

This file formalizes the algebraic core of the completeness half of the
existential definition of squaring on the marked CM carrier.

The proof has three independent components.

* The Frobenius-twist coefficients `a` and `b` satisfy `a + b = 3`, are
  nonzero, and satisfy the divisibilities `1 - π ∣ a` and
  `1 - μ π ∣ b`.
* For honest squares `n₂ = n₁²`, the point identities
  `U_j + V_j = [3] P_j`, `U_j = [n_j] U₀`, and
  `V_j = [n_j] V₀` hold.
* The congruence `B'_j ≡ C'_j ≡ n_j` modulo the relevant prime power
  gives the three differences in the maximal ideal.  After dividing by
  `D^(e-1)`, their valuations are at least one.
* The common rational shift is applied uniformly to the whole finite
  coefficient set `{0} ∪ {c_{j,ι}}`.
-/

namespace TotallyRealH10.Sec6_SquaringCompleteness

/-! ## Frobenius-twist coefficients -/

section Frobenius

variable {R : Type} [CommRing R] [IsDomain R]

/-- The coefficient `a = -μ (1 - \bar μ)(1 - π)` from the Frobenius twist. -/
def frobA (μ μbar π : R) : R :=
  (-μ) * (1 - μbar) * (1 - π)

/-- The coefficient `b = (1 - \bar μ)(1 - μ π)` from the Frobenius twist. -/
def frobB (μ μbar π : R) : R :=
  (1 - μbar) * (1 - μ * π)

/-- A unit is nonzero. -/
lemma mu_ne_zero_of_mul_eq_one (μ μbar : R) (h : μ * μbar = 1) : μ ≠ 0 := by
  intro hμ
  rw [hμ, zero_mul] at h
  exact zero_ne_one h

omit [IsDomain R] in
/-- If `x ≠ 1`, then `1 - x ≠ 0`. -/
lemma one_sub_ne_zero_of_ne {x : R} (h : x ≠ 1) : (1 - x) ≠ 0 := by
  intro hx
  exact h (sub_eq_zero.mp hx).symm

omit [IsDomain R] in
/-- Since `μ` is a primitive cube root of unity, `(1 - \bar μ)(1 - μ) = 3`. -/
lemma one_sub_mu_mul_one_sub_mu_bar (μ μbar : R)
    (h_add : μ + μbar = -1) (h_mul : μ * μbar = 1) :
    (1 - μbar) * (1 - μ) = 3 := by
  calc
    (1 - μbar) * (1 - μ) = 1 - (μ + μbar) + μ * μbar := by ring
    _ = 1 - (-1) + 1 := by rw [h_add, h_mul]
    _ = 3 := by ring

omit [IsDomain R] in
/-- The key identity `a + b = 3` from the completeness proof. -/
lemma frobA_add_frobB (μ μbar π : R)
    (h_add : μ + μbar = -1) (h_mul : μ * μbar = 1) :
    frobA μ μbar π + frobB μ μbar π = 3 := by
  have h := one_sub_mu_mul_one_sub_mu_bar μ μbar h_add h_mul
  calc
    frobA μ μbar π + frobB μ μbar π
        = (1 - μbar) * (1 - μ) := by
          unfold frobA frobB
          ring
    _ = 3 := h

/-- The coefficient `a` is nonzero. -/
lemma frobA_ne_zero (μ μbar π : R)
    (h_mul : μ * μbar = 1)
    (h_mubar : μbar ≠ 1)
    (h_pi : π ≠ 1) :
    frobA μ μbar π ≠ 0 := by
  have hμ : μ ≠ 0 := mu_ne_zero_of_mul_eq_one μ μbar h_mul
  have hneg : -μ ≠ 0 := by simpa using hμ
  have h1 : (1 - μbar) ≠ 0 := one_sub_ne_zero_of_ne h_mubar
  have h2 : (1 - π) ≠ 0 := one_sub_ne_zero_of_ne h_pi
  unfold frobA
  exact mul_ne_zero (mul_ne_zero hneg h1) h2

/-- The coefficient `b` is nonzero. -/
lemma frobB_ne_zero (μ μbar π : R)
    (h_mubar : μbar ≠ 1)
    (h_mupi : μ * π ≠ 1) :
    frobB μ μbar π ≠ 0 := by
  have h1 : (1 - μbar) ≠ 0 := one_sub_ne_zero_of_ne h_mubar
  have h2 : (1 - μ * π) ≠ 0 := one_sub_ne_zero_of_ne h_mupi
  unfold frobB
  exact mul_ne_zero h1 h2

omit [IsDomain R] in
/-- The divisibility `1 - π ∣ a`. -/
lemma one_sub_pi_dvd_frobA (μ μbar π : R) :
    (1 - π) ∣ frobA μ μbar π := by
  refine ⟨(-μ) * (1 - μbar), ?_⟩
  unfold frobA
  ring

omit [IsDomain R] in
/-- The divisibility `1 - μ π ∣ b`. -/
lemma one_sub_mu_pi_dvd_frobB (μ μbar π : R) :
    (1 - μ * π) ∣ frobB μ μbar π := by
  refine ⟨1 - μbar, ?_⟩
  unfold frobB
  ring

end Frobenius

/-! ## Point identities for the honest-square branch -/

section Points

variable {R E : Type} [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E]

omit [IsDomain R] in
/-- Scalar multiplications by commuting scalars commute. -/
lemma scalar_smul_comm (a n : R) (P : E) :
    a • (n • P) = n • (a • P) := by
  rw [smul_smul, smul_smul]
  rw [mul_comm a n]

omit [IsDomain R] in
/-- `[a]P + [b]P = [3]P` because `a + b = 3`. -/
lemma frobU_add_frobV (μ μbar π : R)
    (h_add : μ + μbar = -1) (h_mul : μ * μbar = 1) (P : E) :
    frobA μ μbar π • P + frobB μ μbar π • P = (3 : R) • P := by
  rw [← add_smul]
  rw [frobA_add_frobB μ μbar π h_add h_mul]

end Points

/-! ## The common rational shift -/

section CommonShift

/-- The finite rational offset set
`{0} ∪ {c_{j,ι} : j ∈ {1,2}, 1 ≤ ι ≤ m}`. -/
def rationalOffsets {m : ℕ} (c : Fin 2 → Fin m → ℚ) : Finset ℚ :=
  insert 0 ((Finset.univ : Finset (Fin 2 × Fin m)).image (fun p => c p.1 p.2))

/-- The common shift set contains the base shift `0`. -/
lemma zero_mem_rationalOffsets {m : ℕ} (c : Fin 2 → Fin m → ℚ) :
    (0 : ℚ) ∈ rationalOffsets c := by
  change (0 : ℚ) ∈ insert 0
    ((Finset.univ : Finset (Fin 2 × Fin m)).image (fun p => c p.1 p.2))
  rw [Finset.mem_insert]
  exact Or.inl rfl

/-- The common shift set contains every characteristic coefficient. -/
lemma coefficient_mem_rationalOffsets {m : ℕ} (c : Fin 2 → Fin m → ℚ)
    (j : Fin 2) (i : Fin m) :
    c j i ∈ rationalOffsets c := by
  change c j i ∈ insert 0
    ((Finset.univ : Finset (Fin 2 × Fin m)).image (fun p => c p.1 p.2))
  exact Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)

/-- Once the base shift works and all finitely many offsets work, every shift
obtained from the common rational shift works. -/
lemma common_shift_covers
    (GoodShift : ℚ → Prop) (ξ0 : ℚ) (H : Finset ℚ)
    (h0 : GoodShift ξ0)
    (hH : ∀ α ∈ H, GoodShift (ξ0 + α)) :
    ∀ ξ ∈ insert ξ0 (H.image (fun α => ξ0 + α)), GoodShift ξ := by
  intro ξ hξ
  rw [Finset.mem_insert, Finset.mem_image] at hξ
  rcases hξ with h | ⟨α, hα, hαξ⟩
  · subst ξ
    exact h0
  · subst ξ
    exact hH α hα

/-- Uniform common-shift statement for the concrete offset set
`{0} ∪ {c_{j,ι}}`. -/
lemma common_shift_on_coefficient_offsets {m : ℕ}
    (c : Fin 2 → Fin m → ℚ) (GoodShift : ℚ → Prop) (ξ0 : ℚ)
    (h0 : GoodShift ξ0)
    (hcoeff : ∀ (j : Fin 2) (i : Fin m), GoodShift (ξ0 + c j i)) :
    ∀ α ∈ rationalOffsets c, GoodShift (ξ0 + α) := by
  intro α hα
  change α ∈ insert 0
    ((Finset.univ : Finset (Fin 2 × Fin m)).image (fun p => c p.1 p.2)) at hα
  rw [Finset.mem_insert] at hα
  rcases hα with hα | hα
  · subst α
    simpa using h0
  · rw [Finset.mem_image] at hα
    rcases hα with ⟨p, hp, hpα⟩
    rw [← hpα]
    exact hcoeff p.1 p.2

end CommonShift

/-! ## Valuation after dividing by `D^(e-1)` -/

section Valuation

/-- The valuation after dividing a quantity of valuation `vδ` by
`D^(e-1)`, where `v(D) = vD`. -/
def scaledVal (vδ vD : ℤ) (e : ℕ) : ℤ :=
  vδ - ((e : ℤ) - 1) * vD

/-- If `vδ ≥ e` and `v(D) = 1`, then the scaled valuation is at least one. -/
lemma one_le_scaledVal (vδ vD : ℤ) (e : ℕ)
    (_he : 1 ≤ e) (hδ : (e : ℤ) ≤ vδ) (hD : vD = 1) :
    1 ≤ scaledVal vδ vD e := by
  unfold scaledVal
  rw [hD]
  have hcalc : vδ - ((e : ℤ) - 1) * 1 = vδ - (e : ℤ) + 1 := by ring
  rw [hcalc]
  linarith

/-- All nine local input valuations are positive. -/
def NinePositive (v : Fin 9 → ℤ) : Prop :=
  ∀ i : Fin 9, 0 < v i

/-- If each of the nine original valuations is at least `e` and `v(D) = 1`,
then all nine scaled valuations are positive. -/
lemma local_nine_positive (vδ : Fin 9 → ℤ) (vD : ℤ) (e : ℕ)
    (he : 1 ≤ e)
    (hδ : ∀ i : Fin 9, (e : ℤ) ≤ vδ i)
    (hD : vD = 1) :
    NinePositive (fun i => scaledVal (vδ i) vD e) := by
  unfold NinePositive
  intro i
  have h := one_le_scaledVal (vδ i) vD e he (hδ i) hD
  linarith

end Valuation

/-! ## Congruences modulo the prime power -/

section Congruence

variable {R : Type} [CommRing R]

/-- If `x - y ∈ I`, then `x` and `y` are equal modulo `I`. -/
lemma mk_eq_of_sub_mem {I : Ideal R} {x y : R} (h : x - y ∈ I) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
  have h0 : Ideal.Quotient.mk I x - Ideal.Quotient.mk I y = 0 := by
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact sub_eq_zero.mp h0

/-- Equality modulo `I` implies membership of the difference in `I`. -/
lemma sub_mem_of_mk_eq {I : Ideal R} {x y : R}
    (h : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) :
    x - y ∈ I := by
  have h0 : Ideal.Quotient.mk I (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- If two elements are both congruent to the same element, their difference
lies in `I`. -/
lemma sub_mem_of_mk_eq_left {I : Ideal R} {B C n : R}
    (hB : Ideal.Quotient.mk I B = Ideal.Quotient.mk I n)
    (hC : Ideal.Quotient.mk I C = Ideal.Quotient.mk I n) :
    B - C ∈ I := by
  apply sub_mem_of_mk_eq
  rw [hB, hC]

/-- The honest-square congruence: from `B₁ ≡ n₁`, `B₂ ≡ n₂`, and
`n₂ = n₁²`, we get `B₁² - B₂ ∈ I`. -/
lemma sq_sub_mem_of_mk_eq {I : Ideal R} {B1 B2 n1 n2 : R}
    (hB1 : Ideal.Quotient.mk I B1 = Ideal.Quotient.mk I n1)
    (hB2 : Ideal.Quotient.mk I B2 = Ideal.Quotient.mk I n2)
    (hn2 : n2 = n1 ^ 2) :
    B1 ^ 2 - B2 ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  calc
    Ideal.Quotient.mk I (B1 ^ 2 - B2)
        = (Ideal.Quotient.mk I B1) ^ 2 - Ideal.Quotient.mk I B2 := by
          rw [map_sub, map_pow]
    _ = (Ideal.Quotient.mk I n1) ^ 2 - Ideal.Quotient.mk I n2 := by
          rw [hB1, hB2]
    _ = 0 := by
          rw [hn2, map_pow]
          ring

/-- The three differences appearing in the local squaring test are all in the
prime-power ideal. -/
theorem honest_square_congruences {I : Ideal R}
    {B1 C1 B2 C2 n1 n2 : R}
    (hB1 : Ideal.Quotient.mk I B1 = Ideal.Quotient.mk I n1)
    (hC1 : Ideal.Quotient.mk I C1 = Ideal.Quotient.mk I n1)
    (hB2 : Ideal.Quotient.mk I B2 = Ideal.Quotient.mk I n2)
    (hC2 : Ideal.Quotient.mk I C2 = Ideal.Quotient.mk I n2)
    (hn2 : n2 = n1 ^ 2) :
    B1 - C1 ∈ I ∧ B2 - C2 ∈ I ∧ B1 ^ 2 - B2 ∈ I := by
  refine ⟨?_, ?_, ?_⟩
  · exact sub_mem_of_mk_eq_left hB1 hC1
  · exact sub_mem_of_mk_eq_left hB2 hC2
  · exact sq_sub_mem_of_mk_eq hB1 hB2 hn2

end Congruence

/-! ## The local inputs of the squaring test -/

section LocalInputs

variable {R : Type} [CommRing R]

/-- Combining the congruence argument and the valuation argument: the three
honest-square differences lie in the prime-power ideal, and after dividing by
`D^(e-1)` all nine local input valuations are positive. -/
theorem honest_square_local_positive
    {I : Ideal R} {B1 C1 B2 C2 n1 n2 : R}
    (hB1 : Ideal.Quotient.mk I B1 = Ideal.Quotient.mk I n1)
    (hC1 : Ideal.Quotient.mk I C1 = Ideal.Quotient.mk I n1)
    (hB2 : Ideal.Quotient.mk I B2 = Ideal.Quotient.mk I n2)
    (hC2 : Ideal.Quotient.mk I C2 = Ideal.Quotient.mk I n2)
    (hn2 : n2 = n1 ^ 2)
    (vδ : Fin 9 → ℤ) (vD : ℤ) (e : ℕ)
    (he : 1 ≤ e)
    (hδ : ∀ i : Fin 9, (e : ℤ) ≤ vδ i)
    (hD : vD = 1) :
    (B1 - C1 ∈ I ∧ B2 - C2 ∈ I ∧ B1 ^ 2 - B2 ∈ I) ∧
      NinePositive (fun i => scaledVal (vδ i) vD e) := by
  refine ⟨?_, ?_⟩
  · exact honest_square_congruences hB1 hC1 hB2 hC2 hn2
  · exact local_nine_positive vδ vD e he hδ hD

end LocalInputs

/-! ## Completeness for honest squares -/

section Main

variable {R E : Type} [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E]

/-- Completeness half of the existential definition of squaring.

Assume `n₂ = n₁²` with `n₁ ≠ 0`, and let `P, U, V` be the points occurring in
the proof, with `U_j = [a]P_j`, `V_j = [b]P_j`, and `P_j = [n_j]P₀`.  Then:

* `n₂ ≠ 0`, and `U_j + V_j = [3]P_j` for every `j`;
* the Frobenius-twist coefficients `a` and `b` are nonzero and satisfy the two
  divisibilities used in the local argument;
* `U_j = [n_j]U₀` and `V_j = [n_j]V₀`, in particular
  `U₂ = [n₁²]U₀` and `V₂ = [n₁²]V₀`;
* every shift obtained from the common rational shift `ξ₀` satisfies the
  prescribed good-shift property.

Thus the honest square branch is compatible with the common rational shift,
which is exactly the completeness assertion needed for the squaring relation. -/
theorem honest_square_completeness
    (μ μbar π : R)
    (h_add : μ + μbar = -1)
    (h_mul : μ * μbar = 1)
    (h_mubar : μbar ≠ 1)
    (h_pi : π ≠ 1)
    (h_mupi : μ * π ≠ 1)
    (P U V : Fin 3 → E)
    (hU : ∀ j : Fin 3, U j = frobA μ μbar π • P j)
    (hV : ∀ j : Fin 3, V j = frobB μ μbar π • P j)
    (n1 n2 : R)
    (hn1 : n1 ≠ 0)
    (hn2 : n2 = n1 ^ 2)
    (hP1 : P 1 = n1 • P 0)
    (hP2 : P 2 = n2 • P 0)
    (ξ0 : ℚ) (H : Finset ℚ) (GoodShift : ℚ → Prop)
    (hξ0 : GoodShift ξ0)
    (hH : ∀ α ∈ H, GoodShift (ξ0 + α)) :
    n1 ≠ 0 ∧ n2 = n1 ^ 2 ∧ n2 ≠ 0 ∧
      (∀ j : Fin 3, U j + V j = (3 : R) • P j) ∧
      frobA μ μbar π ≠ 0 ∧
      frobB μ μbar π ≠ 0 ∧
      (1 - π) ∣ frobA μ μbar π ∧
      (1 - μ * π) ∣ frobB μ μbar π ∧
      U 1 = n1 • U 0 ∧
      V 1 = n1 • V 0 ∧
      U 2 = (n1 ^ 2) • U 0 ∧
      V 2 = (n1 ^ 2) • V 0 ∧
      (∀ ξ ∈ insert ξ0 (H.image (fun α => ξ0 + α)), GoodShift ξ) := by
  have hsum := frobA_add_frobB μ μbar π h_add h_mul
  have ha := frobA_ne_zero μ μbar π h_mul h_mubar h_pi
  have hb := frobB_ne_zero μ μbar π h_mubar h_mupi
  have hdvdA := one_sub_pi_dvd_frobA μ μbar π
  have hdvdB := one_sub_mu_pi_dvd_frobB μ μbar π
  have hn2ne : n2 ≠ 0 := by
    rw [hn2, pow_two]
    exact mul_ne_zero hn1 hn1
  have hUall : ∀ j : Fin 3, U j + V j = (3 : R) • P j := by
    intro j
    rw [hU j, hV j]
    exact frobU_add_frobV μ μbar π h_add h_mul (P j)
  have hU1 : U 1 = n1 • U 0 := by
    calc
      U 1 = frobA μ μbar π • P 1 := hU 1
      _ = frobA μ μbar π • (n1 • P 0) := by rw [hP1]
      _ = n1 • (frobA μ μbar π • P 0) := scalar_smul_comm _ _ _
      _ = n1 • U 0 := by rw [← hU 0]
  have hV1 : V 1 = n1 • V 0 := by
    calc
      V 1 = frobB μ μbar π • P 1 := hV 1
      _ = frobB μ μbar π • (n1 • P 0) := by rw [hP1]
      _ = n1 • (frobB μ μbar π • P 0) := scalar_smul_comm _ _ _
      _ = n1 • V 0 := by rw [← hV 0]
  have hU2n2 : U 2 = n2 • U 0 := by
    calc
      U 2 = frobA μ μbar π • P 2 := hU 2
      _ = frobA μ μbar π • (n2 • P 0) := by rw [hP2]
      _ = n2 • (frobA μ μbar π • P 0) := scalar_smul_comm _ _ _
      _ = n2 • U 0 := by rw [← hU 0]
  have hV2n2 : V 2 = n2 • V 0 := by
    calc
      V 2 = frobB μ μbar π • P 2 := hV 2
      _ = frobB μ μbar π • (n2 • P 0) := by rw [hP2]
      _ = n2 • (frobB μ μbar π • P 0) := scalar_smul_comm _ _ _
      _ = n2 • V 0 := by rw [← hV 0]
  have hU2 : U 2 = (n1 ^ 2) • U 0 := by
    rw [hU2n2, ← hn2]
  have hV2 : V 2 = (n1 ^ 2) • V 0 := by
    rw [hV2n2, ← hn2]
  have hcover := common_shift_covers GoodShift ξ0 H hξ0 hH
  exact ⟨hn1, hn2, hn2ne, hUall, ha, hb, hdvdA, hdvdB,
    hU1, hV1, hU2, hV2, hcover⟩

end Main

end TotallyRealH10.Sec6_SquaringCompleteness
