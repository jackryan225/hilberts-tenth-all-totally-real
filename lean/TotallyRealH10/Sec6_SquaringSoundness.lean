import TotallyRealH10.ExternalInputs
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace TotallyRealH10.Sec6_SquaringSoundness

/-!
# Soundness of the existential squaring definition

This file formalizes the local congruence argument and the height descent
contradiction from the soundness proof of the squaring theorem.

The local argument is abstracted over the residue ring at a place
`𝔓` and the ideal `I = 𝔓^e`.  The key algebraic step is that the
congruences

`a₀ B'_j ≡ a_j`, `b₀ C'_j ≡ b_j`, `C'_j ≡ B'_j mod I`,
`a_j + b_j = 3 n_j`, `a₀ + b₀ = 3`

imply `B'_j ≡ n_j mod I`, because `3` is invertible.  Then
`(B'_1)^2 ≡ B'_2` gives `n_1^2 ≡ n_2 mod I`.

The height part records the standard descent: the norm inequality bounds
the odd-contact height, and the canonical-height quadratic expansion
contradicts the choice of the large multiplier unless `Δ = 0`.
-/

/-- In a commutative ring `R` (such as `𝒪_{F, 𝔓}` with `3 ∈ Rˣ`),
any ideal `I` (such as `𝔓^e`) is closed under division by the unit `3`. -/
theorem three_mul_sub_mem_of_mem
    {R : Type*} [CommRing R] (I : Ideal R) (x : R)
    (h3 : IsUnit (3 : R)) (hx : (3 : R) * x ∈ I) :
    x ∈ I := by
  obtain ⟨u, hu⟩ := h3
  have hx' : ((u⁻¹ : Rˣ) : R) * ((3 : R) * x) ∈ I :=
    I.mul_mem_left ((u⁻¹ : Rˣ) : R) hx
  have hcalc : ((u⁻¹ : Rˣ) : R) * ((3 : R) * x) = x := by
    rw [← hu, ← mul_assoc]
    simp
  simpa [hcalc] using hx'

/-- One component of the local congruence argument in a commutative ring `R` (`3 ∈ Rˣ`).
From `a₀ B ≡ a`, `b₀ C ≡ b`, `C ≡ B`, `a + b = 3 n`, `a₀ + b₀ = 3` mod `I`,
we obtain `B ≡ n` modulo the ideal `I` (modeling `𝔓^e ⊂ 𝒪_{F, 𝔓}`). -/
theorem local_component_congruence
    {R : Type*} [CommRing R] (I : Ideal R)
    (a0 b0 a b B C n : R)
    (h3 : IsUnit (3 : R))
    (hsum : a0 + b0 = (3 : R))
    (ha : a0 * B - a ∈ I)
    (hb : b0 * C - b ∈ I)
    (hC : C - B ∈ I)
    (hn : a + b = (3 : R) * n) :
    B - n ∈ I := by
  apply three_mul_sub_mem_of_mem I (B - n) h3
  have hcomb :
      (a0 * B - a) + (b0 * C - b) - b0 * (C - B) =
        (3 : R) * (B - n) := by
    calc
      (a0 * B - a) + (b0 * C - b) - b0 * (C - B)
          = (a0 + b0) * B - (a + b) := by ring
      _ = (3 : R) * B - (3 : R) * n := by rw [hsum, hn]
      _ = (3 : R) * (B - n) := by ring
  have hmem : (a0 * B - a) + (b0 * C - b) - b0 * (C - B) ∈ I :=
    I.sub_mem (I.add_mem ha hb) (I.mul_mem_left b0 hC)
  rw [hcomb] at hmem
  exact hmem

/-- The two congruences `B'_j ≡ n_j` for `j = 1, 2`, obtained from the
scaled congruences after dividing by `3` in `R`. -/
theorem local_congruences
    {R : Type*} [CommRing R] (I : Ideal R)
    (a0 b0 a1 b1 a2 b2 B1 B2 C1 C2 n1 n2 : R)
    (h3 : IsUnit (3 : R))
    (hsum : a0 + b0 = (3 : R))
    (ha1 : a0 * B1 - a1 ∈ I)
    (ha2 : a0 * B2 - a2 ∈ I)
    (hb1 : b0 * C1 - b1 ∈ I)
    (hb2 : b0 * C2 - b2 ∈ I)
    (hC1 : C1 - B1 ∈ I)
    (hC2 : C2 - B2 ∈ I)
    (hn1 : a1 + b1 = (3 : R) * n1)
    (hn2 : a2 + b2 = (3 : R) * n2) :
    B1 - n1 ∈ I ∧ B2 - n2 ∈ I := by
  constructor
  · exact local_component_congruence I a0 b0 a1 b1 B1 C1 n1
      h3 hsum ha1 hb1 hC1 hn1
  · exact local_component_congruence I a0 b0 a2 b2 B2 C2 n2
      h3 hsum ha2 hb2 hC2 hn2

/-- If `B₁ ≡ n₁`, `B₂ ≡ n₂`, and `(B₁)^2 ≡ B₂` modulo an ideal `I` of `R`, then
`n₁^2 ≡ n₂` modulo `I`.  This is the final local divisibility statement:
the difference `Δ = n₁^2 - n₂` lies in every prime power `𝔓^e`. -/
theorem delta_mem_of_congruences
    {R : Type*} [CommRing R] (I : Ideal R)
    (B1 B2 n1 n2 : R)
    (hB1 : B1 - n1 ∈ I)
    (hB2 : B2 - n2 ∈ I)
    (hBsq : B1 ^ 2 - B2 ∈ I) :
    n1 ^ 2 - n2 ∈ I := by
  have hn1B1 : n1 - B1 ∈ I := by
    have hneg : -(B1 - n1) = n1 - B1 := by ring
    simpa [hneg] using I.neg_mem hB1
  have hsq : n1 ^ 2 - B1 ^ 2 ∈ I := by
    have hfac : (n1 + B1) * (n1 - B1) = n1 ^ 2 - B1 ^ 2 := by ring
    rw [← hfac]
    exact I.mul_mem_left (n1 + B1) hn1B1
  have hmem :
      (n1 ^ 2 - B1 ^ 2) + (B1 ^ 2 - B2) + (B2 - n2) ∈ I :=
    I.add_mem (I.add_mem hsq hBsq) hB2
  have hcomb :
      (n1 ^ 2 - B1 ^ 2) + (B1 ^ 2 - B2) + (B2 - n2) =
        n1 ^ 2 - n2 := by
    ring
  simpa [hcomb] using hmem

/-- The local soundness conclusion in the form used downstream:
the two congruence families imply `Δ = n₁^2 - n₂ ∈ 𝔓^e`. -/
theorem squaring_local_divisibility
    {R : Type*} [CommRing R] (I : Ideal R)
    (a0 b0 a1 b1 a2 b2 B1 B2 C1 C2 n1 n2 : R)
    (h3 : IsUnit (3 : R))
    (hsum : a0 + b0 = (3 : R))
    (ha1 : a0 * B1 - a1 ∈ I)
    (ha2 : a0 * B2 - a2 ∈ I)
    (hb1 : b0 * C1 - b1 ∈ I)
    (hb2 : b0 * C2 - b2 ∈ I)
    (hC1 : C1 - B1 ∈ I)
    (hC2 : C2 - B2 ∈ I)
    (hn1 : a1 + b1 = (3 : R) * n1)
    (hn2 : a2 + b2 = (3 : R) * n2)
    (hBsq : B1 ^ 2 - B2 ∈ I) :
    n1 ^ 2 - n2 ∈ I := by
  have hloc := local_congruences I a0 b0 a1 b1 a2 b2 B1 B2 C1 C2 n1 n2
    h3 hsum ha1 ha2 hb1 hb2 hC1 hC2 hn1 hn2
  exact delta_mem_of_congruences I B1 B2 n1 n2 hloc.1 hloc.2 hBsq

/-- The integer valuation estimate from the odd-contact hypothesis:
if `v(D) ≥ 1` is odd and the scaled difference has valuation at least
`(e - 1) v(D) + 1`, then it has valuation at least `e`. -/
theorem odd_contact_valuation_margin
    (e Dval diff : ℤ)
    (he : 1 ≤ e)
    (hD : 1 ≤ Dval)
    (hdiff : diff ≥ (e - 1) * Dval + 1) :
    e ≤ diff := by
  have hprod : 0 ≤ (e - 1) * (Dval - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have heq : (e - 1) * Dval + 1 = e + (e - 1) * (Dval - 1) := by
    ring
  rw [heq] at hdiff
  linarith

/-- Extraction of the height-tube bound supplied by Jaswal’s theorem. -/
theorem height_tube_odd_contact_bound
    (K : TotallyRealField) (T : HeightTube K) (x : K.carrier)
    (hx : T.inTube x) :
    K.height x ≤ T.C_H * (T.contactNorm x) ^ T.kappa :=
  T.height_bound x hx

/-- The odd-contact norm is always at least one. -/
theorem odd_contact_norm_ge_one
    (K : TotallyRealField) (S : Finset K.Place) (x : K.carrier) :
    1 ≤ K.oddContactNorm S x :=
  K.oddContactNorm_ge_one S x

/-- Ideal-norm descent converted into an inequality of positive naturals:
if the exponentiated ideal product divides the algebraic norm of `Δ`,
then `M^e ≤ |Δ|`. -/
theorem ideal_norm_descent
    {ι : Type*} (W : Finset ι) (p : ι → ℕ) (Delta e : ℕ)
    (hDeltaPos : 0 < Delta)
    (hdiv : (W.prod p) ^ e ∣ Delta) :
    ((W.prod p : ℕ) : ℝ) ^ e ≤ (Delta : ℝ) := by
  have hnat : (W.prod p) ^ e ≤ Delta := Nat.le_of_dvd hDeltaPos hdiv
  exact_mod_cast hnat

/-- The fourth-power norm comparison gives the descent inequality. -/
theorem norm_descent_from_fourth_power
    (M D : ℝ) (e d : ℕ)
    (_hM : 1 ≤ M) (hD : 1 ≤ D)
    (hpow : M ^ (4 * e) ≤ D ^ (4 * d)) :
    M ^ e ≤ D ^ d := by
  have hpow' : (M ^ e) ^ 4 ≤ (D ^ d) ^ 4 := by
    calc
      (M ^ e) ^ 4 = M ^ (e * 4) := by rw [pow_mul]
      _ = M ^ (4 * e) := by rw [Nat.mul_comm e 4]
      _ ≤ D ^ (4 * d) := hpow
      _ = D ^ (d * 4) := by rw [Nat.mul_comm (4 : ℕ) d]
      _ = (D ^ d) ^ 4 := by rw [pow_mul]
  have hDd : 0 ≤ D ^ d := pow_nonneg (by linarith) d
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hDd hpow'

/-- Norm descent plus the exponential relation `e ≥ d κ` gives the height
bound `h(ξ) ≤ C_H |Δ|`. -/
theorem norm_descent_height
    (K : TotallyRealField) (xi : K.carrier)
    (M D C_H : ℝ) (e d kappa : ℕ)
    (hM : 1 ≤ M) (hD : 1 ≤ D) (hCH : 0 ≤ C_H)
    (hd : 0 < d)
    (hde : d * kappa ≤ e)
    (hpow : M ^ e ≤ D ^ d)
    (hheight : K.height xi ≤ C_H * M ^ kappa) :
    K.height xi ≤ C_H * D := by
  have hD_nonneg : 0 ≤ D := by linarith
  have hpow' : (M ^ kappa) ^ d ≤ D ^ d := by
    calc
      (M ^ kappa) ^ d = M ^ (kappa * d) := by rw [pow_mul]
      _ = M ^ (d * kappa) := by rw [Nat.mul_comm kappa d]
      _ ≤ M ^ e := pow_le_pow_right₀ hM hde
      _ ≤ D ^ d := hpow
  have hroot : M ^ kappa ≤ D :=
    le_of_pow_le_pow_left₀ (ne_of_gt hd) hD_nonneg hpow'
  calc
    K.height xi ≤ C_H * M ^ kappa := hheight
    _ ≤ C_H * D := mul_le_mul_of_nonneg_left hroot hCH

/-- Summing the two canonical-height inequalities gives the aggregate bound
used in the final comparison. -/
theorem canonical_sum_from_height_bounds
    (hHat1 hHat2 hx1 hx2 C1 CE absDelta : ℝ)
    (h1 : 2 * hHat1 ≤ hx1 + CE)
    (h2 : 2 * hHat2 ≤ hx2 + CE)
    (hx1' : hx1 ≤ C1 * absDelta)
    (hx2' : hx2 ≤ C1 * absDelta) :
    hHat1 + hHat2 ≤ C1 * absDelta + CE := by
  linarith

/-- The final height contradiction.  The canonical-height sum is bounded
above by `C1 |Δ| + C_E`, while the quadratic height formula gives
`M₀^2 ĥ(P₀)(|n₁|^2 + |n₂|^2)`.  Since `|Δ| ≤ |n₁|^2 + |n₂|^2`, a large
multiplier contradicts the bound.  Here `n1sq` and `n2sq` represent
`|n₁|^2` and `|n₂|^2`, so `n1sq` is nonnegative. -/
theorem canonical_height_contradiction
    (M0 hP0 C1 CE Delta n1sq n2sq hHat1 hHat2 : ℝ)
    (_hM0 : 0 < M0) (_hP0pos : 0 < hP0)
    (hC1 : 0 ≤ C1) (hCE : 0 ≤ CE)
    (hn1sq : 0 ≤ n1sq) (hn2 : 1 ≤ n2sq)
    (hAbs : |Delta| ≤ n1sq + n2sq)
    (hHat1eq : hHat1 = M0 ^ 2 * n1sq * hP0)
    (hHat2eq : hHat2 = M0 ^ 2 * n2sq * hP0)
    (hSum : hHat1 + hHat2 ≤ C1 * |Delta| + CE)
    (hLarge : C1 + CE < M0 ^ 2 * hP0) :
    False := by
  let S1 : ℝ := n1sq + n2sq
  have hS1pos : 0 < S1 := by
    dsimp [S1]
    linarith
  have hS1one : 1 ≤ S1 := by
    dsimp [S1]
    linarith
  have hcanon : hHat1 + hHat2 = M0 ^ 2 * hP0 * S1 := by
    rw [hHat1eq, hHat2eq]
    dsimp [S1]
    ring
  have hmain : M0 ^ 2 * hP0 * S1 ≤ C1 * |Delta| + CE := by
    simpa [hcanon] using hSum
  have hAbsS1 : |Delta| ≤ S1 := by
    simpa [S1] using hAbs
  have hC1abs : C1 * |Delta| ≤ C1 * S1 :=
    mul_le_mul_of_nonneg_left hAbsS1 hC1
  have hCEone : CE ≤ CE * S1 := by
    have h := mul_le_mul_of_nonneg_left hS1one hCE
    simpa using h
  have hupper : C1 * |Delta| + CE ≤ (C1 + CE) * S1 := by
    nlinarith [hC1abs, hCEone]
  have hstrict : (C1 + CE) * S1 < M0 ^ 2 * hP0 * S1 := by
    simpa using mul_lt_mul_of_pos_right hLarge hS1pos
  have hbound : M0 ^ 2 * hP0 * S1 ≤ (C1 + CE) * S1 :=
    le_trans hmain hupper
  exact (not_lt_of_ge hbound) hstrict

/-- If a nonzero `Δ` would produce the height inequalities and the canonical
height expansion, then `Δ` must vanish.  This is the logical reduction used at
the end of the soundness proof.  As above, `n1sq` denotes `|n₁|^2` and is
therefore nonnegative. -/
theorem delta_eq_zero_of_height_tube
    (M0 hP0 C1 CE Delta n1sq n2sq : ℝ)
    (hM0 : 0 < M0) (hP0pos : 0 < hP0)
    (hC1 : 0 ≤ C1) (hCE : 0 ≤ CE)
    (hn1sq : 0 ≤ n1sq) (hn2 : 1 ≤ n2sq)
    (hAbs : |Delta| ≤ n1sq + n2sq)
    (hLarge : C1 + CE < M0 ^ 2 * hP0)
    (hHeightData : Delta ≠ 0 →
      ∃ hHat1 hHat2 : ℝ,
        hHat1 = M0 ^ 2 * n1sq * hP0 ∧
        hHat2 = M0 ^ 2 * n2sq * hP0 ∧
        hHat1 + hHat2 ≤ C1 * |Delta| + CE) :
    Delta = 0 := by
  by_contra hne
  obtain ⟨hHat1, hHat2, hEq1, hEq2, hSum⟩ := hHeightData hne
  exact canonical_height_contradiction M0 hP0 C1 CE Delta n1sq n2sq hHat1 hHat2
    hM0 hP0pos hC1 hCE hn1sq hn2 hAbs hEq1 hEq2 hSum hLarge

end TotallyRealH10.Sec6_SquaringSoundness
