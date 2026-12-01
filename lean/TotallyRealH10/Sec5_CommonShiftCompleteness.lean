import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

namespace TotallyRealH10.Sec5_CommonShiftCompleteness

/-- A rational number is a sum of four rational squares. -/
def IsSumFourSquares (x : ℚ) : Prop :=
  ∃ a b c d : ℚ, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- The archimedean positivity part of the rational tube condition. -/
def RationalTubeArithmetic (Q : ℕ) (x : ℚ) : Prop :=
  2 * (Q : ℚ) + 2 < x

/-- The rational tube condition, including the Lagrange four-square certificate
for `x - 2Q`. -/
def RationalTube (Q : ℕ) (x : ℚ) : Prop :=
  RationalTubeArithmetic Q x ∧ IsSumFourSquares (x - 2 * (Q : ℚ))

/-- The natural-number form of Lagrange's four-square theorem, transported from
the audited external input. -/
theorem four_squares_nat (n : ℕ) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 :=
  TotallyRealH10.lagrange_four_squares n

/-- A finite arithmetic progression in a set of primes.  Green--Tao supplies
the progression; primality identifies the first term as positive. -/
lemma green_tao_arithmetic_progression
    (P : Set ℕ) (hPdens : TotallyRealH10.HasPositiveRelativePrimeDensity P)
    (hPprime : ∀ p ∈ P, Nat.Prime p) (L : ℕ) :
    ∃ b δ : ℕ, 0 < b ∧ 0 < δ ∧
      ∀ j : ℕ, j ≤ L → b + δ * j ∈ P := by
  obtain ⟨a, d, hd, hAP⟩ := TotallyRealH10.green_tao_ap P hPdens (L + 1)
  have haP : a ∈ P := by
    simpa using hAP ⟨0, by omega⟩
  have ha2 : 2 ≤ a := (hPprime a haP).two_le
  have ha : 0 < a := by omega
  refine ⟨a, d, ha, hd, ?_⟩
  intro j hj
  simpa [Nat.mul_comm] using hAP ⟨j, by omega⟩

/-- The common-shift identity
`ξ₀ + α - θ = ℓ_{α,θ} / (D₀ δ)`, where
`ξ₀ = (b + δJ₀)/(D₀δ)` and `ℓ_{α,θ} = b + δ j_{α,θ}`. -/
lemma shift_eq_of_index
    (b δ J0 D0 j : ℕ) (α θ : ℚ)
    (hD0 : (D0 : ℚ) ≠ 0) (hδ : (δ : ℚ) ≠ 0)
    (hj : (j : ℚ) = (J0 : ℚ) + (D0 : ℚ) * (α - θ)) :
    ((b + δ * J0 : ℕ) : ℚ) / ((D0 : ℚ) * (δ : ℚ)) + α - θ
      = ((b + δ * j : ℕ) : ℚ) / ((D0 : ℚ) * (δ : ℚ)) := by
  push_cast
  rw [hj]
  have hden : (D0 : ℚ) * (δ : ℚ) ≠ 0 := mul_ne_zero hD0 hδ
  field_simp [hden]
  ring

/-- The positivity estimate `2Q + 2 < ℓ/(D₀δ)` from
`j ≥ D₀(2Q+2)`, `b > 0`, and `δ > 0`. -/
lemma tube_arithmetic_of_index
    (b δ D0 Q j : ℕ) (x : ℚ)
    (hD0 : 0 < D0) (hδ : 0 < δ) (hb : 0 < b)
    (hj : D0 * (2 * Q + 2) ≤ j)
    (hx : x = ((b + δ * j : ℕ) : ℚ) /
        ((D0 : ℚ) * (δ : ℚ))) :
    RationalTubeArithmetic Q x := by
  unfold RationalTubeArithmetic
  rw [hx]
  have hD0q : (0 : ℚ) < (D0 : ℚ) := by exact_mod_cast hD0
  have hδq : (0 : ℚ) < (δ : ℚ) := by exact_mod_cast hδ
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hden : (0 : ℚ) < (D0 : ℚ) * (δ : ℚ) := mul_pos hD0q hδq
  rw [lt_div_iff₀ hden]
  have hjq : (D0 : ℚ) * (2 * (Q : ℚ) + 2) ≤ (j : ℚ) := by
    calc
      (D0 : ℚ) * (2 * (Q : ℚ) + 2)
          = ((D0 * (2 * Q + 2) : ℕ) : ℚ) := by
              push_cast
              ring
      _ ≤ (j : ℚ) := by exact_mod_cast hj
  have hmul : (D0 : ℚ) * (2 * (Q : ℚ) + 2) * (δ : ℚ) ≤
      (j : ℚ) * (δ : ℚ) :=
    mul_le_mul_of_nonneg_right hjq (le_of_lt hδq)
  push_cast
  nlinarith [hmul, hbq, hδq]

lemma natCast_ne_zero_of_pos {n : ℕ} (h : 0 < n) : (n : ℚ) ≠ 0 := by
  exact_mod_cast (ne_of_gt h)

/-- The arithmetic data used in the Green--Tao construction.  The finite set
`Θ` has eight elements; `index α θ` is the progression index `j_{α,θ}`. -/
structure CommonShiftSetup where
  H : Finset ℚ
  Theta : Finset ℚ
  zero_mem_H : (0 : ℚ) ∈ H
  zero_mem_Theta : (0 : ℚ) ∈ Theta
  Theta_card : Theta.card = 8
  Q : ℕ
  D0 : ℕ
  J0 : ℕ
  H0 : ℕ
  Q_pos : 0 < Q
  D0_pos : 0 < D0
  D0_dvd : (14 * Q) ∣ D0
  index : ℚ → ℚ → ℕ
  index_shift : ∀ α ∈ H, ∀ θ ∈ Theta,
    (index α θ : ℚ) = (J0 : ℚ) + (D0 : ℚ) * (α - θ)
  index_upper : ∀ α ∈ H, ∀ θ ∈ Theta, index α θ ≤ J0 + H0
  index_lower : ∀ α ∈ H, ∀ θ ∈ Theta,
    D0 * (2 * Q + 2) ≤ index α θ
  index_inj : ∀ α ∈ H, ∀ θ₁ ∈ Theta, ∀ θ₂ ∈ Theta,
    index α θ₁ = index α θ₂ → θ₁ = θ₂
  P : Set ℕ
  P_prime : ∀ p ∈ P, Nat.Prime p
  P_large : ∀ p ∈ P, D0 < p
  P_density : TotallyRealH10.HasPositiveRelativePrimeDensity P

/-- Proposition: one common rational shift `ξ₀` realizes all offsets in `H`
simultaneously.  The eight progression values at each offset are distinct
primes, strictly larger than both `D₀` and `δ`, and the shift satisfies the
rational tube condition. -/
theorem common_rational_shift
    (S : CommonShiftSetup)
    (hSq : ∀ x : ℚ, RationalTubeArithmetic S.Q x →
      IsSumFourSquares (x - 2 * (S.Q : ℚ))) :
    ∃ b δ : ℕ, 0 < b ∧ 0 < δ ∧
      ∃ ξ0 : ℚ,
        (∀ α ∈ S.H,
          RationalTube S.Q (ξ0 + α) ∧
          (∀ θ ∈ S.Theta,
            Nat.Prime (b + δ * S.index α θ) ∧
            (b + δ * S.index α θ) ∈ S.P ∧
            S.D0 < b + δ * S.index α θ ∧
            δ < b + δ * S.index α θ ∧
            ξ0 + α - θ =
              ((b + δ * S.index α θ : ℕ) : ℚ) /
                ((S.D0 : ℚ) * (δ : ℚ))) ∧
          (∀ θ₁ ∈ S.Theta, ∀ θ₂ ∈ S.Theta, θ₁ ≠ θ₂ →
            b + δ * S.index α θ₁ ≠ b + δ * S.index α θ₂)) := by
  obtain ⟨b, δ, hbpos, hδpos, hAP⟩ :=
    green_tao_arithmetic_progression S.P S.P_density S.P_prime
      (S.J0 + S.H0)
  let ξ0 : ℚ := ((b + δ * S.J0 : ℕ) : ℚ) /
    ((S.D0 : ℚ) * (δ : ℚ))
  refine ⟨b, δ, hbpos, hδpos, ?_⟩
  refine ⟨ξ0, ?_⟩
  intro α hα
  refine ⟨?_, ?_, ?_⟩
  · have hθ0 : (0 : ℚ) ∈ S.Theta := S.zero_mem_Theta
    have hjle : S.index α 0 ≤ S.J0 + S.H0 :=
      S.index_upper α hα 0 hθ0
    have hjlow : S.D0 * (2 * S.Q + 2) ≤ S.index α 0 :=
      S.index_lower α hα 0 hθ0
    have hIdx : (S.index α 0 : ℚ) =
        (S.J0 : ℚ) + (S.D0 : ℚ) * (α - 0) :=
      S.index_shift α hα 0 hθ0
    have hshift : ξ0 + α - 0 =
        ((b + δ * S.index α 0 : ℕ) : ℚ) /
          ((S.D0 : ℚ) * (δ : ℚ)) :=
      shift_eq_of_index b δ S.J0 S.D0 (S.index α 0) α 0
        (natCast_ne_zero_of_pos S.D0_pos)
        (natCast_ne_zero_of_pos hδpos) hIdx
    have htube : RationalTubeArithmetic S.Q (ξ0 + α) :=
      tube_arithmetic_of_index b δ S.D0 S.Q (S.index α 0) (ξ0 + α)
        S.D0_pos hδpos hbpos hjlow (by simpa using hshift)
    exact ⟨htube, hSq (ξ0 + α) htube⟩
  · intro θ hθ
    have hjle : S.index α θ ≤ S.J0 + S.H0 :=
      S.index_upper α hα θ hθ
    have hmem : b + δ * S.index α θ ∈ S.P := hAP _ hjle
    have hprime : Nat.Prime (b + δ * S.index α θ) :=
      S.P_prime _ hmem
    have hbig : S.D0 < b + δ * S.index α θ :=
      S.P_large _ hmem
    have hjlow : S.D0 * (2 * S.Q + 2) ≤ S.index α θ :=
      S.index_lower α hα θ hθ
    have hjpos : 0 < S.index α θ := by
      have hQ2 : 0 < 2 * S.Q + 2 := by omega
      have hprod : 0 < S.D0 * (2 * S.Q + 2) :=
        Nat.mul_pos S.D0_pos hQ2
      exact lt_of_lt_of_le hprod hjlow
    have hjone : 1 ≤ S.index α θ := Nat.succ_le_of_lt hjpos
    have hδle : δ ≤ δ * S.index α θ := by
      calc
        δ = δ * 1 := by rw [Nat.mul_one]
        _ ≤ δ * S.index α θ := Nat.mul_le_mul_left δ hjone
    have hbigδ : δ < b + δ * S.index α θ := by omega
    have hIdx : (S.index α θ : ℚ) =
        (S.J0 : ℚ) + (S.D0 : ℚ) * (α - θ) :=
      S.index_shift α hα θ hθ
    have hshift : ξ0 + α - θ =
        ((b + δ * S.index α θ : ℕ) : ℚ) /
          ((S.D0 : ℚ) * (δ : ℚ)) :=
      shift_eq_of_index b δ S.J0 S.D0 (S.index α θ) α θ
        (natCast_ne_zero_of_pos S.D0_pos)
        (natCast_ne_zero_of_pos hδpos) hIdx
    exact ⟨hprime, hmem, hbig, hbigδ, hshift⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ hne heq
    have hidxeq : S.index α θ₁ = S.index α θ₂ := by
      have hsub : δ * S.index α θ₁ = δ * S.index α θ₂ :=
        Nat.add_left_cancel heq
      exact Nat.mul_left_cancel hδpos hsub
    exact hne (S.index_inj α hα θ₁ hθ₁ θ₂ hθ₂ hidxeq)

/-- The five arithmetic hypotheses of Bhargava--Burungale v2, Lemma 2.2, for
the rational number `c`. -/
structure BBConditions (c : ℚ) : Prop where
  pos : 0 < c
  lt_one : c < 1
  square_den : ∃ d : ℕ, c.den = d ^ 2
  two_adic : ∃ k : ℕ, 3 ≤ k ∧ (2 ^ k : ℤ) ∣ c.num
  squarefree_part : ∃ m : ℕ,
    m % 8 = 7 ∧ ∃ r : ℚ, r ≠ 0 ∧ c = (m : ℚ) * r ^ 2

/-- The Bhargava--Burungale conclusion `Φ(c)`. -/
def BBPhi (c : ℚ) : Prop :=
  ∃ s t z : ℚ,
    (1 - c) * (s ^ 4 - c ^ 2) * (t ^ 4 - c ^ 2) = z ^ 2

/-- Bhargava--Burungale v2, Lemma 2.2, in the form needed by the gated test. -/
theorem bb_v2_lemma_2_2_from_conditions
    {c : ℚ} (h : BBConditions c) : BBPhi c := by
  rcases h with ⟨hpos, hlt, hden, htwo, hsqf⟩
  exact TotallyRealH10.bb_v2_lemma_2_2 c hpos hlt hden htwo hsqf

/-- The gated test evaluated at `c`. -/
def GatedTest (c : ℚ) : Prop :=
  BBPhi c

theorem gated_test_of_bb_conditions
    {c : ℚ} (h : BBConditions c) : GatedTest c :=
  bb_v2_lemma_2_2_from_conditions h

/-- Local valuation data at the eight selected primes packaged as exactly the
arithmetic input required by Bhargava--Burungale Lemma 2.2. -/
structure CompletenessData where
  D : ℚ
  u : ℚ
  D_gt_fourteen : 14 < D
  bb_for_c : BBConditions (2 * D / (D + u ^ 2) ^ 2)

/-- Completeness of the gated test: once the local valuation computation has
supplied the Bhargava--Burungale hypotheses for
`c = 2D/(D+u²)²`, the rational witnesses `s,t,z` exist. -/
theorem test_of_local_passing (X : CompletenessData) :
    GatedTest (2 * X.D / (X.D + X.u ^ 2) ^ 2) :=
  gated_test_of_bb_conditions X.bb_for_c

end TotallyRealH10.Sec5_CommonShiftCompleteness
