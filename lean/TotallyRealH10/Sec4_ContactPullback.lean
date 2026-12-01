import TotallyRealH10.ExternalInputs
import Mathlib.Tactic

set_option autoImplicit false

namespace TotallyRealH10.Sec4_ContactPullback

open scoped BigOperators

/-- The existential tube predicate extracted from Jaswal's height-tube data. -/
abbrev tubePredicate (K : TotallyRealField) (H : HeightTube K) (ξ : K.carrier) : Prop :=
  H.inTube ξ

/-- The tube predicate is existential Diophantine, exactly as required in the source. -/
theorem tubePredicate_isDiophantine (K : TotallyRealField) (H : HeightTube K) :
    IsDiophantine (tubePredicate K H) :=
  H.inTube_dioph

/-- The pulled-back odd-contact product `M(ξ) = oddContactNorm S (G(ξ))`: the product of `Nw`
over finite places outside `S` where the degree-8 contact polynomial `H.contactPoly` evaluated
at `ξ` has positive odd valuation. -/
noncomputable def contactPullback (K : TotallyRealField) (H : HeightTube K)
    (S : Finset K.Place) (ξ : K.carrier) : ℝ :=
  K.oddContactNorm S (Polynomial.aeval ξ H.contactPoly)

/-- The pulled-back contact norm is always at least one. -/
theorem contactPullback_ge_one (K : TotallyRealField) (H : HeightTube K)
    (S : Finset K.Place) (ξ : K.carrier) : 1 ≤ contactPullback K H S ξ := by
  simpa [contactPullback] using K.oddContactNorm_ge_one S (Polynomial.aeval ξ H.contactPoly)

/-- The constant `c_S = ∏_{w ∈ S \ Σ} Nw`, written as a product over `S`
with the places in `Σ` omitted. -/
noncomputable def cS (K : TotallyRealField) (S Sigma : Finset K.Place) : ℝ := by
  classical
  exact S.prod (fun w => if w ∈ Sigma then (1 : ℝ) else (K.normPlace w : ℝ))

/-- The product defining `c_S` is at least one, since every `Nw ≥ 2`. -/
theorem cS_ge_one (K : TotallyRealField) (S Sigma : Finset K.Place) :
    1 ≤ cS K S Sigma := by
  classical
  simp only [cS]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      by_cases hmem : a ∈ Sigma
      · simpa [hmem] using ih
      · have h2 : (2 : ℝ) ≤ (K.normPlace a : ℝ) := by
          exact_mod_cast K.normPlace_ge_two a
        have ha1 : (1 : ℝ) ≤ (K.normPlace a : ℝ) := by
          linarith
        have hmul : (1 : ℝ) * 1 ≤ (K.normPlace a : ℝ) *
            (s.prod (fun x => if x ∈ Sigma then (1 : ℝ) else (K.normPlace x : ℝ))) :=
          mul_le_mul ha1 ih zero_le_one (le_trans zero_le_one ha1)
        simpa [hmem] using hmul

/-- The pulled-back height constant
`C_H = H_J c_S^κ + log(2Q)`. -/
noncomputable def C_H_pullback {K : TotallyRealField} (H : HeightTube K)
    (c Q : ℝ) : ℝ :=
  H.C_H * c ^ H.kappa + Real.log (2 * Q)

/-- Contact-pullback data: a final exceptional set `S`, a shift `Q`, and the
geometric input that every `Σ`-contact place outside `Σ` maps into the pulled-back
contact count `M(ξ)`, up to the bounded factor `c_S`. -/
structure ContactPullback (K : TotallyRealField) (H : HeightTube K) where
  S : Finset K.Place
  Sigma_subset_S : H.badPlaces ⊆ S
  Q : ℝ
  twoQ_ge_one : 1 ≤ 2 * Q
  contactNorm_le : ∀ ξ : K.carrier, H.inTube ξ →
    H.contactNorm ξ ≤ cS K S H.badPlaces * contactPullback K H S ξ

/-- Proposition (Pulled-back height inequality).

For every tube point `ξ`, the height of `ξ` is bounded by the final constant
`C_H = H_J c_S^κ + log(2Q)` times the `κ`-th power of the pulled-back odd-contact
product `M(ξ)`. -/
theorem pulled_back_height_inequality
    {K : TotallyRealField} (H : HeightTube K) (D : ContactPullback K H) :
    ∀ ξ : K.carrier, H.inTube ξ →
      K.height ξ ≤ C_H_pullback H (cS K D.S H.badPlaces) D.Q *
        (contactPullback K H D.S ξ) ^ H.kappa := by
  intro ξ hξ
  have hc_ge_one : 1 ≤ cS K D.S H.badPlaces :=
    cS_ge_one K D.S H.badPlaces
  have hc_nonneg : 0 ≤ cS K D.S H.badPlaces :=
    le_trans zero_le_one hc_ge_one
  have hM_ge_one : 1 ≤ contactPullback K H D.S ξ :=
    contactPullback_ge_one K H D.S ξ
  have hM_nonneg : 0 ≤ contactPullback K H D.S ξ :=
    le_trans zero_le_one hM_ge_one
  have hN_nonneg : 0 ≤ H.contactNorm ξ :=
    le_trans zero_le_one (H.contactNorm_ge_one ξ)
  have hcontact_pow :
      (H.contactNorm ξ) ^ H.kappa ≤
        (cS K D.S H.badPlaces) ^ H.kappa *
          (contactPullback K H D.S ξ) ^ H.kappa := by
    calc
      (H.contactNorm ξ) ^ H.kappa
          ≤ ((cS K D.S H.badPlaces) * contactPullback K H D.S ξ) ^ H.kappa :=
            Real.rpow_le_rpow hN_nonneg
              (D.contactNorm_le ξ hξ) (le_of_lt H.kappa_pos)
      _ = (cS K D.S H.badPlaces) ^ H.kappa *
            (contactPullback K H D.S ξ) ^ H.kappa :=
            Real.mul_rpow hc_nonneg hM_nonneg
  have hlog_nonneg : 0 ≤ Real.log (2 * D.Q) :=
    Real.log_nonneg D.twoQ_ge_one
  have hMpow_nonneg : 0 ≤ (contactPullback K H D.S ξ) ^ H.kappa :=
    Real.rpow_nonneg hM_nonneg H.kappa
  have hcorr :
      0 ≤ Real.log (2 * D.Q) * (contactPullback K H D.S ξ) ^ H.kappa :=
    mul_nonneg hlog_nonneg hMpow_nonneg
  rw [C_H_pullback]
  calc
    K.height ξ
        ≤ H.C_H * (H.contactNorm ξ) ^ H.kappa :=
          H.height_bound ξ hξ
    _ ≤ H.C_H *
          ((cS K D.S H.badPlaces) ^ H.kappa *
            (contactPullback K H D.S ξ) ^ H.kappa) :=
          mul_le_mul_of_nonneg_left hcontact_pow (le_of_lt H.C_H_pos)
    _ = (H.C_H * (cS K D.S H.badPlaces) ^ H.kappa) *
          (contactPullback K H D.S ξ) ^ H.kappa := by
          rw [mul_assoc]
    _ ≤ (H.C_H * (cS K D.S H.badPlaces) ^ H.kappa +
            Real.log (2 * D.Q)) *
          (contactPullback K H D.S ξ) ^ H.kappa := by
      have hdecomp :
          (H.C_H * (cS K D.S H.badPlaces) ^ H.kappa +
              Real.log (2 * D.Q)) *
              (contactPullback K H D.S ξ) ^ H.kappa =
            (H.C_H * (cS K D.S H.badPlaces) ^ H.kappa) *
                (contactPullback K H D.S ξ) ^ H.kappa +
              Real.log (2 * D.Q) *
                (contactPullback K H D.S ξ) ^ H.kappa := by
        rw [add_mul]
      rw [hdecomp]
      exact le_add_of_nonneg_right hcorr

/-- Label-compatible form of the pulled-back height inequality. -/
theorem height_pullback
    {K : TotallyRealField} (H : HeightTube K) (D : ContactPullback K H) :
    ∀ ξ : K.carrier, H.inTube ξ →
      K.height ξ ≤ C_H_pullback H (cS K D.S H.badPlaces) D.Q *
        (contactPullback K H D.S ξ) ^ H.kappa :=
  pulled_back_height_inequality H D

/-- The positive integer `e = max(1, ⌈dκ⌉)`. -/
noncomputable def eChoice (d : ℕ) (κ : ℝ) : ℕ :=
  max 1 (Nat.ceil ((d : ℝ) * κ))

/-- The choice of `e` is positive. -/
theorem one_le_eChoice (d : ℕ) (κ : ℝ) : 1 ≤ eChoice d κ := by
  unfold eChoice
  exact le_max_left 1 (Nat.ceil ((d : ℝ) * κ))

/-- First constant picked after `C_H` in the acyclic construction. -/
noncomputable def C1 (CH : ℝ) : ℝ := max CH 1

/-- Second constant picked after `C_1`. -/
noncomputable def C2 (c1 : ℝ) : ℝ := max c1 1

/-- The threshold `M_0`, picked after `C_2`. -/
noncomputable def M0 (c2 : ℝ) : ℝ := max c2 1

/-- The denominator/shift parameter `d_1`, picked after `M_0`. -/
noncomputable def d1 (m0 : ℝ) : ℝ := max m0 1

/-- The rational-shift threshold `t_0`, picked last. -/
noncomputable def t0 (d1v : ℝ) : ℝ := max d1v 1

/-- Acyclic constant ordering: the constants are chosen successively, and each
later constant dominates all earlier ones.  This records the dependency order
`C_H → C_1 → C_2 → M_0 → d_1 → t_0` without circularity. -/
theorem acyclic_constant_ordering (CH : ℝ) :
    CH ≤ C1 CH ∧
    C1 CH ≤ C2 (C1 CH) ∧
    C2 (C1 CH) ≤ M0 (C2 (C1 CH)) ∧
    M0 (C2 (C1 CH)) ≤ d1 (M0 (C2 (C1 CH))) ∧
    d1 (M0 (C2 (C1 CH))) ≤ t0 (d1 (M0 (C2 (C1 CH)))) := by
  simp only [C1, C2, M0, d1, t0]
  exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _⟩

end TotallyRealH10.Sec4_ContactPullback
